-- Prove2me | solution 1 for RelDecoding.Supplement.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:45:08.584264+00:00
-- url     : https://prove2.me/submissions/64acf56a-e6a0-420d-b5f0-203837c1f6d3

import Mathlib
import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0a.hex_58.Def_RelDecoding_markedSpace
import Definitions.hex_30.hex_dd.Def_RelDecoding_relDist

set_option autoImplicit false

open LIDT.MIPStarRE.Quantum RelDecoding

namespace P2M_a3f72e28

lemma map_wordEval {n0 nA : Type*} [Fintype n0] [DecidableEq n0] [Fintype nA] [DecidableEq nA]
    {s : ℕ} (r : Fin s → Matrix n0 n0 ℂ) (a : Fin s → Matrix nA nA ℂ)
    (ϑ : genAlg r →⋆ₐ[ℂ] genAlg a) (hϑ : ∀ i, ϑ (gen r i) = gen a i)
    (w : List (Fin s × Bool)) :
    ϑ (wordEval r w) = wordEval a w := by
  unfold wordEval
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  simp only [Function.comp, letterEval]
  split_ifs <;> simp [hϑ, map_star]

lemma trace_eq_of_words {nA nB : Type*} [Fintype nA] [DecidableEq nA] [Fintype nB]
    [DecidableEq nB] {s : ℕ} (a : Fin s → Matrix nA nA ℂ)
    (π : genAlg a →⋆ₐ[ℂ] Matrix nB nB ℂ) (t : ℕ)
    (h : ∀ w : List (Fin s × Bool), w.length ≤ t →
      normalizedTrace (π (wordEval a w)) = normalizedTrace (wordEval a w : Matrix nA nA ℂ))
    (Y : genAlg a) (hY : Y ∈ markedSpace a t) :
    normalizedTrace (π Y) = normalizedTrace (Y : Matrix nA nA ℂ) := by
  unfold markedSpace at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact h w hw
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, normalizedTrace_add, hx, hy]
    simp [normalizedTrace_add]
  | smul c x _ hx =>
    rw [map_smul, normalizedTrace_smul, hx]
    simp [normalizedTrace_smul]

lemma exists_word_of_mem {nA nB : Type*} [Fintype nA] [DecidableEq nA] [Fintype nB]
    [DecidableEq nB] {s : ℕ} (a : Fin s → Matrix nA nA ℂ)
    (π : genAlg a →⋆ₐ[ℂ] Matrix nB nB ℂ) (t : ℕ) (Y : genAlg a) (hY : Y ∈ markedSpace a t)
    (hne : normalizedTrace (π Y) ≠ normalizedTrace (Y : Matrix nA nA ℂ)) :
    ∃ w : List (Fin s × Bool), w.length ≤ t ∧
      normalizedTrace (π (wordEval a w)) ≠ normalizedTrace (wordEval a w : Matrix nA nA ℂ) := by
  by_contra hcon
  apply hne
  apply trace_eq_of_words a π t _ Y hY
  intro w hw
  by_contra h
  exact hcon ⟨w, hw, h⟩

end P2M_a3f72e28

open P2M_a3f72e28

theorem solution {n0 nA nB : Type*} [Fintype n0] [DecidableEq n0] [Fintype nA]
    [DecidableEq nA] [Fintype nB] [DecidableEq nB] [Nonempty n0] [Nonempty nA] [Nonempty nB]
    {s : ℕ} (r : Fin s → Matrix n0 n0 ℂ) (a : Fin s → Matrix nA nA ℂ)
    (b : Fin s → Matrix nB nB ℂ) (ϑA : genAlg r →⋆ₐ[ℂ] genAlg a)
    (hϑ : ∀ i, ϑA (gen r i) = gen a i) (π : genAlg a →⋆ₐ[ℂ] Matrix nB nB ℂ)
    (hπ : ∀ i, π (gen a i) = b i)
    (h51 : ∀ w : List (Fin s × Bool),
      ((¬ ∃ μ : ℂ, (wordEval r w : Matrix n0 n0 ℂ) = μ • 1) →
          normalizedTrace (wordEval r w : Matrix n0 n0 ℂ) = 0) ∧
        ((¬ ∃ μ : ℂ, (ϑA (wordEval r w) : Matrix nA nA ℂ) = μ • 1) →
          normalizedTrace (ϑA (wordEval r w) : Matrix nA nA ℂ) = 0) ∧
        ((¬ ∃ μ : ℂ, π (ϑA (wordEval r w)) = μ • 1) →
          normalizedTrace (π (ϑA (wordEval r w))) = 0)) :
    relDist r (π.comp ϑA) ≤ relDist a π ∧
      (relDist r (π.comp ϑA) < ⊤ →
        (∀ (w : List (Fin s × Bool)) (lam : ℂ), lam ≠ 0 →
            π (ϑA (wordEval r w)) = lam • 1 →
            (wordEval r w : Matrix n0 n0 ℂ) ≠ lam • 1 →
            (w.length : ℕ∞) = relDist r (π.comp ϑA) →
            (ϑA (wordEval r w) : Matrix nA nA ℂ) = lam • 1) →
          relDist r (π.comp ϑA) < relDist a π) ∧
      (∀ ϑ : genAlg a →⋆ₐ[ℂ] genAlg a, ϑ = StarAlgHom.id ℂ (genAlg a) →
        relDist a (π.comp ϑ) = relDist a π) := by
  -- the scalar analysis of a single word
  have key : ∀ w : List (Fin s × Bool),
      normalizedTrace (π (ϑA (wordEval r w))) ≠
        normalizedTrace (ϑA (wordEval r w) : Matrix nA nA ℂ) →
      (¬ ∃ μ : ℂ, (ϑA (wordEval r w) : Matrix nA nA ℂ) = μ • 1) ∧
      (¬ ∃ μ : ℂ, (wordEval r w : Matrix n0 n0 ℂ) = μ • 1) ∧
      normalizedTrace (wordEval r w : Matrix n0 n0 ℂ) = 0 ∧
      normalizedTrace (π (ϑA (wordEval r w))) ≠ 0 := by
    intro w hw
    have hA : ¬ ∃ μ : ℂ, (ϑA (wordEval r w) : Matrix nA nA ℂ) = μ • 1 := by
      rintro ⟨μ, hμ⟩
      have hel : ϑA (wordEval r w) = μ • (1 : genAlg a) := by
        apply Subtype.ext
        rw [hμ]
        simp
      apply hw
      rw [hel, map_smul, map_one, normalizedTrace_smul, normalizedTrace_one]
      simp [normalizedTrace_smul]
    have h0 : ¬ ∃ μ : ℂ, (wordEval r w : Matrix n0 n0 ℂ) = μ • 1 := by
      rintro ⟨μ, hμ⟩
      have hel : wordEval r w = μ • (1 : genAlg r) := by
        apply Subtype.ext
        rw [hμ]
        simp
      apply hA
      refine ⟨μ, ?_⟩
      rw [hel, map_smul, map_one]
      simp
    have hτA := (h51 w).2.1 hA
    have hτ0 := (h51 w).1 h0
    refine ⟨hA, h0, hτ0, ?_⟩
    rw [hτA] at hw
    exact hw
  -- membership in the source set for `r`
  have memr : ∀ (w : List (Fin s × Bool)) (t : ℕ), w.length ≤ t →
      normalizedTrace (π (ϑA (wordEval r w))) ≠
        normalizedTrace (ϑA (wordEval r w) : Matrix nA nA ℂ) →
      t ∈ {t : ℕ | ∃ Y ∈ markedSpace r t,
        normalizedTrace ((π.comp ϑA) Y) ≠ normalizedTrace (Y : Matrix n0 n0 ℂ)} := by
    intro w t hlen hw
    obtain ⟨_, _, hτ0, hτB⟩ := key w hw
    refine ⟨wordEval r w, Submodule.subset_span ⟨w, hlen, rfl⟩, ?_⟩
    rw [StarAlgHom.comp_apply, hτ0]
    exact hτB
  -- the source set for `a` is contained in the source set for `r`
  have hsub : {t : ℕ | ∃ Y ∈ markedSpace a t,
        normalizedTrace (π Y) ≠ normalizedTrace (Y : Matrix nA nA ℂ)} ⊆
      {t : ℕ | ∃ Y ∈ markedSpace r t,
        normalizedTrace ((π.comp ϑA) Y) ≠ normalizedTrace (Y : Matrix n0 n0 ℂ)} := by
    rintro t ⟨Y, hY, hne⟩
    obtain ⟨w, hlen, hw⟩ := exists_word_of_mem a π t Y hY hne
    rw [← map_wordEval r a ϑA hϑ w] at hw
    exact memr w t hlen hw
  refine ⟨?_, ?_, ?_⟩
  · unfold relDist
    exact sInf_le_sInf (Set.image_mono hsub)
  · intro hlt hinh
    set Sr := {t : ℕ | ∃ Y ∈ markedSpace r t,
        normalizedTrace ((π.comp ϑA) Y) ≠ normalizedTrace (Y : Matrix n0 n0 ℂ)} with hSr
    set Sa := {t : ℕ | ∃ Y ∈ markedSpace a t,
        normalizedTrace (π Y) ≠ normalizedTrace (Y : Matrix nA nA ℂ)} with hSa
    have hrd : relDist r (π.comp ϑA) = sInf (((↑) : ℕ → ℕ∞) '' Sr) := rfl
    have had : relDist a π = sInf (((↑) : ℕ → ℕ∞) '' Sa) := rfl
    have hne : Sr.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hrd, hem, Set.image_empty, sInf_empty] at hlt
      exact lt_irrefl _ hlt
    set d := sInf Sr with hd
    have hdmem : d ∈ Sr := Nat.sInf_mem hne
    have hdle : ∀ t ∈ Sr, d ≤ t := fun t ht => Nat.sInf_le ht
    have hreld : relDist r (π.comp ϑA) = (d : ℕ∞) := by
      rw [hrd]
      apply le_antisymm
      · exact sInf_le ⟨d, hdmem, rfl⟩
      · apply le_sInf
        rintro x ⟨t, ht, rfl⟩
        exact_mod_cast hdle t ht
    -- `d` is not in the source set for `a`
    have hdnot : d ∉ Sa := by
      rintro ⟨Y, hY, hneY⟩
      obtain ⟨w, hlen, hw⟩ := exists_word_of_mem a π d Y hY hneY
      rw [← map_wordEval r a ϑA hϑ w] at hw
      have hmem := memr w w.length le_rfl hw
      have hge : d ≤ w.length := hdle _ hmem
      have heq : w.length = d := le_antisymm hlen hge
      obtain ⟨hA, h0, _, hτB⟩ := key w hw
      have hB : ∃ μ : ℂ, π (ϑA (wordEval r w)) = μ • 1 := by
        by_contra hB
        exact hτB ((h51 w).2.2 hB)
      obtain ⟨μ, hμ⟩ := hB
      have hμ0 : μ ≠ 0 := by
        intro h0'
        apply hτB
        rw [hμ, h0', zero_smul, normalizedTrace_zero]
      have hW0 : (wordEval r w : Matrix n0 n0 ℂ) ≠ μ • 1 := fun h => h0 ⟨μ, h⟩
      have hlenE : (w.length : ℕ∞) = relDist r (π.comp ϑA) := by
        rw [hreld, heq]
      exact hA ⟨μ, hinh w μ hμ0 hμ hW0 hlenE⟩
    have hlower : ((d + 1 : ℕ) : ℕ∞) ≤ relDist a π := by
      rw [had]
      apply le_sInf
      rintro x ⟨t, ht, rfl⟩
      have h1 : d ≤ t := hdle t (hsub ht)
      have h2 : t ≠ d := by
        rintro rfl
        exact hdnot ht
      have : d + 1 ≤ t := by omega
      exact_mod_cast this
    rw [hreld]
    refine lt_of_lt_of_le ?_ hlower
    exact_mod_cast Nat.lt_succ_self d
  · intro ϑ hϑ'
    subst hϑ'
    rw [StarAlgHom.comp_id]
