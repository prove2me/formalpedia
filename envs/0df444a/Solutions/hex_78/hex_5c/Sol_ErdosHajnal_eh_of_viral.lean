-- Prove2me | solution 1 for ErdosHajnal.eh_of_viral
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-05T00:59:09.448962+00:00
-- url     : https://prove2.me/submissions/949604e0-96cf-4899-b2ee-0ea2cd3b5570

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_93.hex_6d.Def_ErdosHajnal_Viral

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

lemma card_le_succ_mul_indepNum {α : Type} [Fintype α] (G : SimpleGraph α)
    (Δ : ℕ) (hΔ : ∀ v, Nat.card (G.neighborSet v) ≤ Δ) :
    Fintype.card α ≤ (Δ + 1) * G.indepNum := by
  classical
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hImax : Maximal G.IsIndepSet I := hI.isMaximalIndepSet
  have hcardI : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hI
  have hcover : ∀ x : α, x ∉ I → ∃ y ∈ I, G.Adj x y := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hins : G.IsIndepSet (↑(insert x I) : Set α) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact hcon b hb
      · rcases hb with rfl | hb
        · exact fun h => hcon a ha h.symm
        · exact hI.isIndepSet ha hb hab
    have hle : insert x I ≤ I := hImax.2 hins (Finset.subset_insert x I)
    exact hx (hle (Finset.mem_insert_self x I))
  have hsub : (Finset.univ \ I) ⊆ I.biUnion (fun y => G.neighborFinset y) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨-, hxI⟩ := hx
    obtain ⟨y, hy, hxy⟩ := hcover x hxI
    exact Finset.mem_biUnion.mpr ⟨y, hy, by simpa using hxy.symm⟩
  have hdeg : ∀ y : α, (G.neighborFinset y).card = Nat.card (G.neighborSet y) := by
    intro y
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    rfl
  rw [← Finset.card_univ,
    ← Finset.union_sdiff_of_subset (Finset.subset_univ I)]
  calc (I ∪ (Finset.univ \ I)).card
      ≤ I.card + (Finset.univ \ I).card := Finset.card_union_le I _
    _ ≤ I.card + (I.biUnion (fun y => G.neighborFinset y)).card := by
        gcongr
    _ ≤ I.card + ∑ y ∈ I, (G.neighborFinset y).card := by
        gcongr
        exact Finset.card_biUnion_le
    _ = I.card + ∑ y ∈ I, Nat.card (G.neighborSet y) := by
        simp only [hdeg]
    _ ≤ I.card + ∑ _y ∈ I, Δ := by
        gcongr with y hy
        exact hΔ y
    _ = I.card + I.card * Δ := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = (Δ + 1) * I.card := by ring
    _ = (Δ + 1) * G.indepNum := by rw [hcardI]

lemma exists_indep_card_ge {α : Type} [Fintype α] (G : SimpleGraph α) (ε : ℝ)
    (hε : 0 < ε)
    (hmax : ∀ v, (Nat.card (G.neighborSet v) : ℝ) ≤ ε * (Fintype.card α : ℝ)) :
    ∃ T : Finset α, G.IsIndepSet T ∧
      (Fintype.card α : ℝ) / (ε * (Fintype.card α : ℝ) + 1) ≤ (T.card : ℝ) := by
  classical
  set Δ : ℕ := ⌊ε * (Fintype.card α : ℝ)⌋₊ with hΔdef
  have hΔ : ∀ v, Nat.card (G.neighborSet v) ≤ Δ := by
    intro v
    exact Nat.le_floor (hmax v)
  have hb := card_le_succ_mul_indepNum G Δ hΔ
  obtain ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
  refine ⟨T, hT.isIndepSet, ?_⟩
  have hTcard : (T.card : ℝ) = (G.indepNum : ℝ) := by exact_mod_cast hT.card_eq
  rw [hTcard]
  have hbR : (Fintype.card α : ℝ) ≤ ((Δ : ℝ) + 1) * (G.indepNum : ℝ) := by
    exact_mod_cast hb
  have hfloor : (Δ : ℝ) ≤ ε * (Fintype.card α : ℝ) := Nat.floor_le (by positivity)
  have hpos : (0 : ℝ) < ε * (Fintype.card α : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  calc (Fintype.card α : ℝ)
      ≤ ((Δ : ℝ) + 1) * (G.indepNum : ℝ) := hbR
    _ ≤ (ε * (Fintype.card α : ℝ) + 1) * (G.indepNum : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        linarith
    _ = (G.indepNum : ℝ) * (ε * (Fintype.card α : ℝ) + 1) := by ring

lemma exists_homogeneous_of_epsRestricted {V : Type} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (ε : ℝ) (hε : 0 < ε)
    (hS : EpsRestricted G S ε) :
    ∃ T : Finset V, (G.IsClique T ∨ Gᶜ.IsClique T) ∧
      (S.card : ℝ) / (ε * (S.card : ℝ) + 1) ≤ (T.card : ℝ) := by
  classical
  have hcardS : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  rcases hS with hmax | hmax
  · obtain ⟨T', hT'ind, hT'card⟩ :=
      exists_indep_card_ge (G.induce (S : Set V)) ε hε (by simpa [hcardS] using hmax)
    refine ⟨T'.image Subtype.val, Or.inr ?_, ?_⟩
    · rw [isClique_compl]
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_image] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      have hne : a' ≠ b' := by intro h; exact hab (by simp [h])
      simpa using hT'ind ha' hb' hne
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      rwa [hcardS] at hT'card
  · obtain ⟨T', hT'ind, hT'card⟩ :=
      exists_indep_card_ge ((G.induce (S : Set V))ᶜ) ε hε (by simpa [hcardS] using hmax)
    refine ⟨T'.image Subtype.val, Or.inl ?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_image] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      have hne : a' ≠ b' := by intro h; exact hab (by simp [h])
      by_contra hc
      exact hT'ind ha' hb' hne ⟨hne, hc⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      rwa [hcardS] at hT'card

end ErdosHajnal

open ErdosHajnal

/-- The elementary direction of the Bucić–Fox–Pham equivalence: a viral graph has
the Erdős–Hajnal property. -/
theorem solution {W : Type} [Finite W] (H : SimpleGraph W) :
    Viral H → ErdosHajnalConjectureFor H := by
  rintro ⟨d, hd, hv⟩
  classical
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨1 / (4 * (d : ℝ)), by positivity, ?_⟩
  intro V _ X hX
  by_cases hn : Fintype.card V ≤ 16 ^ d
  · -- small graphs: two vertices already give a homogeneous set of size 2
    by_cases h1 : Fintype.card V ≤ 1
    · haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
      refine ⟨Finset.univ, Or.inl ?_, ?_⟩
      · intro a _ b _ hab
        exact absurd (Subsingleton.elim a b) hab
      · rw [Finset.card_univ]
        have hn01 : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
        rcases hn01 with h0 | h1'
        · rw [h0, Nat.cast_zero]
          rw [Real.zero_rpow (ne_of_gt (by positivity : (0 : ℝ) < 1 / (4 * (d : ℝ))))]
        · rw [h1']
          simp
    · push Not at h1
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
      have hcl : X.IsClique ({x, y} : Finset V) ∨ Xᶜ.IsClique ({x, y} : Finset V) := by
        by_cases hadj : X.Adj x y
        · left
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hadj
          · exact hadj.symm
          · exact absurd rfl hab
        · right
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact ⟨hab, hadj⟩
          · exact ⟨hab, fun h => hadj h.symm⟩
          · exact absurd rfl hab
      refine ⟨{x, y}, hcl, ?_⟩
      rw [Finset.card_pair hxy]
      have hc2 : (Fintype.card V : ℝ) ^ (1 / (4 * (d : ℝ))) ≤ 2 := by
        have hnR : (Fintype.card V : ℝ) ≤ (16 : ℝ) ^ d := by exact_mod_cast hn
        calc (Fintype.card V : ℝ) ^ (1 / (4 * (d : ℝ)))
            ≤ ((16 : ℝ) ^ d) ^ (1 / (4 * (d : ℝ))) :=
              Real.rpow_le_rpow (by positivity) hnR (by positivity)
          _ = 2 := by
              rw [← Real.rpow_natCast (16 : ℝ) d,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
              have hdne : (d : ℝ) ≠ 0 := by positivity
              have hde : (d : ℝ) * (1 / (4 * (d : ℝ))) = 1 / 4 := by
                field_simp
              rw [hde]
              have h : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
              rw [h, ← Real.rpow_natCast (2 : ℝ) 4,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
      linarith
  · -- large graphs: apply virality with ε = |V|^{-1/(2d)}
    push Not at hn
    set nR : ℝ := (Fintype.card V : ℝ) with hnRdef
    have hnRpos : 0 < nR := by
      rw [hnRdef]
      have h16 : (0 : ℕ) < 16 ^ d := by positivity
      exact_mod_cast (by omega : 0 < Fintype.card V)
    have hnRgt : (16 : ℝ) ^ d < nR := by rw [hnRdef]; exact_mod_cast hn
    set e : ℝ := nR ^ (-(1 / (2 * (d : ℝ)))) with hedef
    have hepos : 0 < e := by rw [hedef]; exact Real.rpow_pos_of_pos hnRpos _
    have hehalf : e < 1 / 2 := by
      have hgt : 4 < 1 / e := by
        have h1e : 1 / e = nR ^ (1 / (2 * (d : ℝ))) := by
          rw [hedef, Real.rpow_neg (le_of_lt hnRpos), one_div, inv_inv]
        rw [h1e]
        have h2 : 2 < nR ^ (1 / (4 * (d : ℝ))) := by
          have hbase : (((16 : ℝ) ^ d) ^ (1 / (4 * (d : ℝ)))) = 2 := by
            rw [← Real.rpow_natCast (16 : ℝ) d,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
            have hdne : (d : ℝ) ≠ 0 := by positivity
            have hde : (d : ℝ) * (1 / (4 * (d : ℝ))) = 1 / 4 := by
              field_simp
            rw [hde]
            have h : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            rw [h, ← Real.rpow_natCast (2 : ℝ) 4,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          calc (2 : ℝ) = ((16 : ℝ) ^ d) ^ (1 / (4 * (d : ℝ))) := hbase.symm
            _ < nR ^ (1 / (4 * (d : ℝ))) :=
                Real.rpow_lt_rpow (by positivity) hnRgt (by positivity)
        have hsq : nR ^ (1 / (2 * (d : ℝ))) = (nR ^ (1 / (4 * (d : ℝ)))) ^ 2 := by
          rw [← Real.rpow_natCast (nR ^ (1 / (4 * (d : ℝ)))) 2,
            ← Real.rpow_mul (le_of_lt hnRpos)]
          congr 1
          push_cast
          ring
        rw [hsq]
        nlinarith [h2, Real.rpow_pos_of_pos hnRpos (1 / (4 * (d : ℝ)))]
      have h4e : 4 * e < 1 := by
        rw [lt_div_iff₀ hepos] at hgt
        linarith
      linarith
    have hcount : (indCopies H X : ℝ) ≤ (e ^ d * nR) ^ (Nat.card W) := by
      have hzero : indCopies H X = 0 := by
        have hempty : IsEmpty {S : Finset V // Nonempty (X.induce (S : Set V) ≃g H)} := by
          refine ⟨?_⟩
          rintro ⟨S, ⟨iso⟩⟩
          exact hX (isIndContained_iff_exists_iso_induce.mpr ⟨S, ⟨iso.symm⟩⟩)
        rw [show indCopies H X =
            Fintype.card {S : Finset V // Nonempty (X.induce (S : Set V) ≃g H)} from rfl]
        exact Fintype.card_eq_zero_iff.mpr hempty
      rw [hzero, Nat.cast_zero]
      positivity
    obtain ⟨S, hSrest, hScard⟩ := hv e hepos hehalf X hcount
    obtain ⟨T, hTcl, hTcard⟩ := exists_homogeneous_of_epsRestricted X S e hepos hSrest
    refine ⟨T, hTcl, ?_⟩
    -- |S| ≥ nR^{1/2}
    have hB : e ^ d * nR = nR ^ (1 / 2 : ℝ) := by
      rw [hedef,
        show (nR ^ (-(1 / (2 * (d : ℝ))))) ^ d = nR ^ (-(1 / 2) : ℝ) from by
          rw [← Real.rpow_natCast (nR ^ (-(1 / (2 * (d : ℝ))))) d,
            ← Real.rpow_mul (le_of_lt hnRpos)]
          congr 1
          have hdne : (d : ℝ) ≠ 0 := by positivity
          field_simp]
      rw [← Real.rpow_add_one (ne_of_gt hnRpos)]
      congr 1
      norm_num
    have hSge : nR ^ (1 / 2 : ℝ) ≤ (S.card : ℝ) := by
      rw [← hB]
      exact hScard
    have heS : e * nR ^ (1 / 2 : ℝ) ≤ e * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hSge (le_of_lt hepos)
    have he_nr : e * nR ^ (1 / 2 : ℝ) = nR ^ (1 / 2 - 1 / (2 * (d : ℝ))) := by
      rw [hedef, ← Real.rpow_add hnRpos]
      congr 1
      ring
    have hpow1 : (1 : ℝ) ≤ nR ^ (1 / 2 - 1 / (2 * (d : ℝ))) := by
      have hz : (0 : ℝ) ≤ 1 / 2 - 1 / (2 * (d : ℝ)) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hle : (1 : ℝ) / (2 * (d : ℝ)) ≤ 1 / 2 := by
          apply one_div_le_one_div_of_le (by norm_num)
          nlinarith
        linarith
      have h1lt : (1 : ℝ) < nR := by
        have h16d : (1 : ℝ) < (16 : ℝ) ^ d := by
          have h : (1 : ℕ) < 16 ^ d := one_lt_pow₀ (by norm_num : (1 : ℕ) < 16) (by omega : d ≠ 0)
          exact_mod_cast h
        linarith
      calc (1 : ℝ) = (1 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) := by simp
        _ ≤ nR ^ (1 / 2 - 1 / (2 * (d : ℝ))) :=
            Real.rpow_le_rpow (by norm_num) (le_of_lt h1lt) hz
    have hge1 : (1 : ℝ) ≤ e * (S.card : ℝ) := by
      calc (1 : ℝ) ≤ nR ^ (1 / 2 - 1 / (2 * (d : ℝ))) := hpow1
        _ = e * nR ^ (1 / 2 : ℝ) := he_nr.symm
        _ ≤ e * (S.card : ℝ) := heS
    have hdenpos : (0 : ℝ) < e * (S.card : ℝ) + 1 := by positivity
    have hfrac : (1 / 2) * (1 / e) ≤ (S.card : ℝ) / (e * (S.card : ℝ) + 1) := by
      rw [le_div_iff₀ hdenpos]
      have hexp : (1 / 2) * (1 / e) * (e * (S.card : ℝ) + 1) =
          (S.card : ℝ) / 2 + 1 / (2 * e) := by
        field_simp
      rw [hexp]
      have hSinve : 1 / e ≤ (S.card : ℝ) := by
        rw [div_le_iff₀ hepos]
        linarith
      have h1 : 1 / (2 * e) ≤ (S.card : ℝ) / 2 := by
        calc 1 / (2 * e) = (1 / e) / 2 := by field_simp
          _ ≤ (S.card : ℝ) / 2 := by linarith
      linarith
    have hhalf : (1 / 2) * (1 / e) = nR ^ (1 / (2 * (d : ℝ))) / 2 := by
      have h1e : 1 / e = nR ^ (1 / (2 * (d : ℝ))) := by
        rw [hedef, Real.rpow_neg (le_of_lt hnRpos), one_div, inv_inv]
      rw [h1e]
      ring
    have hfinal : nR ^ (1 / (4 * (d : ℝ))) ≤ nR ^ (1 / (2 * (d : ℝ))) / 2 := by
      have h2 : 2 ≤ nR ^ (1 / (4 * (d : ℝ))) := by
        have hbase : (((16 : ℝ) ^ d) ^ (1 / (4 * (d : ℝ)))) = 2 := by
          rw [← Real.rpow_natCast (16 : ℝ) d,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
          have hdne : (d : ℝ) ≠ 0 := by positivity
          have hde : (d : ℝ) * (1 / (4 * (d : ℝ))) = 1 / 4 := by
            field_simp
          rw [hde]
          have h : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          rw [h, ← Real.rpow_natCast (2 : ℝ) 4,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        calc (2 : ℝ) = ((16 : ℝ) ^ d) ^ (1 / (4 * (d : ℝ))) := hbase.symm
          _ ≤ nR ^ (1 / (4 * (d : ℝ))) :=
              Real.rpow_le_rpow (by positivity) (le_of_lt hnRgt) (by positivity)
      have hsq : nR ^ (1 / (2 * (d : ℝ))) = (nR ^ (1 / (4 * (d : ℝ)))) ^ 2 := by
        rw [← Real.rpow_natCast (nR ^ (1 / (4 * (d : ℝ)))) 2,
          ← Real.rpow_mul (le_of_lt hnRpos)]
        congr 1
        push_cast
        ring
      rw [hsq]
      nlinarith [h2, Real.rpow_pos_of_pos hnRpos (1 / (4 * (d : ℝ)))]
    calc nR ^ (1 / (4 * (d : ℝ))) ≤ nR ^ (1 / (2 * (d : ℝ))) / 2 := hfinal
      _ = (1 / 2) * (1 / e) := hhalf.symm
      _ ≤ (S.card : ℝ) / (e * (S.card : ℝ) + 1) := hfrac
      _ ≤ (T.card : ℝ) := hTcard

