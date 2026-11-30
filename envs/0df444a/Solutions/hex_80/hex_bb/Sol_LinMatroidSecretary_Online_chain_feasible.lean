-- Prove2me | solution 1 for LinMatroidSecretary.Online.chain_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:03:33.481369+00:00
-- url     : https://prove2.me/submissions/b09f596f-25e7-4316-bf58-b44213fa1f06

import Mathlib
import Definitions.hex_7b.hex_62.Def_LinMatroidSecretary_Online_DimensionLP
import Theorems.hex_ed.hex_d1.Thm_LinMatroidSecretary_Online_opt_facts


namespace CHNAux

open Finset

/-- Greedy fill by decreasing score. -/
theorem fill {α : Type*} (S : Finset α) (w : α → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a) (s : α → ℕ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ q : α → ℝ, (∀ a, 0 ≤ q a ∧ q a ≤ 1) ∧
      ∀ r : ℕ, (∑ a ∈ S, if r ≤ s a then w a * q a else 0) =
        min τ (∑ a ∈ S, if r ≤ s a then w a else 0) := by
  classical
  set M : ℕ → ℝ := fun r => ∑ a ∈ S, if r ≤ s a then w a else 0 with hM
  set g : ℕ → ℝ := fun r => min τ (M r) with hg
  have hMmono : ∀ r, M (r + 1) ≤ M r := by
    intro r
    simp only [hM]
    apply Finset.sum_le_sum
    intro a ha
    by_cases h1 : r + 1 ≤ s a
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]; split_ifs <;> [exact hw a ha; exact le_rfl]
  have hgle : ∀ r, g r - g (r + 1) ≤ M r - M (r + 1) := by
    intro r; simp only [hg]
    have := hMmono r
    rcases le_total τ (M r) with h | h <;> rcases le_total τ (M (r+1)) with h' | h' <;>
      simp [min_eq_left, min_eq_right, h, h'] <;> linarith
  have hg0 : ∀ r, 0 ≤ g r - g (r + 1) := by
    intro r; simp only [hg]
    have := hMmono r
    have := min_le_min_left τ this
    linarith
  set f : ℕ → ℝ := fun r => if M r - M (r + 1) = 0 then 0 else (g r - g (r + 1)) / (M r - M (r + 1))
    with hf
  have hfg : ∀ r, f r * (M r - M (r + 1)) = g r - g (r + 1) := by
    intro r
    simp only [hf]
    split_ifs with h
    · have := hgle r; have := hg0 r; rw [h] at *; linarith
    · field_simp
  refine ⟨fun a => f (s a), ?_, ?_⟩
  · intro a
    simp only [hf]
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < M (s a) - M (s a + 1) := lt_of_le_of_ne (by linarith [hMmono (s a)]) (Ne.symm h)
      exact ⟨div_nonneg (hg0 _) hpos.le, (div_le_one hpos).2 (hgle _)⟩
  · -- downward induction
    set N := S.sup s + 1
    have hlt : ∀ a ∈ S, s a < N := fun a ha => Nat.lt_succ_of_le (Finset.le_sup ha)
    have key : ∀ j r, N - r = j → (∑ a ∈ S, if r ≤ s a then w a * f (s a) else 0) = g r := by
      intro j
      induction j with
      | zero =>
        intro r hr
        have hMr : M r = 0 := by
          simp only [hM]
          apply Finset.sum_eq_zero
          intro a ha; have := hlt a ha; rw [if_neg (by omega)]
        simp only [hg, hMr, min_eq_right hτ]
        apply Finset.sum_eq_zero
        intro a ha; have := hlt a ha; rw [if_neg (by omega)]
      | succ j ih =>
        intro r hr
        have h1 := ih (r + 1) (by omega)
        have hsplit : (∑ a ∈ S, if r ≤ s a then w a * f (s a) else 0) =
            (∑ a ∈ S, if r + 1 ≤ s a then w a * f (s a) else 0) +
              f r * (M r - M (r + 1)) := by
          have hMd : M r - M (r + 1) = ∑ a ∈ S, if s a = r then w a else 0 := by
            simp only [hM, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro a _
            by_cases h2 : s a = r
            · rw [if_pos (by omega), if_neg (by omega), if_pos h2]; ring
            · by_cases h3 : r + 1 ≤ s a
              · rw [if_pos (by omega), if_pos h3, if_neg h2]; ring
              · rw [if_neg (by omega), if_neg h3, if_neg h2]; ring
          rw [hMd, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          by_cases h2 : s a = r
          · rw [if_pos (by omega), if_neg (by omega), if_pos h2, h2]; ring
          · by_cases h3 : r + 1 ≤ s a
            · rw [if_pos (by omega), if_pos h3, if_neg h2]; ring
            · rw [if_neg (by omega), if_neg h3, if_neg h2]; ring
        rw [hsplit, h1, hfg]; ring
    intro r
    by_cases hr : r ≤ N
    · exact key (N - r) r rfl
    · exact key 0 r (by omega)

end CHNAux


namespace CHNAux

open Module Classical

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem finrank_sup_span (A : Submodule F V) (x : V) :
    finrank F ↥(A ⊔ Submodule.span F {x}) = finrank F A + if x ∈ A then 0 else 1 := by
  split_ifs with hx
  · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hx), add_zero]
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ A.zero_mem)
    have hinf : A ⊓ Submodule.span F {x} = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hy
      obtain ⟨hyA, c, rfl⟩ := hy
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hc] using A.smul_mem c⁻¹ hyA) hx
    have h := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span F {x})
    rw [hinf, finrank_bot, finrank_span_singleton hx0] at h
    omega

theorem finrank_inf_eq (A B : Submodule F V) :
    (finrank F ↥(A ⊓ B) : ℝ) = finrank F A + finrank F B - finrank F ↥(A ⊔ B) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  have : ((finrank F ↥(A ⊔ B) + finrank F ↥(A ⊓ B) : ℕ) : ℝ) = ((finrank F A + finrank F B : ℕ) : ℝ) := by
    rw [h]
  push_cast at this; linarith

/-- Lemma 5. -/
theorem delta_eq (x : V) (W L : Submodule F V) (hW : x ∉ W) :
    ((finrank F ↥((W ⊔ Submodule.span F {x}) ⊓ L) : ℝ) - finrank F ↥(W ⊓ L)) =
      if x ∈ W ⊔ L then 1 else 0 := by
  rw [finrank_inf_eq, finrank_inf_eq, sup_right_comm, finrank_sup_span, finrank_sup_span, if_neg hW]
  split_ifs <;> push_cast <;> ring

/-- (11). -/
theorem dimInter_sup_span (x : V) (W L : Submodule F V) (hL : x ∉ L) :
    ((finrank F ↥(W ⊓ (L ⊔ Submodule.span F {x})) : ℝ) - finrank F ↥(W ⊓ L)) =
      if x ∈ W ⊔ L then 1 else 0 := by
  rw [finrank_inf_eq, finrank_inf_eq, ← sup_assoc, finrank_sup_span, finrank_sup_span, if_neg hL]
  split_ifs <;> push_cast <;> ring

theorem finrank_inf_span (x : V) (hx : x ≠ 0) (W : Submodule F V) :
    (finrank F ↥(W ⊓ Submodule.span F {x}) : ℝ) = if x ∈ W then 1 else 0 := by
  rw [finrank_inf_eq, finrank_sup_span, finrank_span_singleton hx]
  split_ifs <;> push_cast <;> ring

end CHNAux


namespace CHNAux

theorem comp_of_isChain {β : Type*} [PartialOrder β] (C : List β) (hC : C.IsChain (· < ·)) :
    ∀ L ∈ C, ∀ L' ∈ C, L ≤ L' ∨ L' ≤ L := by
  have hp := List.isChain_iff_pairwise.mp hC
  clear hC
  induction C with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hp
    intro L hL L' hL'
    simp only [List.mem_cons] at hL hL'
    rcases hL with rfl | hL <;> rcases hL' with rfl | hL'
    · left; rfl
    · left; exact (hp.1 _ hL').le
    · right; exact (hp.1 _ hL).le
    · exact ih hp.2 L hL L' hL'

open Classical in
theorem score_iff {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (T : Finset (Submodule F V)) (hT : ∀ L ∈ T, ∀ L' ∈ T, L ≤ L' ∨ L' ≤ L)
    (x : V) (W L : Submodule F V) (hL : L ∈ T) :
    x ∉ W ⊔ L ↔ (T.filter fun L' => L' ≤ L).card ≤ (T.filter fun L' => x ∉ W ⊔ L').card := by
  constructor
  · intro h
    apply Finset.card_le_card
    intro L' hL'
    simp only [Finset.mem_filter] at hL' ⊢
    exact ⟨hL'.1, fun hx => h (sup_le_sup_left hL'.2 W hx)⟩
  · intro h hx
    have hsub : (T.filter fun L' => x ∉ W ⊔ L') ⊂ (T.filter fun L' => L' ≤ L) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨L, by simp [hL], by simp [hx]⟩
      · intro L' hL'
        simp only [Finset.mem_filter] at hL' ⊢
        refine ⟨hL'.1, ?_⟩
        rcases hT L' hL'.1 L hL with h1 | h1
        · exact h1
        · exact absurd (sup_le_sup_left h1 W hx) hL'.2
    have := Finset.card_lt_card hsub
    omega

end CHNAux

open LinMatroidSecretary.Online Classical

theorem solution {F : Type*} [Field F] [Fintype F] {d : ℕ} {ι : Type*} [Fintype ι]
    [LinearOrder ι] (v : ι → Fin d → F) (X : Finset ι) (k : ℕ) (hk : 1 ≤ k) (hkX : k < X.card)
    (μ : ι → Dist F d) (hμ : StandingFamily v X k μ)
    (C : List (Submodule F (Fin d → F))) (hC : C.IsChain (· < ·))
    (hCX : ∀ L ∈ C, L ≤ spanOf v X) :
    ∃ p : ι → Submodule F (Fin d → F) → ℝ, InP v X k μ p ∧ ∀ L ∈ C, gp v X k μ p L ≤ 0 := by
  obtain ⟨-, -, hOPT, hInd⟩ := opt_facts (F := F) v
  have hX1 : (1 : ℝ) < X.card := by exact_mod_cast (show 1 < X.card by omega)
  set τ : ℝ := (k : ℝ) / ((X.card : ℝ) - 1) with hτ
  have hden : (0 : ℝ) < (X.card : ℝ) - 1 := by linarith
  have hτ0 : 0 ≤ τ := div_nonneg (by positivity) hden.le
  have hτk : τ * ((X.card : ℝ) - 1) = k := by rw [hτ]; field_simp
  have hcard : ∀ e ∈ X, ((X.erase e).card : ℝ) = (X.card : ℝ) - 1 := by
    intro e he
    rw [Finset.card_erase_of_mem he, Nat.cast_sub (by omega)]; simp
  -- the Dimension Invariant for μ e
  have hDI : ∀ e ∈ X, ∀ L : Submodule F (Fin d → F),
      (∑ W ∈ (μ e).support, μ e W * dimInter W L) ≤ (1 - τ) * (Module.finrank F ↥L : ℝ) := by
    intro e he L
    have h := (hμ e he).2 L
    unfold DimIneqAt expect at h
    rw [hcard e he] at h
    exact h
  have hsum1 : ∀ e ∈ X, (∑ W ∈ (μ e).support, μ e W) = 1 := fun e he => (hμ e he).1.2.1
  have hnn : ∀ e ∈ X, ∀ W, 0 ≤ μ e W := fun e he => (hμ e he).1.1
  have hOPTX : ∀ e, e ∈ OPT F v X → e ∈ X := fun e he => ((hOPT X e).1 he).1
  have hne0 : ∀ e, e ∈ OPT F v X → v e ≠ 0 := by
    intro e he h0
    exact ((hOPT X e).1 he).2 (h0 ▸ Submodule.zero_mem _)
  -- chain comparability and scores
  have hcomp := CHNAux.comp_of_isChain C hC
  set T := C.toFinset with hT
  have hTc : ∀ L ∈ T, ∀ L' ∈ T, L ≤ L' ∨ L' ≤ L := by
    intro L hL L' hL'
    rw [hT, List.mem_toFinset] at hL hL'
    exact hcomp L hL L' hL'
  let s : ι → Submodule F (Fin d → F) → ℕ := fun e W => (T.filter fun L' => v e ∉ W ⊔ L').card
  let c : Submodule F (Fin d → F) → ℕ := fun L => (T.filter fun L' => L' ≤ L).card
  have hsc : ∀ e W, ∀ L ∈ C, (v e ∉ W ⊔ L ↔ c L ≤ s e W) := by
    intro e W L hL
    exact CHNAux.score_iff T hTc (v e) W L (by rw [hT, List.mem_toFinset]; exact hL)
  -- weights on the safe states
  let w : ι → Submodule F (Fin d → F) → ℝ := fun e W => if e ∈ X ∧ v e ∉ W then μ e W else 0
  have hw : ∀ e, ∀ W ∈ (μ e).support, 0 ≤ w e W := by
    intro e W _
    simp only [w]
    split_ifs with h
    · exact hnn e h.1 W
    · exact le_rfl
  choose q hq01 hqsum using fun e => CHNAux.fill (μ e).support (w e) (hw e) (s e) τ hτ0
  let p : ι → Submodule F (Fin d → F) → ℝ := fun e W =>
    if e ∈ OPT F v X ∧ v e ∉ W then q e W else 0
  -- mass of the safe states
  have hFe : ∀ e ∈ OPT F v X, τ ≤ ∑ W ∈ (μ e).support, w e W := by
    intro e he
    have heX := hOPTX e he
    have h := hDI e heX (Submodule.span F {v e})
    rw [finrank_span_singleton (hne0 e he)] at h
    have h2 : (∑ W ∈ (μ e).support, μ e W * dimInter W (Submodule.span F {v e})) =
        1 - ∑ W ∈ (μ e).support, w e W := by
      rw [← hsum1 e heX, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro W _
      simp only [dimInter, w, CHNAux.finrank_inf_span (v e) (hne0 e he) W]
      by_cases hv : v e ∈ W <;> simp [hv, heX]
    rw [h2, Nat.cast_one, mul_one] at h
    linarith
  have htot : ∀ e ∈ OPT F v X, (∑ W ∈ (μ e).support, w e W * q e W) = τ := by
    intro e he
    have h := hqsum e 0
    simp only [Nat.zero_le, if_true] at h
    rw [h, min_eq_left (hFe e he)]
  have hH : ∀ e ∈ OPT F v X, ∀ L ∈ C,
      (∑ W ∈ (μ e).support, if v e ∉ W ⊔ L then w e W * q e W else 0) =
        min τ (∑ W ∈ (μ e).support, if v e ∉ W ⊔ L then μ e W else 0) := by
    intro e he L hL
    have heX := hOPTX e he
    have h := hqsum e (c L)
    have e1 : (∑ W ∈ (μ e).support, if v e ∉ W ⊔ L then w e W * q e W else 0) =
        ∑ W ∈ (μ e).support, if c L ≤ s e W then w e W * q e W else 0 := by
      apply Finset.sum_congr rfl; intro W _; exact if_congr (hsc e W L hL) rfl rfl
    have e2 : (∑ W ∈ (μ e).support, if v e ∉ W ⊔ L then μ e W else 0) =
        ∑ W ∈ (μ e).support, if c L ≤ s e W then w e W else 0 := by
      apply Finset.sum_congr rfl; intro W _
      rw [(if_congr (hsc e W L hL) rfl rfl :
        (if v e ∉ W ⊔ L then w e W else 0) = if c L ≤ s e W then w e W else 0).symm]
      simp only [w]
      by_cases h1 : v e ∈ W ⊔ L
      · simp [h1]
      · have h2 : v e ∉ W := fun h3 => h1 (Submodule.mem_sup_left h3)
        simp [h1, h2, heX]
    rw [e1, e2, h]
  -- expectation as a finite sum
  have hexp : ∀ (m : Dist F d) (f : Submodule F (Fin d → F) → ℝ),
      expect m f = ∑ W ∈ m.support, m W * f W := fun m f => rfl
  have hpw : ∀ e ∈ OPT F v X, ∀ W, μ e W * p e W = w e W * q e W := by
    intro e he W
    have heX := hOPTX e he
    simp only [p, w]
    by_cases hv : v e ∈ W <;> simp [hv, he, heX]
  refine ⟨p, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e _ W _
    simp only [p]
    split_ifs
    · exact hq01 e W
    · exact ⟨le_rfl, zero_le_one⟩
  · intro e _ W _ h
    simp only [p]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · exact h h1
    · exact h2 h
  · intro e he
    change expect (μ e) (p e) = τ
    rw [hexp, ← htot e he]
    exact Finset.sum_congr rfl fun W _ => hpw e he W
  · intro L hL
    -- per-element bound
    have hB : ∀ e ∈ X, ue (μ e) L + expect (μ e) (fun W => p e W * Delta v e W L) ≤
        (1 - τ) * (Module.finrank F ↥L : ℝ) + (if e ∈ OPT F v X ∧ v e ∈ L then τ else 0) := by
      intro e heX
      have hue : ue (μ e) L = ∑ W ∈ (μ e).support, μ e W * dimInter W L := rfl
      by_cases he : e ∈ OPT F v X
      · by_cases hvL : v e ∈ L
        · have hq : expect (μ e) (fun W => p e W * Delta v e W L) = τ := by
            rw [hexp, ← htot e he]
            apply Finset.sum_congr rfl
            intro W _
            rw [← mul_assoc, hpw e he W]
            by_cases hv : v e ∈ W
            · simp [w, hv]
            · rw [Delta, dimInter, dimInter, CHNAux.delta_eq (v e) W L hv,
                if_pos (Submodule.mem_sup_right hvL)]; ring
          rw [hq, if_pos ⟨he, hvL⟩, hue]
          linarith [hDI e heX L]
        · -- the case e ∉ L, (10)–(13)
          set mH := ∑ W ∈ (μ e).support, if v e ∉ W ⊔ L then μ e W else 0 with hmH
          have hq : expect (μ e) (fun W => p e W * Delta v e W L) = τ - min τ mH := by
            rw [hexp, ← hH e he L hL, ← htot e he, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro W _
            rw [← mul_assoc, hpw e he W]
            by_cases hv : v e ∈ W
            · simp [w, hv]
            · rw [Delta, dimInter, dimInter, CHNAux.delta_eq (v e) W L hv]
              by_cases h1 : v e ∈ W ⊔ L <;> simp [h1]
          have hup : ue (μ e) (L ⊔ Submodule.span F {v e}) = ue (μ e) L + (1 - mH) := by
            have : ue (μ e) (L ⊔ Submodule.span F {v e}) - ue (μ e) L = 1 - mH := by
              rw [ue, ue, hexp, hexp, ← Finset.sum_sub_distrib, ← hsum1 e heX, hmH,
                ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro W _
              rw [← mul_sub, dimInter, dimInter, CHNAux.dimInter_sup_span (v e) W L hvL]
              by_cases h1 : v e ∈ W ⊔ L <;> simp [h1]
            linarith
          have hDI2 := hDI e heX (L ⊔ Submodule.span F {v e})
          have hfr : (Module.finrank F ↥(L ⊔ Submodule.span F {v e}) : ℝ) =
              Module.finrank F ↥L + 1 := by
            rw [CHNAux.finrank_sup_span, if_neg hvL]; push_cast; ring
          rw [hfr, ← hexp] at hDI2
          change ue (μ e) (L ⊔ Submodule.span F {v e}) ≤ _ at hDI2
          rw [hq, if_neg (fun h => hvL h.2)]
          have hDL := hDI e heX L
          rw [← hue] at hDL
          rcases le_total τ mH with h | h
          · rw [min_eq_left h]; linarith
          · rw [min_eq_right h]; linarith
      · have hq : expect (μ e) (fun W => p e W * Delta v e W L) = 0 := by
          rw [hexp]
          apply Finset.sum_eq_zero
          intro W _
          simp [p, he]
        rw [hq, if_neg (fun h => he h.1), hue]
        linarith [hDI e heX L]
    -- independence: |OPT(X) ∩ L| ≤ dim L
    set T' := X.filter (fun e => e ∈ OPT F v X ∧ v e ∈ L) with hT'
    have hcardT : (T'.card : ℝ) ≤ Module.finrank F ↥L := by
      have hsubT : (T' : Set ι) ⊆ (OPT F v X : Set ι) := by
        intro x hx
        simp only [hT', Finset.coe_filter, Set.mem_setOf_eq] at hx
        exact hx.2.1
      have hli : LinearIndepOn F v (T' : Set ι) := (hInd X).mono hsubT
      have hmemL : ∀ x : (T' : Set ι), v x ∈ L := by
        intro x
        have := x.2
        simp only [hT', Finset.coe_filter, Set.mem_setOf_eq] at this
        exact this.2.2
      have hli2 : LinearIndependent F (fun x : (T' : Set ι) => (⟨v x, hmemL x⟩ : ↥L)) := by
        apply LinearIndependent.of_comp L.subtype
        exact hli
      have := hli2.fintype_card_le_finrank
      have h3 : T'.card ≤ Module.finrank F ↥L := by simpa using this
      exact_mod_cast h3
    have hsumB := Finset.sum_le_sum hB
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsumB
    rw [← hT'] at hsumB
    unfold gp
    have hτ' : τ * (X.card : ℝ) = k + τ := by linarith
    have hL0 : (0 : ℝ) ≤ Module.finrank F ↥L := by positivity
    nlinarith
