-- Prove2me | solution 1 for WeldedTreeLB.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:38:13.255091+00:00
-- url     : https://prove2.me/submissions/c4873d00-9e02-445c-8517-3375774c38b3

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead
import Definitions.hex_5a.hex_b8.Def_WeldedTreeLB_Placement

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open WeldedTreeLB

namespace A3Aux

variable {Φ V : Type} [Fintype Φ] [DecidableEq Φ] [DecidableEq V]

/-- The fiber bound: on vectors living on the fibers `X = v`, `v ∈ Vs`, with the weight `μ`,
restricting to an event of conditional probability at most `p` multiplies the squared norm by at
most `p`. -/
lemma fiber_bound (μ : Φ → ℝ) (hμ : ∀ φ, 0 ≤ μ φ) (X : Φ → V) (Vs : Finset V) (B : Φ → Prop)
    [DecidablePred B] (p : ℝ)
    (hcond : ∀ v ∈ Vs, ∑ φ ∈ Finset.univ.filter (fun φ => B φ ∧ X φ = v), μ φ ≤
      p * ∑ φ ∈ Finset.univ.filter (fun φ => X φ = v), μ φ)
    (c : V → ℂ) :
    ∑ φ, (if B φ then ‖(Real.sqrt (μ φ) : ℂ) * (if X φ ∈ Vs then c (X φ) else 0)‖ ^ 2 else 0) ≤
      p * ∑ φ, ‖(Real.sqrt (μ φ) : ℂ) * (if X φ ∈ Vs then c (X φ) else 0)‖ ^ 2 := by
  have hn : ∀ φ, ‖(Real.sqrt (μ φ) : ℂ) * (if X φ ∈ Vs then c (X φ) else 0)‖ ^ 2 =
      if X φ ∈ Vs then μ φ * ‖c (X φ)‖ ^ 2 else 0 := by
    intro φ
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hμ φ)]
    · simp
  simp only [hn]
  -- group by fibers
  have hL : ∑ φ, (if B φ then (if X φ ∈ Vs then μ φ * ‖c (X φ)‖ ^ 2 else 0) else 0) =
      ∑ v ∈ Vs, ‖c v‖ ^ 2 * ∑ φ ∈ Finset.univ.filter (fun φ => B φ ∧ X φ = v), μ φ := by
    have e1 : ∑ φ, (if B φ then (if X φ ∈ Vs then μ φ * ‖c (X φ)‖ ^ 2 else 0) else 0) =
        ∑ φ ∈ Finset.univ.filter (fun φ => B φ ∧ X φ ∈ Vs), μ φ * ‖c (X φ)‖ ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro φ _
      by_cases hB : B φ <;> by_cases hX : X φ ∈ Vs <;> simp [hB, hX]
    rw [e1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun φ => B φ ∧ X φ ∈ Vs))
      (t := Vs) (g := X) (fun φ hφ => (Finset.mem_filter.mp hφ).2.2)]
    · apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mul_sum, Finset.filter_filter]
      apply Finset.sum_congr
      · ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hB, _⟩, hX⟩; exact ⟨hB, hX⟩
        · rintro ⟨hB, hX⟩; exact ⟨⟨hB, hX ▸ hv⟩, hX⟩
      · intro φ hφ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
        rw [hφ.2]
        ring
  have hR : ∑ φ, (if X φ ∈ Vs then μ φ * ‖c (X φ)‖ ^ 2 else 0) =
      ∑ v ∈ Vs, ‖c v‖ ^ 2 * ∑ φ ∈ Finset.univ.filter (fun φ => X φ = v), μ φ := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun φ => X φ ∈ Vs))
      (t := Vs) (g := X) (fun φ hφ => (Finset.mem_filter.mp hφ).2)]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mul_sum, Finset.filter_filter]
    apply Finset.sum_congr
    · ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hX⟩; exact hX
      · intro hX; exact ⟨hX ▸ hv, hX⟩
    · intro φ hφ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      rw [hφ]
      ring
  have hite : ∀ φ, (if B φ then (if X φ ∈ Vs then μ φ * ‖c (X φ)‖ ^ 2 else 0) else 0) =
      (if B φ then (if X φ ∈ Vs then μ φ * ‖c (X φ)‖ ^ 2 else 0) else 0) := fun _ => rfl
  rw [hL, hR, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have := hcond v hv
  have h0 : 0 ≤ ‖c v‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h0]

/-- Restricting a sum to an event, via Cauchy–Schwarz over the active indices. -/
lemma comb {K : Type} [Fintype K] [DecidableEq K] (A : Finset K) (α : K → Hil Φ)
    (T : Hil Φ →L[ℂ] Hil Φ) (p : ℝ) (h0 : ∀ k ∉ A, α k = 0)
    (hk : ∀ k ∈ A, ‖T (α k)‖ ^ 2 ≤ p * ‖α k‖ ^ 2) :
    ‖T (∑ k, α k)‖ ^ 2 ≤ A.card * p * ∑ k, ‖α k‖ ^ 2 := by
  have hsum : ∑ k, α k = ∑ k ∈ A, α k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk'
    exact h0 k hk'
  have hsum2 : ∑ k, ‖α k‖ ^ 2 = ∑ k ∈ A, ‖α k‖ ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk'
    rw [h0 k hk', norm_zero]; norm_num
  rw [hsum, hsum2, map_sum]
  have h1 : ‖∑ k ∈ A, T (α k)‖ ≤ ∑ k ∈ A, ‖T (α k)‖ := norm_sum_le _ _
  have h2 : ‖∑ k ∈ A, T (α k)‖ ^ 2 ≤ (∑ k ∈ A, ‖T (α k)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := sq_sum_le_card_mul_sum_sq (s := A) (f := fun k => ‖T (α k)‖)
  have h4 : ∑ k ∈ A, ‖T (α k)‖ ^ 2 ≤ ∑ k ∈ A, p * ‖α k‖ ^ 2 := Finset.sum_le_sum hk
  rw [← Finset.mul_sum] at h4
  have hc : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  calc ‖∑ k ∈ A, T (α k)‖ ^ 2 ≤ (∑ k ∈ A, ‖T (α k)‖) ^ 2 := h2
    _ ≤ A.card * ∑ k ∈ A, ‖T (α k)‖ ^ 2 := h3
    _ ≤ A.card * (p * ∑ k ∈ A, ‖α k‖ ^ 2) := mul_le_mul_of_nonneg_left h4 hc
    _ = A.card * p * ∑ k ∈ A, ‖α k‖ ^ 2 := by ring

lemma diagProj_apply' (B : Φ → Prop) [DecidablePred B] (u : Hil Φ) (φ : Φ) :
    (diagProj B : Op Φ) u φ = if B φ then u φ else 0 := by
  unfold diagProj ofMat
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma norm_diagProj_sq (B : Φ → Prop) [DecidablePred B] (u : Hil Φ) :
    ‖(diagProj B : Op Φ) u‖ ^ 2 = ∑ φ, (if B φ then ‖u φ‖ ^ 2 else 0) := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro φ _
  rw [diagProj_apply']
  split_ifs <;> simp

end A3Aux

open A3Aux in
lemma muC_nonneg {n : ℕ} (σ : Sector n) (i : Fin σ.q) (φ : PlC σ i) : 0 ≤ muC σ i φ := by
  have hw : ∀ ψ, 0 ≤ wCore σ i ψ := by
    intro ψ
    unfold wCore
    apply mul_nonneg
    · unfold theta; split_ifs <;> norm_num
    · apply Finset.prod_nonneg; intro a _
      apply Finset.prod_nonneg; intro b _
      apply Finset.prod_nonneg; intro c _
      split_ifs
      · unfold Qk; split_ifs <;> first | norm_num | positivity
      · norm_num
  unfold muC
  exact div_nonneg (hw φ) (Finset.sum_nonneg (fun ψ _ => hw ψ))

open A3Aux in
lemma part1 {n : ℕ} (σ : Sector n) (i : Fin σ.q) (coll : Finset (Fin (σ.core i).m × Om n))
    (B : PlC σ i → Prop) (p : ℝ)
    (hA : ∀ av ∈ coll, AllowedAnchor σ i av.1 av.2)
    (hp : ∀ av ∈ coll, condProbC σ i B av.1 av.2 ≤ p)
    (α : Fin (σ.core i).m → Hil (PlC σ i))
    (hα : ∀ a, α a ∈ Submodule.span ℂ {w | ∃ v, (a, v) ∈ coll ∧ w = bInd σ i a v}) :
    ‖(by classical exact diagProj B : Op (PlC σ i)) (Fsum σ i α)‖ ^ 2 ≤
      ((coll.image Prod.fst).card : ℝ) * p * dsNormSq σ i α := by
  classical
  unfold Fsum dsNormSq
  apply comb (coll.image Prod.fst) α _ p
  · intro a ha
    have hempty : {w | ∃ v, (a, v) ∈ coll ∧ w = bInd σ i a v} = ∅ := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro v hv
      exact absurd (Finset.mem_image.mpr ⟨(a, v), hv, rfl⟩) ha
    have h := hα a
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at h
    exact h
  · intro a _
    set Vs := (coll.filter (fun x => x.1 = a)).image Prod.snd with hVs
    have key : ∀ u ∈ Submodule.span ℂ {w | ∃ v, (a, v) ∈ coll ∧ w = bInd σ i a v},
        ∃ c : Om n → ℂ, ∀ φ, u φ =
          (Real.sqrt (muC σ i φ) : ℂ) * (if φ a ∈ Vs then c (φ a) else 0) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨v, hv, rfl⟩ := hw
        have hvV : v ∈ Vs := Finset.mem_image.mpr ⟨(a, v), Finset.mem_filter.mpr ⟨hv, rfl⟩, rfl⟩
        refine ⟨fun w => if w = v then ((Real.sqrt (probAt σ i a v))⁻¹ : ℂ) else 0, fun φ => ?_⟩
        unfold bInd vecC
        simp only [PiLp.toLp_apply]
        by_cases h : φ a = v
        · rw [if_pos h, if_pos (h ▸ hvV)]
        · rw [if_neg h]
          split_ifs <;> simp
      | zero => exact ⟨0, fun φ => by simp⟩
      | add u w _ _ hu hw =>
        obtain ⟨c1, h1⟩ := hu
        obtain ⟨c2, h2⟩ := hw
        refine ⟨c1 + c2, fun φ => ?_⟩
        rw [PiLp.add_apply, h1, h2]
        split_ifs <;> simp [mul_add]
      | smul k u _ hu =>
        obtain ⟨c1, h1⟩ := hu
        refine ⟨k • c1, fun φ => ?_⟩
        rw [PiLp.smul_apply, h1]
        split_ifs <;> simp [smul_eq_mul]; ring
    obtain ⟨c, hc⟩ := key (α a) (hα a)
    rw [norm_diagProj_sq, EuclideanSpace.norm_sq_eq]
    simp only [hc]
    apply fiber_bound (muC σ i) (muC_nonneg σ i) (fun φ => φ a) Vs B p _ c
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hxa : x.1 = a := (Finset.mem_filter.mp hx).2
    have hxc : x ∈ coll := (Finset.mem_filter.mp hx).1
    have hcp := hp x hxc
    have hpos := (hA x hxc).2
    rw [hxa] at hcp hpos
    unfold condProbC at hcp
    rw [div_le_iff₀ hpos] at hcp
    unfold probAt at hcp
    convert hcp using 2

open A3Aux in
lemma part2 {n : ℕ} (σ : Sector n) (i j : Fin σ.q)
    (coll : Finset ((Fin (σ.core i).m × Om n) × (Fin (σ.core j).m × Om n)))
    (B : PlC σ i × PlC σ j → Prop) (p : ℝ)
    (hA : ∀ x ∈ coll, AllowedAnchor σ i x.1.1 x.1.2 ∧ AllowedAnchor σ j x.2.1 x.2.2)
    (hp : ∀ x ∈ coll, condProb2 σ i j B x.1.1 x.1.2 x.2.1 x.2.2 ≤ p)
    (α : Fin (σ.core i).m × Fin (σ.core j).m → Hil (PlC σ i × PlC σ j))
    (hα : ∀ ab, α ab ∈ Submodule.span ℂ {w | ∃ v vb, ((ab.1, v), (ab.2, vb)) ∈ coll ∧
      w = WithLp.toLp 2 fun φ : PlC σ i × PlC σ j => bInd σ i ab.1 v φ.1 * bInd σ j ab.2 vb φ.2}) :
    ‖(by classical exact diagProj B : Op (PlC σ i × PlC σ j)) (∑ ab, α ab)‖ ^ 2 ≤
      ((coll.image fun x => (x.1.1, x.2.1)).card : ℝ) * p * ∑ ab, ‖α ab‖ ^ 2 := by
  classical
  apply comb (coll.image fun x => (x.1.1, x.2.1)) α _ p
  · intro ab hab
    have hempty : {w | ∃ v vb, ((ab.1, v), (ab.2, vb)) ∈ coll ∧
        w = WithLp.toLp 2 fun φ : PlC σ i × PlC σ j => bInd σ i ab.1 v φ.1 * bInd σ j ab.2 vb φ.2} =
        (∅ : Set (Hil (PlC σ i × PlC σ j))) := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro v vb hv
      exact absurd (Finset.mem_image.mpr ⟨((ab.1, v), (ab.2, vb)), hv, rfl⟩) hab
    have h := hα ab
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at h
    exact h
  · intro ab _
    set Vs := (coll.filter (fun x => x.1.1 = ab.1 ∧ x.2.1 = ab.2)).image
      (fun x => (x.1.2, x.2.2)) with hVs
    set μ2 : PlC σ i × PlC σ j → ℝ := fun φ => muC σ i φ.1 * muC σ j φ.2 with hμ2
    have hμ2n : ∀ φ, 0 ≤ μ2 φ := fun φ => mul_nonneg (muC_nonneg σ i φ.1) (muC_nonneg σ j φ.2)
    have hsq : ∀ φ : PlC σ i × PlC σ j, ((Real.sqrt (μ2 φ) : ℝ) : ℂ) =
        (Real.sqrt (muC σ i φ.1) : ℂ) * (Real.sqrt (muC σ j φ.2) : ℂ) := by
      intro φ
      rw [hμ2, Real.sqrt_mul (muC_nonneg σ i φ.1)]
      push_cast
      rfl
    have key : ∀ u ∈ Submodule.span ℂ {w | ∃ v vb, ((ab.1, v), (ab.2, vb)) ∈ coll ∧
        w = WithLp.toLp 2 fun φ : PlC σ i × PlC σ j => bInd σ i ab.1 v φ.1 * bInd σ j ab.2 vb φ.2},
        ∃ c : Om n × Om n → ℂ, ∀ φ, u φ = (Real.sqrt (μ2 φ) : ℂ) *
          (if (φ.1 ab.1, φ.2 ab.2) ∈ Vs then c (φ.1 ab.1, φ.2 ab.2) else 0) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨v, vb, hv, rfl⟩ := hw
        have hvV : (v, vb) ∈ Vs := Finset.mem_image.mpr
          ⟨((ab.1, v), (ab.2, vb)), Finset.mem_filter.mpr ⟨hv, rfl, rfl⟩, rfl⟩
        refine ⟨fun xy => if xy = (v, vb) then ((Real.sqrt (probAt σ i ab.1 v))⁻¹ : ℂ) *
          ((Real.sqrt (probAt σ j ab.2 vb))⁻¹ : ℂ) else 0, fun φ => ?_⟩
        simp only [PiLp.toLp_apply]
        unfold bInd vecC
        simp only [PiLp.toLp_apply]
        rw [hsq]
        by_cases h1 : φ.1 ab.1 = v
        · by_cases h2 : φ.2 ab.2 = vb
          · have h12 : (φ.1 ab.1, φ.2 ab.2) = (v, vb) := by rw [h1, h2]
            rw [if_pos h1, if_pos h2, if_pos (h12 ▸ hvV), if_pos h12]
            ring
          · have h12 : (φ.1 ab.1, φ.2 ab.2) ≠ (v, vb) := fun h => h2 (Prod.mk.inj h).2
            rw [if_neg h2, if_neg h12]
            split_ifs <;> simp
        · have h12 : (φ.1 ab.1, φ.2 ab.2) ≠ (v, vb) := fun h => h1 (Prod.mk.inj h).1
          rw [if_neg h1, if_neg h12]
          split_ifs <;> simp
      | zero => exact ⟨0, fun φ => by simp⟩
      | add u w _ _ hu hw =>
        obtain ⟨c1, h1⟩ := hu
        obtain ⟨c2, h2⟩ := hw
        refine ⟨c1 + c2, fun φ => ?_⟩
        rw [PiLp.add_apply, h1, h2]
        split_ifs <;> simp [mul_add]
      | smul k u _ hu =>
        obtain ⟨c1, h1⟩ := hu
        refine ⟨k • c1, fun φ => ?_⟩
        rw [PiLp.smul_apply, h1]
        split_ifs <;> simp [smul_eq_mul]; ring
    obtain ⟨c, hc⟩ := key (α ab) (hα ab)
    rw [norm_diagProj_sq, EuclideanSpace.norm_sq_eq]
    simp only [hc]
    apply fiber_bound μ2 hμ2n (fun φ => (φ.1 ab.1, φ.2 ab.2)) Vs B p _ c
    intro vw hvw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hvw
    have hxc : x ∈ coll := (Finset.mem_filter.mp hx).1
    have hxab : x.1.1 = ab.1 ∧ x.2.1 = ab.2 := (Finset.mem_filter.mp hx).2
    have hcp := hp x hxc
    have hpos1 := (hA x hxc).1.2
    have hpos2 := (hA x hxc).2.2
    rw [hxab.1, hxab.2] at hcp
    rw [hxab.1] at hpos1
    rw [hxab.2] at hpos2
    unfold condProb2 at hcp
    rw [div_le_iff₀ (mul_pos hpos1 hpos2)] at hcp
    have hden : ∑ φ ∈ Finset.univ.filter (fun φ : PlC σ i × PlC σ j =>
        (φ.1 ab.1, φ.2 ab.2) = (x.1.2, x.2.2)), μ2 φ =
        probAt σ i ab.1 x.1.2 * probAt σ j ab.2 x.2.2 := by
      unfold probAt
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr
      · ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.mk.injEq]
      · intro φ _; rfl
    rw [hden]
    convert hcp using 2
    all_goals (ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq])


/-- **Lemma A.3** (Restriction to an event; arXiv:2609.26712v1, Lemma A.3, p. 33, eq. (106)). Let
`F_{i,*}` be the restriction of `F_i` to a collection of allowed anchors `X_{i,a} = v` involving `ℓ`
distinct core vertices (each summand restricted to the span of the selected indicators `b_{i,a,v}`).
If `Pr_{μ_i}[B | X_{i,a} = v] ≤ p` for every anchor of the collection, then `‖1_B F_{i,*}‖² ≤ ℓ p`.
The same holds for `F_i ⊗ F_j` (distinct cores) restricted to a collection of pairs of anchors, with
`p` bounding the conditional probability given both anchors and `ℓ` counting the distinct pairs of
core vertices. -/
theorem solution (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (σ : Sector n) (hσ : σ.Realized) :
    (∀ (i : Fin σ.q) (coll : Finset (Fin (σ.core i).m × Om n)) (B : PlC σ i → Prop) (p : ℝ),
      (∀ av ∈ coll, AllowedAnchor σ i av.1 av.2) →
      (∀ av ∈ coll, condProbC σ i B av.1 av.2 ≤ p) →
      ∀ α : Fin (σ.core i).m → Hil (PlC σ i),
        (∀ a, α a ∈ Submodule.span ℂ {w | ∃ v, (a, v) ∈ coll ∧ w = bInd σ i a v}) →
        ‖(by classical exact diagProj B : Op (PlC σ i)) (Fsum σ i α)‖ ^ 2 ≤
          ((coll.image Prod.fst).card : ℝ) * p * dsNormSq σ i α) ∧
    (∀ (i j : Fin σ.q), i ≠ j →
      ∀ (coll : Finset ((Fin (σ.core i).m × Om n) × (Fin (σ.core j).m × Om n)))
        (B : PlC σ i × PlC σ j → Prop) (p : ℝ),
      (∀ x ∈ coll, AllowedAnchor σ i x.1.1 x.1.2 ∧ AllowedAnchor σ j x.2.1 x.2.2) →
      (∀ x ∈ coll, condProb2 σ i j B x.1.1 x.1.2 x.2.1 x.2.2 ≤ p) →
      ∀ α : Fin (σ.core i).m × Fin (σ.core j).m → Hil (PlC σ i × PlC σ j),
        (∀ ab, α ab ∈ Submodule.span ℂ {w | ∃ v vb, ((ab.1, v), (ab.2, vb)) ∈ coll ∧
          w = WithLp.toLp 2 fun φ : PlC σ i × PlC σ j => bInd σ i ab.1 v φ.1 * bInd σ j ab.2 vb φ.2}) →
        ‖(by classical exact diagProj B : Op (PlC σ i × PlC σ j)) (∑ ab, α ab)‖ ^ 2 ≤
          ((coll.image fun x => (x.1.1, x.2.1)).card : ℝ) * p * ∑ ab, ‖α ab‖ ^ 2) := by
  exact ⟨fun i coll B p hA hp α hα => part1 σ i coll B p hA hp α hα,
    fun i j _ coll B p hA hp α hα => part2 σ i j coll B p hA hp α hα⟩
