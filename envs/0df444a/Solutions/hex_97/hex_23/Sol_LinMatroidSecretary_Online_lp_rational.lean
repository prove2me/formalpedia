-- Prove2me | solution 1 for LinMatroidSecretary.Online.lp_rational
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:01:05.758667+00:00
-- url     : https://prove2.me/submissions/a8fa724b-df7c-4274-aec9-0c51aac8e353

import Mathlib
import Definitions.hex_7b.hex_62.Def_LinMatroidSecretary_Online_DimensionLP
import Theorems.hex_a4.hex_c3.Thm_OAI_Optimization_LinearProgramming_Compression_exists_small_rat_feasible

open LinMatroidSecretary.Online
set_option linter.unusedSectionVars false

namespace RATaux

theorem rat_feasible {κ ι' : Type*} [Fintype κ] [Fintype ι'] [DecidableEq κ]
    (A : ι' → κ → ℚ) (b : ι' → ℚ)
    (h : ∃ x : κ → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) :
    ∃ q : κ → ℚ, ∀ i, ∑ j, A i j * q j ≤ b i := by
  classical
  set B : ℕ := 1 + ∑ i, ∑ j, ((A i j).num.natAbs + (A i j).den) +
    ∑ i, ((b i).num.natAbs + (b i).den) with hBdef
  have hB : 1 ≤ B := by omega
  have hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B := by
    intro i j
    have h1 : (A i j).num.natAbs + (A i j).den ≤ ∑ j', ((A i j').num.natAbs + (A i j').den) :=
      Finset.single_le_sum (f := fun j' => (A i j').num.natAbs + (A i j').den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j', ((A i j').num.natAbs + (A i j').den) ≤
        ∑ i', ∑ j', ((A i' j').num.natAbs + (A i' j').den) :=
      Finset.single_le_sum (f := fun i' => ∑ j', ((A i' j').num.natAbs + (A i' j').den))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    constructor <;> omega
  have hb : ∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B := by
    intro i
    have h1 : (b i).num.natAbs + (b i).den ≤ ∑ i', ((b i').num.natAbs + (b i').den) :=
      Finset.single_le_sum (f := fun i' => (b i').num.natAbs + (b i').den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    constructor <;> omega
  obtain ⟨x, hx⟩ := h
  have hne : ∃ x : κ → ℝ, ((Matrix.of A).map (fun z : ℚ => (z : ℝ))).mulVec x ≤
      fun i => ((b i : ℚ) : ℝ) := by
    refine ⟨x, fun i => ?_⟩
    simpa [Matrix.mulVec, dotProduct] using hx i
  obtain ⟨q, hq, -⟩ :=
    OAI.Optimization.LinearProgramming.Compression.exists_small_rat_feasible (K := ℝ)
      (Matrix.of A) b hB hA hb hne
  refine ⟨q, fun i => ?_⟩
  simpa [Matrix.mulVec, dotProduct] using hq i

theorem expect_eq {F : Type*} [Field F] {d : ℕ} (μ : Dist F d)
    (f : Submodule F (Fin d → F) → ℝ) : expect μ f = ∑ W ∈ μ.support, μ W * f W := rfl


section
variable {F : Type*} [Field F] {d : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
  [Fintype (Submodule F (Fin d → F))]

noncomputable def dq (W L : Submodule F (Fin d → F)) : ℚ := (Module.finrank F ↥(W ⊓ L) : ℚ)

noncomputable def Δq (v : ι → Fin d → F) (e : ι) (W L : Submodule F (Fin d → F)) : ℚ :=
  dq (W ⊔ Submodule.span F {v e}) L - dq W L

open Classical in
noncomputable def ub (v : ι → Fin d → F) (Y : Finset ι) (μ : ι → Dist F d)
    (j : ι × Submodule F (Fin d → F)) : ℚ :=
  if j.1 ∈ Y ∧ j.2 ∈ (μ j.1).support ∧ ¬ (j.1 ∉ OPT F v Y ∨ v j.1 ∈ j.2) then 1 else 0

open Classical in
noncomputable def coefE (μq : ι → Submodule F (Fin d → F) → ℚ) (e : ι)
    (j : ι × Submodule F (Fin d → F)) : ℚ :=
  if j.1 = e then μq e j.2 else 0

open Classical in
noncomputable def coefL (v : ι → Fin d → F) (Y : Finset ι) (μq : ι → Submodule F (Fin d → F) → ℚ)
    (L : Submodule F (Fin d → F)) (j : ι × Submodule F (Fin d → F)) : ℚ :=
  if j.1 ∈ Y then μq j.1 j.2 * Δq v j.1 j.2 L else 0

noncomputable def constL (Y : Finset ι) (k : ℕ) (μ : ι → Dist F d)
    (μq : ι → Submodule F (Fin d → F) → ℚ) (L : Submodule F (Fin d → F)) : ℚ :=
  -((Y.card : ℚ) - k) * (Module.finrank F ↥L : ℚ) +
    ∑ e ∈ Y, ∑ W ∈ (μ e).support, μq e W * dq W L

open Classical in
noncomputable def Amat (v : ι → Fin d → F) (Y : Finset ι) (μq : ι → Submodule F (Fin d → F) → ℚ) :
    (((ι × Submodule F (Fin d → F)) × Bool) ⊕ ((ι × Bool) ⊕ Submodule F (Fin d → F))) →
      ι × Submodule F (Fin d → F) → ℚ
  | Sum.inl (j, true) => fun j' => if j' = j then 1 else 0
  | Sum.inl (j, false) => fun j' => if j' = j then -1 else 0
  | Sum.inr (Sum.inl (e, true)) => fun j' => if e ∈ OPT F v Y then coefE μq e j' else 0
  | Sum.inr (Sum.inl (e, false)) => fun j' => if e ∈ OPT F v Y then -coefE μq e j' else 0
  | Sum.inr (Sum.inr L) => fun j' => if L ≤ spanOf v Y then coefL v Y μq L j' else 0

open Classical in
noncomputable def bvec (v : ι → Fin d → F) (Y : Finset ι) (k : ℕ) (μ : ι → Dist F d)
    (μq : ι → Submodule F (Fin d → F) → ℚ) :
    (((ι × Submodule F (Fin d → F)) × Bool) ⊕ ((ι × Bool) ⊕ Submodule F (Fin d → F))) → ℚ
  | Sum.inl (j, true) => ub v Y μ j
  | Sum.inl (_, false) => 0
  | Sum.inr (Sum.inl (e, true)) => if e ∈ OPT F v Y then (k : ℚ) / ((Y.card : ℚ) - 1) else 0
  | Sum.inr (Sum.inl (e, false)) => if e ∈ OPT F v Y then -((k : ℚ) / ((Y.card : ℚ) - 1)) else 0
  | Sum.inr (Sum.inr L) => if L ≤ spanOf v Y then -constL Y k μ μq L else 0

open Classical in
theorem sum_single (j : ι × Submodule F (Fin d → F)) (c : ℚ) (y : ι × Submodule F (Fin d → F) → ℝ) :
    ∑ j', (((if j' = j then c else 0 : ℚ)) : ℝ) * y j' = (c : ℝ) * y j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

section lemmas
variable (v : ι → Fin d → F) (Y : Finset ι) (k : ℕ) (μ : ι → Dist F d)
  (μq : ι → Submodule F (Fin d → F) → ℚ) (hμq : ∀ e ∈ Y, ∀ W, (μq e W : ℝ) = μ e W)
include hμq

theorem sumE (e : ι) (he : e ∈ Y) (y : ι × Submodule F (Fin d → F) → ℝ) :
    ∑ j, (coefE μq e j : ℝ) * y j = expect (μ e) (fun W => y (e, W)) := by
  classical
  rw [expect_eq, Fintype.sum_prod_type]
  simp only [coefE]
  rw [Finset.sum_eq_single e]
  · simp only [if_true]
    symm
    rw [Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun W _ => ?_
      rw [hμq e he W]
    · intro W _ hW
      rw [Finsupp.notMem_support_iff.1 hW, zero_mul]
  · intro b _ hb
    simp [hb]
  · simp

theorem sumL (L : Submodule F (Fin d → F)) (y : ι × Submodule F (Fin d → F) → ℝ) :
    ∑ j, (coefL v Y μq L j : ℝ) * y j =
      ∑ e ∈ Y, expect (μ e) (fun W => y (e, W) * Delta v e W L) := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [coefL]
  rw [← Finset.sum_subset (Finset.subset_univ Y)]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [expect_eq]
    simp only [he, if_true]
    symm
    rw [Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun W _ => ?_
      rw [← hμq e he W]
      simp only [Delta, dimInter, Δq, dq]
      push_cast
      ring
    · intro W _ hW
      rw [Finsupp.notMem_support_iff.1 hW, zero_mul]
  · intro e _ he
    simp [he]

theorem constL_cast (L : Submodule F (Fin d → F)) :
    (constL Y k μ μq L : ℝ) =
      -((Y.card : ℝ) - k) * (Module.finrank F ↥L : ℝ) + ∑ e ∈ Y, ue (μ e) L := by
  classical
  simp only [constL, ue, expect_eq, dimInter, dq]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun W _ => ?_
  rw [hμq e he W]

end lemmas
end
set_option linter.unusedSectionVars false

end RATaux

open RATaux in
theorem solution {F : Type*} [Field F] [Fintype F] {d : ℕ} {ι : Type*} [Fintype ι]
    [LinearOrder ι] (v : ι → Fin d → F) (Y : Finset ι) (k : ℕ) (μ : ι → Dist F d)
    (hμ : ∀ e ∈ Y, ∀ W, ∃ q : ℚ, μ e W = (q : ℝ))
    (h : ∃ p : ι → Submodule F (Fin d → F) → ℝ, LPFeasible v Y k μ p) :
    ∃ p : ι → Submodule F (Fin d → F) → ℝ, LPFeasible v Y k μ p ∧
      ∀ e W, ∃ q : ℚ, p e W = (q : ℝ) := by
  classical
  have : Finite (Submodule F (Fin d → F)) :=
    Finite.of_injective (fun S : Submodule F (Fin d → F) => (S : Set (Fin d → F)))
      SetLike.coe_injective
  let _ : Fintype (Submodule F (Fin d → F)) := Fintype.ofFinite _
  let μq : ι → Submodule F (Fin d → F) → ℚ := fun e W =>
    if h : e ∈ Y then Classical.choose (hμ e h W) else 0
  have hμq : ∀ e ∈ Y, ∀ W, (μq e W : ℝ) = μ e W := by
    intro e he W
    simp only [μq, dif_pos he]
    exact (Classical.choose_spec (hμ e he W)).symm
  have hOPT : ∀ e, e ∈ OPT F v Y → e ∈ Y := by
    intro e he
    unfold OPT OrdinalMSP.Forbidden.opt at he
    exact (Finset.mem_filter.1 he).1
  obtain ⟨p, ⟨hp1, hp2, hp3⟩, hpg⟩ := h
  let x : ι × Submodule F (Fin d → F) → ℝ := fun j =>
    if j.1 ∈ Y ∧ j.2 ∈ (μ j.1).support then p j.1 j.2 else 0
  have hxe : ∀ e ∈ Y, ∀ f : Submodule F (Fin d → F) → ℝ,
      expect (μ e) (fun W => x (e, W) * f W) = expect (μ e) (fun W => p e W * f W) := by
    intro e he f
    rw [expect_eq, expect_eq]
    refine Finset.sum_congr rfl fun W hW => ?_
    simp only [x, he, hW, and_self, if_true]
  have hgp : ∀ (y : ι × Submodule F (Fin d → F) → ℝ) (L : Submodule F (Fin d → F)),
      gp v Y k μ (fun e W => y (e, W)) L =
        (constL Y k μ μq L : ℝ) + ∑ j, (coefL v Y μq L j : ℝ) * y j := by
    intro y L
    rw [constL_cast Y k μ μq hμq, sumL v Y μ μq hμq]
    rfl
  have hxfeas : ∀ i, ∑ j, ((Amat v Y μq i j : ℚ) : ℝ) * x j ≤ ((bvec v Y k μ μq i : ℚ) : ℝ) := by
    rintro (⟨j, (_ | _)⟩ | (⟨e, (_ | _)⟩ | L))
    · simp only [Amat, bvec]
      rw [sum_single]
      simp only [x]
      split_ifs with hj
      · have := (hp1 j.1 hj.1 j.2 hj.2).1
        push_cast; linarith
      · simp
    · simp only [Amat, bvec]
      rw [sum_single]
      simp only [ub, x]
      by_cases hj : j.1 ∈ Y ∧ j.2 ∈ (μ j.1).support
      · rw [if_pos hj]
        by_cases hc : j.1 ∉ OPT F v Y ∨ v j.1 ∈ j.2
        · rw [hp2 j.1 hj.1 j.2 hj.2 hc, if_neg (by tauto)]
          simp
        · rw [if_pos ⟨hj.1, hj.2, hc⟩]
          have := (hp1 j.1 hj.1 j.2 hj.2).2
          push_cast; linarith
      · rw [if_neg hj, if_neg (by tauto)]
        simp
    · simp only [Amat, bvec]
      split_ifs with he
      · have hneg : ∑ j, (((-coefE μq e j : ℚ)) : ℝ) * x j = -∑ j, (coefE μq e j : ℝ) * x j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
        rw [hneg, sumE Y μ μq hμq e (hOPT e he) x]
        have := hxe e (hOPT e he) (fun _ => 1)
        simp only [mul_one] at this
        rw [this]
        have h3 := hp3 e he
        have : expect (μ e) (fun W => p e W) = expect (μ e) (p e) := rfl
        push_cast
        linarith
      · simp
    · simp only [Amat, bvec]
      split_ifs with he
      · rw [sumE Y μ μq hμq e (hOPT e he) x]
        have := hxe e (hOPT e he) (fun _ => 1)
        simp only [mul_one] at this
        rw [this]
        have h3 := hp3 e he
        have : expect (μ e) (fun W => p e W) = expect (μ e) (p e) := rfl
        push_cast
        linarith
      · simp
    · simp only [Amat, bvec]
      split_ifs with hL
      · have h := hpg L hL
        have h' := hgp x L
        have hcongr : gp v Y k μ (fun e W => x (e, W)) L = gp v Y k μ p L := by
          simp only [gp]
          congr 1
          exact Finset.sum_congr rfl fun e he => hxe e he _
        push_cast
        linarith
      · simp

  obtain ⟨q, hq⟩ := rat_feasible (Amat v Y μq) (bvec v Y k μ μq) ⟨x, hxfeas⟩
  · have hqr : ∀ i, ∑ j, ((Amat v Y μq i j : ℚ) : ℝ) * ((q j : ℚ) : ℝ) ≤
        ((bvec v Y k μ μq i : ℚ) : ℝ) := by
      intro i
      have := hq i
      exact_mod_cast this
    set y : ι × Submodule F (Fin d → F) → ℝ := fun j => (q j : ℝ) with hy
    refine ⟨fun e W => y (e, W), ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun e W => ⟨q (e, W), rfl⟩⟩
    · intro e he W hW
      have h1 := hqr (Sum.inl ((e, W), true))
      have h2 := hqr (Sum.inl ((e, W), false))
      simp only [Amat, bvec] at h1 h2
      rw [sum_single] at h1 h2
      simp only [ub] at h1
      constructor
      · push_cast at h2; linarith
      · split_ifs at h1 <;> push_cast at h1 <;> linarith
    · intro e he W hW hc
      have h1 := hqr (Sum.inl ((e, W), true))
      have h2 := hqr (Sum.inl ((e, W), false))
      simp only [Amat, bvec] at h1 h2
      rw [sum_single] at h1 h2
      simp only [ub] at h1
      rw [if_neg (by tauto)] at h1
      push_cast at h1 h2
      show y (e, W) = 0
      linarith
    · intro e he
      have h1 := hqr (Sum.inr (Sum.inl (e, true)))
      have h2 := hqr (Sum.inr (Sum.inl (e, false)))
      simp only [Amat, bvec, he, if_true] at h1 h2
      have hs := sumE Y μ μq hμq e (hOPT e he) y
      have hneg : ∑ j, (((-coefE μq e j : ℚ)) : ℝ) * y j = -∑ j, (coefE μq e j : ℝ) * y j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      rw [hneg, hs] at h2
      rw [hs] at h1
      push_cast at h1 h2
      show expect (μ e) (fun W => y (e, W)) = _
      linarith
    · intro L hL
      have h1 := hqr (Sum.inr (Sum.inr L))
      simp only [Amat, bvec, hL, if_true] at h1
      rw [hgp y L]
      push_cast at h1
      linarith
