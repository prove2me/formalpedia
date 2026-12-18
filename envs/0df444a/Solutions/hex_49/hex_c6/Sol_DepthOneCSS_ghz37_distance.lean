-- Prove2me | solution 1 for DepthOneCSS.ghz37_distance
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:51:36.309793+00:00
-- url     : https://prove2.me/submissions/041fdac4-049d-4ef4-9564-a1516f4c39d7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37
import Theorems.hex_40.hex_2e.Thm_DepthOneCSS_qrm15_props
import Theorems.hex_30.hex_e7.Thm_DepthOneCSS_seed_support

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Ghz37Aux

/-- The seed qubit whose set `F_i` contains kernel qubit `q` (index `q` is qubit `16 + q`). -/
def seedOf : Fin 22 → Fin 15 :=
  ![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9, 10, 11, 12, 13, 14]

lemma ghzM_eq : ∀ i q, ghzM i q = if i = seedOf q then 1 else 0 := by
  unfold ghzM seedOf
  simp only [Matrix.of_apply]
  decide

lemma disj : SetsDisjoint ghzM := by
  intro q i j hi hj
  rw [ghzM_eq] at hi hj
  split_ifs at hi hj with h1 h2
  · rw [h1, h2]
  all_goals exact absurd ‹(0 : ZMod 2) = 1› (by decide)

lemma ghzMT_mulVec (z : BVec (Fin 15)) : ghzMᵀ *ᵥ z = fun q => z (seedOf q) := by
  funext q
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ghzM_eq, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma val_le_one (a : ZMod 2) : a.val ≤ 1 := by
  revert a; decide

lemma tri_lower : ∀ a b c u v w : ZMod 2, u + v + w = 0 →
    (a.val + b.val + c.val) % 2 ≤ (u + a).val + (v + b).val + (w + c).val := by
  decide

lemma ne_zero_val (x : ZMod 2) : (if x ≠ 0 then 1 else 0) = x.val := by
  revert x; decide

lemma eq_one_val (x : ZMod 2) : (if x = 1 then 1 else 0) = x.val := by
  revert x; decide

lemma wt_eq_sum_val {ι : Type*} [Fintype ι] [DecidableEq ι] (v : BVec ι) :
    wt v = ∑ i, (v i).val := by
  unfold wt supp
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => ne_zero_val (v i)

lemma wt_split (y : BVec (Fin 22)) (z : BVec (Fin 15)) :
    wt (inrVec y + zImage ghzM z) = ∑ i, (z i).val + ∑ q, (y q + z (seedOf q)).val := by
  rw [wt_eq_sum_val, Fintype.sum_sum_type]
  have h1 : ∀ i, (inrVec y + zImage ghzM z : BVec (Fin 15 ⊕ Fin 22)) (Sum.inl i) = z i := by
    intro i
    show (0 : BVec (Fin 15)) i + z i = z i
    rw [Pi.zero_apply, zero_add]
  have h2 : ∀ q, (inrVec y + zImage ghzM z : BVec (Fin 15 ⊕ Fin 22)) (Sum.inr q) =
      y q + z (seedOf q) := by
    intro q
    show y q + (ghzMᵀ *ᵥ z) q = y q + z (seedOf q)
    rw [ghzMT_mulVec]
  simp only [h1, h2]

lemma gamma_eq (z : BVec (Fin 15)) : gammaCost z =
    ((z 0).val + (z 1).val + (z 2).val + (z 3).val + (z 4).val + (z 5).val + (z 6).val) +
      2 * (z 0).val +
      2 * ((z 7).val + (z 8).val + (z 9).val + (z 10).val + (z 11).val + (z 12).val +
        (z 13).val + (z 14).val) +
      (((z 1).val + (z 3).val + (z 5).val) % 2 + ((z 1).val + (z 4).val + (z 6).val) % 2 +
        ((z 2).val + (z 3).val + (z 6).val) % 2 + ((z 2).val + (z 4).val + (z 5).val) % 2) := by
  unfold gammaCost
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  unfold fanoPlane cubeO lineSeed labSet
  simp only [Matrix.cons_val, Finset.card_filter, Finset.sum_filter, eq_one_val]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.reduceSucc, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceLT,
    Nat.reduceLeDiff, if_true, if_false, Nat.reduceAdd, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, or_true, Nat.reduceEqDiff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  ring_nf

lemma mem_perp_span {ι : Type*} [Fintype ι] (S : Set (BVec ι)) (v : BVec ι) :
    v ∈ perp (Submodule.span (ZMod 2) S) ↔ ∀ y ∈ S, y ⬝ᵥ v = 0 := by
  constructor
  · intro h y hy
    exact h y (Submodule.subset_span hy)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy =>
      show (x + y) ⬝ᵥ v = 0
      rw [add_dotProduct]
      rw [show x ⬝ᵥ v = 0 from hx, show y ⬝ᵥ v = 0 from hy, add_zero]
    | smul a x _ hx =>
      show (a • x) ⬝ᵥ v = 0
      rw [smul_dotProduct, show x ⬝ᵥ v = 0 from hx, smul_zero]

/-- The generators of the kernel Z stabilizers. -/
def kzGens : List (BVec (Fin 22)) :=
  [klab [18, 22], klab [22, 26], klab [19, 24], klab [24, 28], klab [20, 23],
    klab [23, 29], klab [21, 25], klab [25, 27]]

lemma kz_eq : ghzKernel.SZ = Submodule.span (ZMod 2) {v | v ∈ kzGens} := rfl

lemma kz_orth (y : BVec (Fin 22)) (hy : y ∈ ghzKernel.SZ) (w : BVec (Fin 22))
    (hw : ∀ g ∈ kzGens, g ⬝ᵥ w = 0) : y ⬝ᵥ w = 0 := by
  have hw' : w ∈ perp ghzKernel.SZ := by
    rw [kz_eq, mem_perp_span]
    exact hw
  exact hw' y hy

lemma gens_check (w : BVec (Fin 22)) (h1 : klab [18, 22] ⬝ᵥ w = 0) (h2 : klab [22, 26] ⬝ᵥ w = 0)
    (h3 : klab [19, 24] ⬝ᵥ w = 0) (h4 : klab [24, 28] ⬝ᵥ w = 0) (h5 : klab [20, 23] ⬝ᵥ w = 0)
    (h6 : klab [23, 29] ⬝ᵥ w = 0) (h7 : klab [21, 25] ⬝ᵥ w = 0) (h8 : klab [25, 27] ⬝ᵥ w = 0) :
    ∀ g ∈ kzGens, g ⬝ᵥ w = 0 := by
  intro g hg
  simp only [kzGens, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h3, h4, h5, h6, h7, h8]

lemma kz_props (y : BVec (Fin 22)) (hy : y ∈ ghzKernel.SZ) :
    y 0 = 0 ∧ y 1 = 0 ∧ y 14 = 0 ∧ y 15 = 0 ∧ y 16 = 0 ∧ y 17 = 0 ∧ y 18 = 0 ∧ y 19 = 0 ∧
    y 20 = 0 ∧ y 21 = 0 ∧ y 2 + y 6 + y 10 = 0 ∧ y 3 + y 8 + y 12 = 0 ∧
    y 4 + y 7 + y 13 = 0 ∧ y 5 + y 9 + y 11 = 0 := by
  have key : ∀ l : List ℕ, (∀ g ∈ kzGens, g ⬝ᵥ klab l = 0) → y ⬝ᵥ klab l = 0 :=
    fun l h => kz_orth y hy (klab l) h
  have g8 : ∀ l : List ℕ, klab [18, 22] ⬝ᵥ klab l = 0 → klab [22, 26] ⬝ᵥ klab l = 0 →
      klab [19, 24] ⬝ᵥ klab l = 0 → klab [24, 28] ⬝ᵥ klab l = 0 → klab [20, 23] ⬝ᵥ klab l = 0 →
      klab [23, 29] ⬝ᵥ klab l = 0 → klab [21, 25] ⬝ᵥ klab l = 0 → klab [25, 27] ⬝ᵥ klab l = 0 →
      y ⬝ᵥ klab l = 0 :=
    fun l h1 h2 h3 h4 h5 h6 h7 h8 => key l (gens_check _ h1 h2 h3 h4 h5 h6 h7 h8)
  have e0 := g8 [16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e1 := g8 [17] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e14 := g8 [30] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e15 := g8 [31] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e16 := g8 [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e17 := g8 [33] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e18 := g8 [34] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e19 := g8 [35] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e20 := g8 [36] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e21 := g8 [37] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have t1 := g8 [18, 22, 26] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have t2 := g8 [19, 24, 28] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have t3 := g8 [20, 23, 29] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have t4 := g8 [21, 25, 27] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  simp only [dotProduct, klab, mul_ite, mul_one, mul_zero] at e0 e1 e14 e15 e16 e17 e18 e19 e20 e21 t1 t2 t3 t4
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.reduceSucc, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, or_true, Nat.reduceEqDiff,
    if_true, if_false, zero_add, add_zero] at e0 e1 e14 e15 e16 e17 e18 e19 e20 e21 t1 t2 t3 t4
  exact ⟨e0, e1, e14, e15, e16, e17, e18, e19, e20, e21, by rw [add_assoc]; exact t1,
    by rw [add_assoc]; exact t2, by rw [add_assoc]; exact t3, by rw [add_assoc]; exact t4⟩

lemma wt_lower (z : BVec (Fin 15)) (y : BVec (Fin 22)) (hy : y ∈ ghzKernel.SZ) :
    gammaCost z ≤ wt (inrVec y + zImage ghzM z) := by
  obtain ⟨h0, h1, h14, h15, h16, h17, h18, h19, h20, h21, t1, t2, t3, t4⟩ := kz_props y hy
  have l1 := tri_lower (z 1) (z 3) (z 5) (y 2) (y 6) (y 10) t1
  have l2 := tri_lower (z 1) (z 4) (z 6) (y 3) (y 8) (y 12) t2
  have l3 := tri_lower (z 2) (z 3) (z 6) (y 4) (y 7) (y 13) t3
  have l4 := tri_lower (z 2) (z 4) (z 5) (y 5) (y 9) (y 11) t4
  rw [wt_split, gamma_eq]
  simp only [seedOf, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, Fin.isValue, Matrix.cons_val, h0, h1, h14, h15, h16, h17,
    h18, h19, h20, h21, zero_add, add_zero]
  omega

/-- The optimal kernel Z stabilizer for the seed vector `z`. -/
def ystar (z : BVec (Fin 15)) : BVec (Fin 22) :=
  (z 3 + z 5) • klab [18, 22] + z 5 • klab [22, 26] + (z 4 + z 6) • klab [19, 24] +
    z 6 • klab [24, 28] + (z 3 + z 6) • klab [20, 23] + z 6 • klab [23, 29] +
    (z 4 + z 5) • klab [21, 25] + z 5 • klab [25, 27]

lemma ystar_mem (z : BVec (Fin 15)) : ystar z ∈ ghzKernel.SZ := by
  rw [kz_eq]
  have g : ∀ l : List ℕ, klab l ∈ kzGens → klab l ∈ Submodule.span (ZMod 2) {v | v ∈ kzGens} :=
    fun l hl => Submodule.subset_span hl
  unfold ystar
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals refine Submodule.smul_mem _ _ (g _ ?_)
  all_goals simp [kzGens]

lemma add_self_val (a : ZMod 2) : (a + a).val = 0 := by
  revert a; decide

lemma tri_val (a b c : ZMod 2) : (b + c + a).val = (a.val + b.val + c.val) % 2 := by
  revert a b c; decide

lemma abb (a b : ZMod 2) : a + b + b = a := by
  revert a b; decide

/-- Coordinates of `ystar`. -/
def ystar' (z : BVec (Fin 15)) : BVec (Fin 22) :=
  ![0, 0, z 3 + z 5, z 4 + z 6, z 3 + z 6, z 4 + z 5, z 3, z 3, z 4, z 4, z 5, z 5, z 6, z 6,
    0, 0, 0, 0, 0, 0, 0, 0]

lemma ystar_eq (z : BVec (Fin 15)) : ystar z = ystar' z := by
  funext q
  unfold ystar ystar'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, klab, mul_ite, mul_one, mul_zero]
  fin_cases q <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      Nat.reduceAdd, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, or_true,
      Nat.reduceEqDiff, if_true, if_false, zero_add, add_zero, Fin.val_mk, abb]

lemma wt_ystar (z : BVec (Fin 15)) : wt (inrVec (ystar z) + zImage ghzM z) ≤ gammaCost z := by
  rw [wt_split, gamma_eq, ystar_eq]
  unfold ystar'
  simp only [seedOf, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, Fin.isValue, Matrix.cons_val, zero_add, add_zero,
    add_self_val, tri_val]
  omega

lemma part1 (z : BVec (Fin 15)) :
    (⨅ y ∈ ghzKernel.SZ, (wt (inrVec y + zImage ghzM z) : ℕ∞)) = gammaCost z := by
  apply le_antisymm
  · calc (⨅ y ∈ ghzKernel.SZ, (wt (inrVec y + zImage ghzM z) : ℕ∞))
        ≤ (wt (inrVec (ystar z) + zImage ghzM z) : ℕ∞) := iInf₂_le _ (ystar_mem z)
      _ ≤ gammaCost z := by exact_mod_cast wt_ystar z
  · apply le_iInf₂
    intro y hy
    exact_mod_cast wt_lower z y hy

lemma fano_case : ∀ a0 a1 a2 a3 a4 a5 a6 : ZMod 2, a0 + a2 + a4 + a6 = 0 →
    a1 + a2 + a5 + a6 = 0 → a3 + a4 + a5 + a6 = 0 →
    (a0.val + a1.val + a2.val + a3.val + a4.val + a5.val + a6.val) % 2 = 1 →
    7 ≤ (a0.val + a1.val + a2.val + a3.val + a4.val + a5.val + a6.val) + 2 * a0.val +
      ((a1.val + a3.val + a5.val) % 2 + (a1.val + a4.val + a6.val) % 2 +
        (a2.val + a3.val + a6.val) % 2 + (a2.val + a4.val + a5.val) % 2) := by
  decide

lemma fano_odd : ∀ a0 a1 a2 a3 a4 a5 a6 : ZMod 2,
    (a0.val + a1.val + a2.val + a3.val + a4.val + a5.val + a6.val) % 2 = 1 →
    3 ≤ (a0.val + a1.val + a2.val + a3.val + a4.val + a5.val + a6.val) + 2 * a0.val +
      ((a1.val + a3.val + a5.val) % 2 + (a1.val + a4.val + a6.val) % 2 +
        (a2.val + a3.val + a6.val) % 2 + (a2.val + a4.val + a5.val) % 2) := by
  decide

lemma sum8_even : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : ZMod 2,
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = 0 →
    (x0.val + x1.val + x2.val + x3.val + x4.val + x5.val + x6.val + x7.val) % 2 = 0 := by
  decide

lemma gamma_lower (z : BVec (Fin 15)) (hz : ∑ i, z i • rmLabel i = 0) (hodd : ¬ Even (wt z)) :
    7 ≤ gammaCost z := by
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  have h2 := congrFun hz 2
  have h3 := congrFun hz 3
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rmLabel, Pi.zero_apply] at h0 h1 h2 h3
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.reduceSucc, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd,
    Nat.reducePow, Nat.reduceDiv, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, mul_zero, mul_one, zero_add, add_zero] at h0 h1 h2 h3
  have F0 : z 0 + z 2 + z 4 + z 6 + (z 8 + z 10 + z 12 + z 14) = 0 := by linear_combination h0
  have F1 : z 1 + z 2 + z 5 + z 6 + (z 9 + z 10 + z 13 + z 14) = 0 := by linear_combination h1
  have F2 : z 3 + z 4 + z 5 + z 6 + (z 11 + z 12 + z 13 + z 14) = 0 := by linear_combination h2
  have F3 : z 7 + z 8 + z 9 + z 10 + z 11 + z 12 + z 13 + z 14 = 0 := by linear_combination h3
  have hB := sum8_even _ _ _ _ _ _ _ _ F3
  rw [wt_eq_sum_val, Nat.even_iff] at hodd
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.reduceSucc, Fin.isValue, add_zero] at hodd
  rw [gamma_eq]
  by_cases hc : z 7 = 0 ∧ z 8 = 0 ∧ z 9 = 0 ∧ z 10 = 0 ∧ z 11 = 0 ∧ z 12 = 0 ∧ z 13 = 0 ∧
      z 14 = 0
  · obtain ⟨c7, c8, c9, c10, c11, c12, c13, c14⟩ := hc
    rw [c8, c10, c12, c14] at F0
    rw [c9, c10, c13, c14] at F1
    rw [c11, c12, c13, c14] at F2
    simp only [add_zero] at F0 F1 F2
    simp only [c7, c8, c9, c10, c11, c12, c13, c14, ZMod.val_zero, add_zero] at hodd ⊢
    have := fano_case (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) F0 F1 F2 (by omega)
    omega
  · have hBpos : 1 ≤ (z 7).val + (z 8).val + (z 9).val + (z 10).val + (z 11).val + (z 12).val +
        (z 13).val + (z 14).val := by
      by_contra hcon
      apply hc
      have hz0 : ∀ x : ZMod 2, x.val = 0 → x = 0 := fun x hx => (ZMod.val_eq_zero x).mp hx
      refine ⟨hz0 _ (by omega), hz0 _ (by omega), hz0 _ (by omega), hz0 _ (by omega),
        hz0 _ (by omega), hz0 _ (by omega), hz0 _ (by omega), hz0 _ (by omega)⟩
    have hfo := fano_odd (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (by omega)
    omega

section Coupled

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma perp_perp (Y : Submodule (ZMod 2) (BVec ι)) : perp (perp Y) = Y := by
  unfold perp
  apply LinearMap.BilinForm.orthogonal_orthogonal
  · constructor
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [dotProduct, Pi.single_apply] using this
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [dotProduct, Pi.single_apply] using this
  · intro m n h
    simp only [dotProductBilin_apply_apply] at h ⊢
    rw [dotProduct_comm]; exact h

lemma dot_mulVec_left (C : Matrix ι ι (ZMod 2)) (x v : BVec ι) :
    (C *ᵥ x) ⬝ᵥ v = x ⬝ᵥ (Cᵀ *ᵥ v) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

lemma mem_perp_map (C : Matrix ι ι (ZMod 2)) (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp (Y.map C.mulVecLin) ↔ Cᵀ *ᵥ v ∈ perp Y := by
  rw [mem_perp, mem_perp]
  constructor
  · intro h x hx
    have := h (C *ᵥ x) ⟨x, hx, rfl⟩
    rwa [dot_mulVec_left] at this
  · rintro h y ⟨x, hx, rfl⟩
    rw [Matrix.mulVecLin_apply, dot_mulVec_left]
    exact h x hx

lemma mem_map_iff (C D : Matrix ι ι (ZMod 2)) (hDC : D * C = 1) (hCD : C * D = 1)
    (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ Y.map C.mulVecLin ↔ D *ᵥ v ∈ Y := by
  simp only [Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Matrix.mulVec_mulVec, hDC, Matrix.one_mulVec]
  · intro h
    exact ⟨D *ᵥ v, h, by rw [Matrix.mulVec_mulVec, hCD, Matrix.one_mulVec]⟩

lemma add_self_mat {m n : Type*} (X : Matrix m n (ZMod 2)) : X + X = 0 := by
  ext i j
  simp [CharTwo.add_self_eq_zero]

/-- Relabelling preserves `L_X`, `L_Z` and weights. -/
lemma mem_reindex_map {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') (Y : Submodule (ZMod 2) (BVec ι))
    (v : BVec ι') : v ∈ Y.map (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm) ↔ (fun j => v (e j)) ∈ Y := by
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    convert hu using 1
    funext j
    simp [LinearMap.funLeft_apply]
  · intro h
    refine ⟨_, h, ?_⟩
    funext k
    simp [LinearMap.funLeft_apply]

lemma mem_perp_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (Y : Submodule (ZMod 2) (BVec ι))
    (v : BVec ι') :
    v ∈ perp (Y.map (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm)) ↔ (fun j => v (e j)) ∈ perp Y := by
  rw [mem_perp, mem_perp]
  have key : ∀ u : BVec ι, (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm u) ⬝ᵥ v =
      u ⬝ᵥ (fun j => v (e j)) := by
    intro u
    simp only [dotProduct, LinearMap.funLeft_apply]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
  constructor
  · intro h u hu
    rw [← key]
    exact h _ ⟨u, hu, rfl⟩
  · rintro h y ⟨u, hu, rfl⟩
    rw [key]
    exact h u hu

lemma wt_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (v : BVec ι') :
    wt (fun j => v (e j)) = wt v := by
  rw [wt_eq_sum_val, wt_eq_sum_val]
  exact e.sum_comp (fun k => (v k).val)

lemma LX_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (C : CSSCode ι)
    (v : BVec ι') : v ∈ (C.reindex e).LX ↔ (fun j => v (e j)) ∈ C.LX := by
  show v ∈ perp (C.SZ.map _) ∧ v ∉ C.SX.map _ ↔ _
  rw [mem_perp_reindex, mem_reindex_map]
  rfl

lemma LZ_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (C : CSSCode ι)
    (v : BVec ι') : v ∈ (C.reindex e).LZ ↔ (fun j => v (e j)) ∈ C.LZ := by
  show v ∈ perp (C.SX.map _) ∧ v ∉ C.SZ.map _ ↔ _
  rw [mem_perp_reindex, mem_reindex_map]
  rfl

lemma dX_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (C : CSSCode ι) :
    (C.reindex e).dX = C.dX := by
  unfold CSSCode.dX
  apply le_antisymm
  · apply le_iInf₂
    intro u hu
    have hv : (fun k => u (e.symm k)) ∈ (C.reindex e).LX := by
      rw [LX_reindex]; simpa using hu
    calc _ ≤ (wt (fun k => u (e.symm k)) : ℕ∞) := iInf₂_le _ hv
      _ = wt u := by rw [← wt_comp_equiv e]; simp
  · apply le_iInf₂
    intro v hv
    calc _ ≤ (wt (fun j => v (e j)) : ℕ∞) := iInf₂_le _ ((LX_reindex e C v).mp hv)
      _ = wt v := by rw [wt_comp_equiv]

lemma dZ_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (C : CSSCode ι) :
    (C.reindex e).dZ = C.dZ := by
  unfold CSSCode.dZ
  apply le_antisymm
  · apply le_iInf₂
    intro u hu
    have hv : (fun k => u (e.symm k)) ∈ (C.reindex e).LZ := by
      rw [LZ_reindex]; simpa using hu
    calc _ ≤ (wt (fun k => u (e.symm k)) : ℕ∞) := iInf₂_le _ hv
      _ = wt u := by rw [← wt_comp_equiv e]; simp
  · apply le_iInf₂
    intro v hv
    calc _ ≤ (wt (fun j => v (e j)) : ℕ∞) := iInf₂_le _ ((LZ_reindex e C v).mp hv)
      _ = wt v := by rw [wt_comp_equiv]

end Coupled

section Untwisted

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma joinVec_parts (x : BVec (σ ⊕ κ)) :
    joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = x := by
  funext j; cases j <;> rfl

lemma joinVec_dot (a a' : BVec σ) (u u' : BVec κ) :
    joinVec a u ⬝ᵥ joinVec a' u' = a ⬝ᵥ a' + u ⬝ᵥ u' := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma mem_prodSub_join (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (a : BVec σ) (u : BVec κ) : joinVec a u ∈ prodSub A B ↔ a ∈ A ∧ u ∈ B := by
  rw [mem_prodSub]; rfl

lemma perp_prodSub_join (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (a : BVec σ) (u : BVec κ) : joinVec a u ∈ perp (prodSub A B) ↔ a ∈ perp A ∧ u ∈ perp B := by
  constructor
  · intro h
    rw [mem_perp] at h
    constructor
    · rw [mem_perp]
      intro y hy
      have := h (joinVec y 0) ((mem_prodSub_join _ _ _ _).mpr ⟨hy, Submodule.zero_mem _⟩)
      rw [joinVec_dot] at this
      simpa using this
    · rw [mem_perp]
      intro y hy
      have := h (joinVec 0 y) ((mem_prodSub_join _ _ _ _).mpr ⟨Submodule.zero_mem _, hy⟩)
      rw [joinVec_dot] at this
      simpa using this
  · rintro ⟨ha, hu⟩
    rw [mem_perp]
    intro y hy
    rw [mem_prodSub] at hy
    rw [← joinVec_parts y, joinVec_dot, (mem_perp _ _).mp ha _ hy.1, (mem_perp _ _).mp hu _ hy.2,
      add_zero]

lemma matE0 (M : Matrix σ κ (ZMod 2)) : matE M 0 = Matrix.fromBlocks 1 M 0 1 := by
  unfold matE; simp

lemma matEinvT0 (M : Matrix σ κ (ZMod 2)) : matEinvT M 0 = Matrix.fromBlocks 1 0 Mᵀ 1 := by
  unfold matEinvT; simp

lemma matE0_T (M : Matrix σ κ (ZMod 2)) : (matE M 0)ᵀ = matEinvT M 0 := by
  rw [matE0, matEinvT0, Matrix.fromBlocks_transpose]; simp

lemma matEinvT0_T (M : Matrix σ κ (ZMod 2)) : (matEinvT M 0)ᵀ = matE M 0 := by
  rw [← matE0_T, Matrix.transpose_transpose]

lemma matE0_sq (M : Matrix σ κ (ZMod 2)) : matE M 0 * matE M 0 = 1 := by
  rw [matE0, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp [add_self_mat]

lemma matEinvT0_sq (M : Matrix σ κ (ZMod 2)) : matEinvT M 0 * matEinvT M 0 = 1 := by
  rw [matEinvT0, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp [add_self_mat]

lemma matE0_mulVec (M : Matrix σ κ (ZMod 2)) (a : BVec σ) (u : BVec κ) :
    matE M 0 *ᵥ joinVec a u = joinVec (a + M *ᵥ u) u := by
  rw [matE0]; unfold joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp

lemma matEinvT0_mulVec (M : Matrix σ κ (ZMod 2)) (z : BVec σ) (y : BVec κ) :
    matEinvT M 0 *ᵥ joinVec z y = joinVec z (Mᵀ *ᵥ z + y) := by
  rw [matEinvT0]; unfold joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp

lemma LX_seed (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) (a : BVec σ) :
    joinVec a (0 : BVec κ) ∈ (coupledCode S K M 0).LX ↔ a ∈ S.LX := by
  show joinVec a 0 ∈ perp ((prodSub S.SZ K.SZ).map (matEinvT M 0).mulVecLin) ∧
    joinVec a 0 ∉ (prodSub S.SX K.SX).map (matE M 0).mulVecLin ↔ _
  rw [mem_perp_map, matEinvT0_T, mem_map_iff (matE M 0) (matE M 0) (matE0_sq M) (matE0_sq M),
    matE0_mulVec, Matrix.mulVec_zero, add_zero, perp_prodSub_join, mem_prodSub_join]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, fun h => h2 ⟨h, Submodule.zero_mem _⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, Submodule.zero_mem _⟩, fun h => h2 h.1⟩

lemma LZ_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) (w : BVec (σ ⊕ κ)) :
    w ∈ (coupledCode S K M 0).LZ ↔ matEinvT M 0 *ᵥ w ∈ perp (prodSub S.SX K.SX) ∧
      matEinvT M 0 *ᵥ w ∉ prodSub S.SZ K.SZ := by
  show w ∈ perp ((prodSub S.SX K.SX).map (matE M 0).mulVecLin) ∧
    w ∉ (prodSub S.SZ K.SZ).map (matEinvT M 0).mulVecLin ↔ _
  rw [mem_perp_map, matE0_T,
    mem_map_iff (matEinvT M 0) (matEinvT M 0) (matEinvT0_sq M) (matEinvT0_sq M)]

lemma inr_add_zImage (M : Matrix σ κ (ZMod 2)) (z : BVec σ) (y : BVec κ) :
    (inrVec y + zImage M z : BVec (σ ⊕ κ)) = matEinvT M 0 *ᵥ joinVec z y := by
  rw [matEinvT0_mulVec]
  funext j
  cases j with
  | inl i => simp [inrVec, zImage, joinVec]
  | inr q => simp [inrVec, zImage, joinVec, add_comm]

lemma mem_LZ_of (S : CSSCode σ) (K : CSSCode κ) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (z : BVec σ) (hz : z ∈ S.LZ) (y : BVec κ) (hy : y ∈ K.SZ) :
    (inrVec y + zImage M z : BVec (σ ⊕ κ)) ∈ (coupledCode S K M 0).LZ := by
  have hperpK : perp K.SX = K.SZ := by
    have h : K.SX = perp K.SZ := hK0
    rw [h, perp_perp]
  rw [LZ_iff, inr_add_zImage, Matrix.mulVec_mulVec, matEinvT0_sq, Matrix.one_mulVec,
    perp_prodSub_join, mem_prodSub_join, hperpK]
  exact ⟨⟨hz.1, hy⟩, fun h => hz.2 h.1⟩

lemma dZ_coupled (S : CSSCode σ) (K : CSSCode κ) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) :
    (coupledCode S K M 0).dZ = ⨅ z ∈ S.LZ, ⨅ y ∈ K.SZ, (wt (inrVec y + zImage M z) : ℕ∞) := by
  have hperpK : perp K.SX = K.SZ := by
    have h : K.SX = perp K.SZ := hK0
    rw [h, perp_perp]
  unfold CSSCode.dZ
  apply le_antisymm
  · apply le_iInf₂
    intro z hz
    apply le_iInf₂
    intro y hy
    have hw : (inrVec y + zImage M z : BVec (σ ⊕ κ)) ∈ (coupledCode S K M 0).LZ := by
      rw [LZ_iff, inr_add_zImage, Matrix.mulVec_mulVec, matEinvT0_sq, Matrix.one_mulVec,
        perp_prodSub_join, mem_prodSub_join, hperpK]
      exact ⟨⟨hz.1, hy⟩, fun h => hz.2 h.1⟩
    exact iInf₂_le _ hw
  · apply le_iInf₂
    intro w hw
    rw [LZ_iff] at hw
    set x := matEinvT M 0 *ᵥ w with hx
    have hw' : w = matEinvT M 0 *ᵥ joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) := by
      rw [joinVec_parts, hx, Matrix.mulVec_mulVec, matEinvT0_sq, Matrix.one_mulVec]
    rw [← joinVec_parts x, perp_prodSub_join, mem_prodSub_join, hperpK] at hw
    obtain ⟨⟨hz, hy⟩, hn⟩ := hw
    have hzL : (fun i => x (Sum.inl i)) ∈ S.LZ := ⟨hz, fun h => hn ⟨h, hy⟩⟩
    calc (⨅ z ∈ S.LZ, ⨅ y ∈ K.SZ, (wt (inrVec y + zImage M z) : ℕ∞))
        ≤ ⨅ y ∈ K.SZ, (wt (inrVec y + zImage M (fun i => x (Sum.inl i))) : ℕ∞) :=
          iInf₂_le _ hzL
      _ ≤ (wt (inrVec (fun q => x (Sum.inr q)) + zImage M (fun i => x (Sum.inl i))) : ℕ∞) :=
          iInf₂_le _ hy
      _ = wt w := by rw [inr_add_zImage, ← hw']

end Untwisted

end Ghz37Aux

open Ghz37Aux in
/-- Distance of lift:ghz37 (Appendix B 2, pp. 19-20). For every seed Z logical `z`, the minimum
over kernel Z stabilizers `y` in Eq. (A4) is the cost `γ(z)` of Eq. (B4), and
`d_Z = min_z γ(z) = 7`; `Z̄ = Z_{1,8,9,16,17,30,31}` of Eq. (B3), the image of the seed logical
`Z_{1,8,9}`, is a weight-seven representative. `d_X = 7` by Eq. (14), with witness `X_{1…7}`. -/
theorem solution :
    (∀ z ∈ qrm15.LZ,
      (⨅ y ∈ ghzKernel.SZ, (wt (inrVec y + zImage ghzM z) : ℕ∞)) = gammaCost z) ∧
    (⨅ z ∈ qrm15.LZ, (gammaCost z : ℕ∞)) = 7 ∧ ghz37.dZ = 7 ∧
    (fun k => zImage ghzM (lab [1, 8, 9]) (finSumFinEquiv.symm k)) = q37Zbar ∧
    q37Zbar ∈ ghz37.LZ ∧ wt q37Zbar = 7 ∧
    ghz37.dX = 7 ∧ lab [1, 2, 3, 4, 5, 6, 7] ∈ ghz37.LX ∧
    wt (lab [1, 2, 3, 4, 5, 6, 7] : BVec (Fin 37)) = 7 ∧
    ghzKernel.IsStabilizerState ∧ SetsDisjoint ghzM := by
  obtain ⟨hValid, -, hperp, hSZ, -, -, hLX, -, -, hdX, -, -, -⟩ := qrm15_props
  have hK0 : ghzKernel.IsStabilizerState := rfl
  have hKv : ghzKernel.IsValid := le_refl _
  -- the seed Z logical `{1, 8, 9}`
  have hz0 : (lab [1, 8, 9] : BVec (Fin 15)) ∈ qrm15.LZ := by
    refine ⟨(hperp _).mpr (by decide), fun h => ?_⟩
    have := ((hSZ _).mp h).2
    revert this
    decide
  have hg0 : gammaCost (lab [1, 8, 9]) = 7 := by decide
  have p2 : (⨅ z ∈ qrm15.LZ, (gammaCost z : ℕ∞)) = 7 := by
    apply le_antisymm
    · calc (⨅ z ∈ qrm15.LZ, (gammaCost z : ℕ∞)) ≤ (gammaCost (lab [1, 8, 9]) : ℕ∞) :=
            iInf₂_le _ hz0
        _ = 7 := by rw [hg0]; rfl
    · apply le_iInf₂
      intro z hz
      have h1 := (hperp z).mp hz.1
      have h2 : ¬ Even (wt z) := fun he => hz.2 ((hSZ z).mpr ⟨h1, he⟩)
      exact_mod_cast gamma_lower z h1 h2
  have hzim : (fun k => zImage ghzM (lab [1, 8, 9]) (finSumFinEquiv.symm k)) = q37Zbar := by
    funext k
    unfold zImage
    rw [ghzMT_mulVec]
    revert k
    decide
  have hdZ : ghz37.dZ = 7 := by
    unfold ghz37
    rw [dZ_reindex, dZ_coupled _ _ hK0]
    simp only [part1]
    exact p2
  have hZbar : q37Zbar ∈ ghz37.LZ := by
    unfold ghz37
    rw [LZ_reindex, ← hzim]
    have h := mem_LZ_of qrm15 ghzKernel hK0 ghzM _ hz0 0 (Submodule.zero_mem _)
    convert h using 1
    funext j
    simp [inrVec, joinVec]
  have hdXQ : (coupledCode qrm15 ghzKernel ghzM 0).dX = 7 := by
    obtain ⟨-, hlow, -, hup⟩ := seed_support qrm15 ghzKernel hValid hK0 ghzM 0
    apply le_antisymm
    · rw [← hdX]; exact hup ghzKernel hKv
    · rw [← hdX]; exact hlow disj
  have hPi : (lab [1, 2, 3, 4, 5, 6, 7] : BVec (Fin 15)) ∈ qrm15.LX := by
    rw [hLX]
    refine ⟨cMu ![0, 0, 0, 1], Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    decide
  have hXbar : lab [1, 2, 3, 4, 5, 6, 7] ∈ ghz37.LX := by
    unfold ghz37
    rw [LX_reindex]
    have h := (LX_seed qrm15 ghzKernel ghzM _).mpr hPi
    convert h using 1
    funext j
    revert j
    decide
  refine ⟨fun z _ => part1 z, p2, hdZ, hzim, hZbar, by decide, ?_, hXbar, by decide, hK0, disj⟩
  unfold ghz37
  rw [dX_reindex, hdXQ]
