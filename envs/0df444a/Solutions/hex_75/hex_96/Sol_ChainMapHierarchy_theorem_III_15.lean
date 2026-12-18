-- Prove2me | solution 1 for ChainMapHierarchy.theorem_III_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:38:10.231573+00:00
-- url     : https://prove2.me/submissions/7891d6d6-3796-41d5-839f-0e68129de7e2

import Mathlib
import Definitions.hex_cf.hex_a7.Def_ChainMapHierarchy_Surgery
import Theorems.hex_6b.hex_3b.Thm_ChainMapHierarchy_theorem_III_5
import Theorems.hex_1a.hex_9c.Thm_ChainMapHierarchy_theorem_III_8

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open BasedComplex

namespace CM15

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma cfg_add_self {Q : Type} (a : Q → ZMod 2) : a + a = 0 := by
  funext q
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  simp [this]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

lemma mem_codeSpaceOf {Q : Type} [Fintype Q] (Zc Xc : Set (Q → ZMod 2)) (ψ : State Q) :
    ψ ∈ codeSpaceOf Zc Xc ↔ (∀ z ∈ Zc, zOp z *ᵥ ψ = ψ) ∧ (∀ x ∈ Xc, xOp x *ᵥ ψ = ψ) := by
  simp [codeSpaceOf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma sgn2_eq_one {t : ZMod 2} (h : sgn2 t = 1) : t = 0 := by
  by_contra ht
  simp only [sgn2, if_neg ht] at h
  norm_num at h

lemma zOp_mulVec' {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (b : Q → ZMod 2)
    (ψ : State Q) (y : Cfg Q) :
    @Matrix.mulVec (Cfg Q) (Cfg Q) ℂ _ inst (zOp b) ψ y = sgn2 (dot b y) * ψ y := by
  simp only [Matrix.mulVec, dotProduct, zOp, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single y]
  · rw [if_pos rfl]
  · intro t _ ht
    rw [if_neg (Ne.symm ht), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma xOp_mulVec' {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (a : Q → ZMod 2)
    (ψ : State Q) (y : Cfg Q) :
    @Matrix.mulVec (Cfg Q) (Cfg Q) ℂ _ inst (xOp a) ψ y = ψ (y + a) := by
  simp only [Matrix.mulVec, dotProduct, xOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + a)]
  · have : y = y + a + a := by rw [add_assoc, cfg_add_self, add_zero]
    rw [if_pos this, one_mul]
  · intro t _ ht
    have : ¬ y = t + a := by
      intro h
      apply ht
      rw [h, add_assoc, cfg_add_self, add_zero]
    rw [if_neg this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma ihom_bd_apply' (X Y : F2Complex) (x : X.ι) (y : Y.ι) (p : X.ι × Y.ι) :
    (ihom X Y).bd ((x, y) : X.ι × Y.ι) p =
      (if x = p.1 then Y.bd y p.2 else 0) + (if y = p.2 then X.bd p.1 x else 0) := by
  obtain ⟨p1, p2⟩ := p
  simp only [ihom, homBd, elemMap, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  · by_cases hx : x = p1
    · rw [if_pos hx, Finset.sum_eq_single p2]
      · simp [hx]
      · intro m _ hm
        simp [hm]
      · simp
    · rw [if_neg hx]
      exact Finset.sum_eq_zero (fun m _ => by simp [hx])
  · by_cases hy : y = p2
    · rw [if_pos hy, Finset.sum_eq_single p1]
      · simp [hy]
      · intro m _ hm
        simp [hm]
      · simp
    · rw [if_neg hy]
      exact Finset.sum_eq_zero (fun m _ => by simp [hy])


section Single
variable {X : F2Complex}

lemma sum_deg0 (f : X.ι → ZMod 2) (hf : ∀ x, X.deg x ≠ 0 → f x = 0) :
    ∑ x, f x = ∑ q : X.Qubit, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => X.deg x = 0))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => X.deg x = 0) (Finset.univ.filter fun x => X.deg x = 0)
    (by simp) f]

lemma ofQ_apply_q (u : X.Qubit → ZMod 2) (q : X.Qubit) : X.ofQ u q.1 = u q := by
  simp [ofQ, q.2]

lemma ofQ_ne (u : X.Qubit → ZMod 2) (x : X.ι) (hx : X.deg x ≠ 0) : X.ofQ u x = 0 := by
  simp [ofQ, hx]

lemma ofQ_add (u v : X.Qubit → ZMod 2) : X.ofQ (u + v) = X.ofQ u + X.ofQ v := by
  funext x
  by_cases hx : X.deg x = 0 <;> simp [ofQ, hx]

lemma ofQ_toQ (a : X.ι → ZMod 2) (ha : a ∈ X.degSubmodule 0) : X.ofQ (X.toQ a) = a := by
  funext x
  by_cases hx : X.deg x = 0
  · simp [ofQ, toQ, hx]
  · simp only [ofQ, dif_neg hx]
    exact (ha x hx).symm

lemma ofQ_mem_deg (u : X.Qubit → ZMod 2) : X.ofQ u ∈ X.degSubmodule 0 := by
  intro x hx
  exact ofQ_ne u x hx

lemma cobd_basisVec (x p : X.ι) : X.cobdMap (X.basisVec x) p = X.bd x p := by
  simp [cobdMap, basisVec, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]

lemma dot_zcheck (p : X.ι) (y : X.Qubit → ZMod 2) :
    dot (X.toQ (X.bdMap (X.basisVec p))) y = X.cobdMap (X.ofQ y) p := by
  have h1 : X.cobdMap (X.ofQ y) p = ∑ x, X.ofQ y x * X.bd x p := by
    simp [cobdMap, Matrix.vecMul, dotProduct]
  rw [h1, sum_deg0 _ (fun x hx => by rw [ofQ_ne y x hx, zero_mul])]
  simp only [dot, toQ, bdMap, basisVec, Matrix.mulVecLin_apply, ofQ_apply_q]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Matrix.mulVec_single_one, Matrix.col_apply, mul_comm]

lemma cobd_deg0_off (hX : X.IsChainComplex) (a : X.ι → ZMod 2) (ha : a ∈ X.degSubmodule 0)
    (p : X.ι) (hp : X.deg p ≠ 1) : X.cobdMap a p = 0 := by
  simp only [cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases hx : X.deg x = 0
  · have : X.bd x p = 0 := by
      by_contra h
      have := hX.1 x p h
      omega
    rw [this, zero_mul]
  · rw [ha x hx, mul_zero]

lemma mem_cocycles_iff (hX : X.IsChainComplex) (y : X.Qubit → ZMod 2) :
    X.ofQ y ∈ X.cocycles 0 ↔ ∀ p, X.deg p = 1 → X.cobdMap (X.ofQ y) p = 0 := by
  constructor
  · intro h p _
    have := (Submodule.mem_inf.mp h).2
    rw [LinearMap.mem_ker] at this
    rw [this]
    rfl
  · intro h
    refine Submodule.mem_inf.mpr ⟨ofQ_mem_deg y, ?_⟩
    rw [LinearMap.mem_ker]
    funext p
    by_cases hp : X.deg p = 1
    · exact h p hp
    · exact cobd_deg0_off hX _ (ofQ_mem_deg y) p hp

lemma cobd_basis_deg (hX : X.IsChainComplex) (v : X.ι) (hv : X.deg v = -1) :
    X.cobdMap (X.basisVec v) ∈ X.degSubmodule 0 := by
  intro x hx
  rw [cobd_basisVec]
  by_contra h
  have := hX.1 v x h
  omega

lemma pair_bd (b u : X.ι → ZMod 2) : X.pair b (X.bd *ᵥ u) = X.pair (X.cobdMap b) u := by
  simp only [pair, cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
  ring


end Single

/-- The boundary of a chain of `[X, Y]`, evaluated. -/
lemma bdMap_ihom (X Y : F2Complex) (Q : (ihom X Y).ι → ZMod 2) (x : X.ι) (y : Y.ι) :
    (ihom X Y).bdMap Q ((x, y) : X.ι × Y.ι) =
      ∑ m, Y.bd y m * Q (x, m) + ∑ m, X.bd m x * Q (m, y) := by
  change ∑ p : X.ι × Y.ι, (ihom X Y).bd ((x, y) : X.ι × Y.ι) p * Q p = _
  simp only [ihom_bd_apply', add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero (fun m _ => by simp [Ne.symm hb])
    · simp
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

section Main

variable (C D : F2Complex)

/-- In a joint code state, the blocks are cocycles. -/
lemma pair_cocycles (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (v : State (C.Qubit ⊕ D.Qubit)) (hv : v ∈ pairCodeSpace C D) (y : Cfg (C.Qubit ⊕ D.Qubit))
    (hy : v y ≠ 0) :
    (∀ m : C.ι, ∑ e : C.Qubit, C.bd e.1 m * y (Sum.inl e) = 0) ∧
      (∀ m : D.ι, ∑ e : D.Qubit, D.bd e.1 m * y (Sum.inr e) = 0) := by
  rw [pairCodeSpace, mem_codeSpaceOf] at hv
  obtain ⟨hZ, _⟩ := hv
  have hZ' : ∀ z ∈ (fun u => Sum.elim u (0 : D.Qubit → ZMod 2)) '' C.zChecks ∪
      (fun u => Sum.elim (0 : C.Qubit → ZMod 2) u) '' D.zChecks, dot z y = 0 := by
    intro z hz
    have h1 := congrFun (hZ z hz) y
    rw [zOp_mulVec'] at h1
    exact sgn2_eq_one (mul_right_cancel₀ hy (h1.trans (one_mul _).symm))
  constructor
  · intro m
    by_cases hm : C.deg m = 1
    · have h := hZ' (Sum.elim (C.toQ (C.bdMap (C.basisVec m))) (0 : D.Qubit → ZMod 2))
        (Or.inl ⟨_, ⟨m, hm, rfl⟩, rfl⟩)
      simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [toQ, bdMap, basisVec, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
        Matrix.col_apply]
    · refine Finset.sum_eq_zero (fun e _ => ?_)
      have : C.bd e.1 m = 0 := by
        by_contra h
        have := hC.1 _ _ h
        rw [e.2] at this
        exact hm (by omega)
      rw [this, zero_mul]
  · intro m
    by_cases hm : D.deg m = 1
    · have h := hZ' (Sum.elim (0 : C.Qubit → ZMod 2) (D.toQ (D.bdMap (D.basisVec m))))
        (Or.inr ⟨_, ⟨m, hm, rfl⟩, rfl⟩)
      simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add] at h
      rw [← h]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [toQ, bdMap, basisVec, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
        Matrix.col_apply]
    · refine Finset.sum_eq_zero (fun e _ => ?_)
      have : D.bd e.1 m = 0 := by
        by_contra h
        have := hD.1 _ _ h
        rw [e.2] at this
        exact hm (by omega)
      rw [this, zero_mul]

lemma cz_hom_inv (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (φ ψ : (chainMapComplex C D).ι → ZMod 2) (hb : φ - ψ ∈ (chainMapComplex C D).boundaries 0)
    (v : State (C.Qubit ⊕ D.Qubit)) (hv : v ∈ pairCodeSpace C D) :
    czGate C D φ *ᵥ v = czGate C D ψ *ᵥ v := by
  obtain ⟨_, Q, hQ⟩ := Submodule.mem_inf.mp hb
  funext y
  simp only [czGate, phaseOp, Matrix.mulVec_diagonal]
  by_cases hy : v y = 0
  · rw [hy, mul_zero, mul_zero]
  · congr 2
    obtain ⟨hcC, hcD⟩ := pair_cocycles C D hC hD v hv y hy
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have e1 : ∀ (e : C.Qubit) (e' : D.Qubit), φ (e.1, e'.1) - ψ (e.1, e'.1) =
        ∑ m, D.bd e'.1 m * Q (e.1, m) + ∑ m, C.bd e.1 m * Q (m, e'.1) := by
      intro e e'
      have h := bdMap_ihom C.dual D Q e.1 e'.1
      have h' : (φ - ψ) (e.1, e'.1) = _ := (congrFun hQ (e.1, e'.1)).symm.trans h
      exact h'
    have e2 : ∀ e : C.Qubit, (∑ e' : D.Qubit, φ (e.1, e'.1) * y (Sum.inl e) * y (Sum.inr e')) -
        ∑ e' : D.Qubit, ψ (e.1, e'.1) * y (Sum.inl e) * y (Sum.inr e') =
        ∑ e' : D.Qubit, (∑ m, D.bd e'.1 m * Q (e.1, m) + ∑ m, C.bd e.1 m * Q (m, e'.1)) *
          y (Sum.inl e) * y (Sum.inr e') := by
      intro e
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun e' _ => ?_)
      rw [← e1]
      ring
    rw [Finset.sum_congr rfl (fun e _ => e2 e)]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have t1 : ∑ e : C.Qubit, ∑ e' : D.Qubit, ∑ m, D.bd e'.1 m * Q (e.1, m) * y (Sum.inl e) *
        y (Sum.inr e') = 0 := by
      refine Finset.sum_eq_zero (fun e _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      have := hcD m
      calc ∑ e' : D.Qubit, D.bd e'.1 m * Q (e.1, m) * y (Sum.inl e) * y (Sum.inr e')
          = (∑ e' : D.Qubit, D.bd e'.1 m * y (Sum.inr e')) * (Q (e.1, m) * y (Sum.inl e)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun e' _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    have t2 : ∑ e : C.Qubit, ∑ e' : D.Qubit, ∑ m, C.bd e.1 m * Q (m, e'.1) * y (Sum.inl e) *
        y (Sum.inr e') = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun e' _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      have := hcC m
      calc ∑ e : C.Qubit, C.bd e.1 m * Q (m, e'.1) * y (Sum.inl e) * y (Sum.inr e')
          = (∑ e : C.Qubit, C.bd e.1 m * y (Sum.inl e)) * (Q (m, e'.1) * y (Sum.inr e')) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    rw [t1, t2, add_zero]


lemma applyMap_bd (Q : (chainMapComplex C D).ι → ZMod 2) (c : C.ι → ZMod 2)
    (hc : C.cobdMap c = 0) :
    applyMap ((chainMapComplex C D).bdMap Q) c = D.bd *ᵥ applyMap Q c := by
  funext y
  have hcm : ∀ m : C.ι, ∑ x : C.ι, C.bd x m * c x = 0 := by
    intro m
    have := congrFun hc m
    simp only [cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.zero_apply] at this
    exact this
  have h1 : applyMap ((chainMapComplex C D).bdMap Q) c y =
      ∑ x : C.ι, (∑ m, D.bd y m * Q (x, m) + ∑ m, C.bd x m * Q (m, y)) * c x := by
    show ∑ x : C.ι, (ihom C.dual D).bdMap Q (x, y) * c x = _
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact congrArg (· * c x) (bdMap_ihom C.dual D Q x y)
  rw [h1]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have h2 : ∑ x : C.ι, ∑ m : C.ι, C.bd x m * Q (m, y) * c x = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    calc ∑ x : C.ι, C.bd x m * Q (m, y) * c x = (∑ x : C.ι, C.bd x m * c x) * Q (m, y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring
      _ = 0 := by rw [hcm m, zero_mul]
  rw [h2, add_zero]
  show _ = ∑ m, D.bd y m * ∑ x : C.ι, Q (x, m) * c x
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

lemma meas_hom_inv (φ ψ : (chainMapComplex C D).ι → ZMod 2)
    (hb : φ - ψ ∈ (chainMapComplex C D).boundaries (-1)) (cb : CohomBasis C (-1))
    (LD : LogicalBasis D) (i : Fin cb.k) (β : Fin LD.k) :
    D.pair (LD.xrep β) (applyMap φ (cb.xrep i)) = D.pair (LD.xrep β) (applyMap ψ (cb.xrep i)) := by
  obtain ⟨_, Q, hQ⟩ := Submodule.mem_inf.mp hb
  have hc : C.cobdMap (cb.xrep i) = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp (cb.rep_mem i)).2
  have h1 : applyMap φ (cb.xrep i) - applyMap ψ (cb.xrep i) =
      D.bd *ᵥ applyMap Q (cb.xrep i) := by
    rw [← applyMap_bd C D Q _ hc]
    have hQ' : (chainMapComplex C D).bdMap Q = φ - ψ := hQ
    rw [hQ']
    funext y
    simp only [applyMap, Pi.sub_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show _ = (φ (x, y) - ψ (x, y)) * _
    simp only [toMap]
    ring
  have h2 : D.pair (LD.xrep β) (D.bd *ᵥ applyMap Q (cb.xrep i)) = 0 := by
    rw [pair_bd]
    have : D.cobdMap (LD.xrep β) = 0 :=
      LinearMap.mem_ker.mp (Submodule.mem_inf.mp (LD.xrep_mem β)).2
    rw [this]
    simp [pair]
  rw [← h1] at h2
  have h3 : D.pair (LD.xrep β) (applyMap φ (cb.xrep i) - applyMap ψ (cb.xrep i)) =
      D.pair (LD.xrep β) (applyMap φ (cb.xrep i)) - D.pair (LD.xrep β) (applyMap ψ (cb.xrep i)) := by
    simp [pair, mul_sub, Finset.sum_sub_distrib]
  rw [h3] at h2
  exact sub_eq_zero.mp h2

/-- The chain realising a `CZ` pattern. -/
def czChain (LC : LogicalBasis C) (LD : LogicalBasis D) (T : Fin LD.k → Fin LC.k → ZMod 2) :
    (chainMapComplex C D).ι → ZMod 2 :=
  fun p => ∑ α, ∑ β, T β α * LC.zrep α p.1 * LD.zrep β p.2

lemma zrep_bd' (X : F2Complex) (L : LogicalBasis X) (α : Fin L.k) (y : X.ι) :
    ∑ m, X.bd y m * L.zrep α m = 0 := by
  have := congrFun (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (L.zrep_mem α)).2) y
  simp only [bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at this
  exact this

lemma czChain_mem (LC : LogicalBasis C) (LD : LogicalBasis D) (T : Fin LD.k → Fin LC.k → ZMod 2) :
    czChain C D LC LD T ∈ (chainMapComplex C D).cycles 0 := by
  refine Submodule.mem_inf.mpr ⟨fun p hp => ?_, LinearMap.mem_ker.mpr ?_⟩
  · simp only [czChain]
    refine Finset.sum_eq_zero (fun α _ => Finset.sum_eq_zero (fun β _ => ?_))
    have hz1 := (Submodule.mem_inf.mp (LC.zrep_mem α)).1
    have hz2 := (Submodule.mem_inf.mp (LD.zrep_mem β)).1
    by_cases h1 : C.deg p.1 = 0
    · have h2 : D.deg p.2 ≠ 0 := by
        intro h2
        apply hp
        show D.deg p.2 - -C.deg p.1 = 0
        rw [h1, h2]
        rfl
      rw [hz2 p.2 h2, mul_zero]
    · rw [hz1 p.1 h1, mul_zero, zero_mul]
  · funext p
    obtain ⟨x, y⟩ := p
    have h := bdMap_ihom C.dual D (czChain C D LC LD T) x y
    refine h.trans ?_
    show ∑ m, D.bd y m * czChain C D LC LD T (x, m) +
      ∑ m : C.ι, C.bd x m * czChain C D LC LD T (m, y) = 0
    simp only [czChain, Finset.mul_sum]
    have t1 : ∑ m, ∑ α, ∑ β, D.bd y m * (T β α * LC.zrep α x * LD.zrep β m) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun α _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun β _ => ?_)
      have := zrep_bd' D LD β y
      calc ∑ m, D.bd y m * (T β α * LC.zrep α x * LD.zrep β m)
          = (∑ m, D.bd y m * LD.zrep β m) * (T β α * LC.zrep α x) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    have t2 : ∑ m : C.ι, ∑ α, ∑ β, C.bd x m * (T β α * LC.zrep α m * LD.zrep β y) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun α _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun β _ => ?_)
      have := zrep_bd' C LC α x
      calc ∑ m : C.ι, C.bd x m * (T β α * LC.zrep α m * LD.zrep β y)
          = (∑ m, C.bd x m * LC.zrep α m) * (T β α * LD.zrep β y) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    rw [t1, t2, add_zero]

lemma pair_comm' (X : F2Complex) (a b : X.ι → ZMod 2) : X.pair a b = X.pair b a := by
  simp only [pair, mul_comm]

lemma logCZ_czChain (LC : LogicalBasis C) (LD : LogicalBasis D) (T : Fin LD.k → Fin LC.k → ZMod 2) :
    ∀ β α, logCZ LC LD (czChain C D LC LD T) β α = T β α := by
  intro β α
  have h1 : applyMap (czChain C D LC LD T) (LC.xrep α) = ∑ β', T β' α • LD.zrep β' := by
    funext y
    show ∑ x : C.ι, (∑ α', ∑ β', T β' α' * LC.zrep α' x * LD.zrep β' y) * LC.xrep α x = _
    simp only [Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have : ∀ α' : Fin LC.k, ∑ x : C.ι, ∑ β', T β' α' * LC.zrep α' x * LD.zrep β' y * LC.xrep α x =
        ∑ β', T β' α' * LD.zrep β' y * C.pair (LC.xrep α) (LC.zrep α') := by
      intro α'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun β' _ => ?_)
      simp only [pair, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    simp only [this, LC.dual]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun β' _ => ?_)
    rw [Finset.sum_eq_single α]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · simp
  show D.pair (LD.xrep β) (applyMap (czChain C D LC LD T) (LC.xrep α)) = _
  rw [h1]
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ β' : Fin LD.k, ∑ x : D.ι, LD.xrep β x * (T β' α * LD.zrep β' x) =
      T β' α * D.pair (LD.xrep β) (LD.zrep β') := by
    intro β'
    simp only [pair, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  simp only [this, LD.dual]
  rw [Finset.sum_eq_single β]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb), mul_zero]
  · simp


/-! ### Dual cycles for a cohomology basis -/

/-- A `(-1)`-cochain orthogonal to all `(-1)`-cycles is a coboundary. -/
lemma perp_cyc (hC : C.IsChainComplex) (c : C.ι → ZMod 2) (hc : c ∈ C.degSubmodule (-1))
    (h : ∀ z ∈ C.cycles (-1), C.pair c z = 0) : c ∈ C.coboundaries (-1) := by
  set T : ({x : C.ι // C.deg x = -2} → ZMod 2) →ₗ[ZMod 2] ({x : C.ι // C.deg x = -1} → ZMod 2) :=
    { toFun := fun u v => ∑ w : {x : C.ι // C.deg x = -2}, C.bd w.1 v.1 * u w
      map_add' := fun a b => by
        funext v
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun t a => by
        funext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        ring } with hT
  set cV : {x : C.ι // C.deg x = -1} → ZMod 2 := fun v => c v.1 with hcV
  by_cases hmem : cV ∈ LinearMap.range T
  · obtain ⟨u, hu⟩ := hmem
    set U : C.ι → ZMod 2 := fun x => if h : C.deg x = -2 then u ⟨x, h⟩ else 0 with hU
    refine Submodule.mem_inf.mpr ⟨hc, ⟨U, ?_⟩⟩
    funext x
    have h1 : C.cobdMap U x = ∑ y, C.bd y x * U y := by
      simp only [cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [h1]
    have h2 : ∑ y, C.bd y x * U y = ∑ w : {x : C.ι // C.deg x = -2}, C.bd w.1 x * u w := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y => C.deg y = -2))
        (fun y _ hy => by
          have : C.deg y ≠ -2 := by simpa using hy
          simp [hU, this])]
      rw [Finset.sum_subtype (p := fun y => C.deg y = -2) (Finset.univ.filter fun y => C.deg y = -2)
        (by simp)]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      simp [hU, w.2]
    rw [h2]
    by_cases hx : C.deg x = -1
    · have := congrFun hu ⟨x, hx⟩
      simp only [hT, LinearMap.coe_mk, AddHom.coe_mk, hcV] at this
      exact this
    · rw [hc x hx]
      refine Finset.sum_eq_zero (fun w _ => ?_)
      have : C.bd w.1 x = 0 := by
        by_contra hne
        have := hC.1 _ _ hne
        rw [w.2] at this
        exact hx (by omega)
      rw [this, zero_mul]
  · exfalso
    obtain ⟨f, hf, hfb⟩ := Submodule.exists_le_ker_of_notMem hmem
    set zv : {x : C.ι // C.deg x = -1} → ZMod 2 := fun v => f (Pi.single v 1) with hzv
    have hfexp : ∀ y : {x : C.ι // C.deg x = -1} → ZMod 2, f y = ∑ v, zv v * y v := by
      intro y
      have hy : y = ∑ v, y v • (Pi.single v 1 : {x : C.ι // C.deg x = -1} → ZMod 2) := by
        funext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb
          rw [Pi.single_eq_of_ne (Ne.symm hb), mul_zero]
        · simp
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_smul, smul_eq_mul, mul_comm]
    set Z : C.ι → ZMod 2 := fun x => if h : C.deg x = -1 then zv ⟨x, h⟩ else 0 with hZ
    have hZcyc : Z ∈ C.cycles (-1) := by
      refine Submodule.mem_inf.mpr ⟨fun x hx => by simp [hZ, hx], LinearMap.mem_ker.mpr ?_⟩
      funext x
      have h1 : C.bdMap Z x = ∑ y, C.bd x y * Z y := by
        simp only [bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [h1, Pi.zero_apply]
      have h2 : ∑ y, C.bd x y * Z y = ∑ v : {x : C.ι // C.deg x = -1}, C.bd x v.1 * zv v := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y => C.deg y = -1))
          (fun y _ hy => by
            have : C.deg y ≠ -1 := by simpa using hy
            simp [hZ, this])]
        rw [Finset.sum_subtype (p := fun y => C.deg y = -1) (Finset.univ.filter fun y => C.deg y = -1)
          (by simp)]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        simp [hZ, v.2]
      rw [h2]
      by_cases hx : C.deg x = -2
      · have h3 := hfb (LinearMap.mem_range_self T (Pi.single ⟨x, hx⟩ 1))
        rw [LinearMap.mem_ker, hfexp] at h3
        rw [← h3]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        simp only [hT, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp only [Pi.single_eq_same, mul_one]
          ring
        · intro b _ hb
          rw [Pi.single_eq_of_ne hb, mul_zero]
        · simp
      · refine Finset.sum_eq_zero (fun v _ => ?_)
        have : C.bd x v.1 = 0 := by
          by_contra hne
          have := hC.1 _ _ hne
          rw [v.2] at this
          exact hx (by omega)
        rw [this, zero_mul]
    have h4 := h Z hZcyc
    apply hf
    rw [hfexp]
    rw [← h4]
    simp only [pair]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y => C.deg y = -1))
      (fun y _ hy => by
        have : C.deg y ≠ -1 := by simpa using hy
        simp [hZ, this])]
    rw [Finset.sum_subtype (p := fun y => C.deg y = -1) (Finset.univ.filter fun y => C.deg y = -1)
      (by simp)]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp [hZ, v.2, hcV]
    ring


lemma dual_cycles (hC : C.IsChainComplex) (cb : CohomBasis C (-1)) (j : Fin cb.k) :
    ∃ z ∈ C.cycles (-1), ∀ i, C.pair (cb.xrep i) z = if i = j then 1 else 0 := by
  set Θ : (C.cycles (-1)) →ₗ[ZMod 2] (Fin cb.k → ZMod 2) :=
    { toFun := fun z i => C.pair (cb.xrep i) z.1
      map_add' := fun a b => by
        funext i
        simp [pair, mul_add, Finset.sum_add_distrib]
      map_smul' := fun t a => by
        funext i
        simp only [pair, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        ring } with hΘ
  by_cases hmem : (Pi.single j 1 : Fin cb.k → ZMod 2) ∈ LinearMap.range Θ
  · obtain ⟨z, hz⟩ := hmem
    refine ⟨z.1, z.2, fun i => ?_⟩
    have := congrFun hz i
    simp only [hΘ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, Pi.single_apply]
  · exfalso
    obtain ⟨f, hf, hfb⟩ := Submodule.exists_le_ker_of_notMem hmem
    set t : Fin cb.k → ZMod 2 := fun i => f (Pi.single i 1) with ht
    have hfexp : ∀ y : Fin cb.k → ZMod 2, f y = ∑ i, t i * y i := by
      intro y
      have hy : y = ∑ i, y i • (Pi.single i 1 : Fin cb.k → ZMod 2) := by
        funext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb
          rw [Pi.single_eq_of_ne (Ne.symm hb), mul_zero]
        · simp
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, smul_eq_mul, mul_comm]
    have hperp : ∀ z ∈ C.cycles (-1), C.pair (∑ i, t i • cb.xrep i) z = 0 := by
      intro z hz
      have h1 := hfb (LinearMap.mem_range_self Θ ⟨z, hz⟩)
      rw [LinearMap.mem_ker, hfexp] at h1
      rw [← h1]
      simp only [hΘ, LinearMap.coe_mk, AddHom.coe_mk, pair, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => ?_))
      ring
    have hdeg : (∑ i, t i • cb.xrep i) ∈ C.degSubmodule (-1) :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.mem_inf.mp (cb.rep_mem i)).1)
    have hcob := perp_cyc C hC _ hdeg hperp
    have ht0 := cb.indep t hcob
    apply hf
    rw [hfexp, ht0]
    simp

lemma span_family (LD : LogicalBasis D) (r : ℕ) (v : Fin r → Fin LD.k → ZMod 2) (k : ℕ)
    (hd : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ k) :
    ∃ w : Fin k → Fin LD.k → ZMod 2, ∀ s : Fin LD.k → ZMod 2,
      (∀ i, ∑ β, s β * w i β = 0) ↔ (∀ i, ∑ β, v i β * s β = 0) := by
  set S := Submodule.span (ZMod 2) (Set.range v) with hS
  set bS := Module.finBasis (ZMod 2) S with hbS
  set w : Fin k → Fin LD.k → ZMod 2 := fun i =>
    if h : i.val < Module.finrank (ZMod 2) S then ((bS ⟨i.val, h⟩ : S) : Fin LD.k → ZMod 2) else 0
    with hw
  refine ⟨w, fun s => ?_⟩
  set ℓ : (Fin LD.k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u => ∑ β, u β * s β
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        ring } with hℓ
  have hwS : ∀ i, w i ∈ S := by
    intro i
    simp only [hw]
    split_ifs with h
    · exact (bS ⟨i.val, h⟩).2
    · exact S.zero_mem
  constructor
  · intro hws i
    have hb : ∀ j : Fin (Module.finrank (ZMod 2) S), ℓ (bS j) = 0 := by
      intro j
      have hj : j.val < k := lt_of_lt_of_le j.2 hd
      have := hws ⟨j.val, hj⟩
      simp only [hw, dif_pos j.2] at this
      simp only [hℓ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← this]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [mul_comm]
    have hvS : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hrep := bS.sum_repr ⟨v i, hvS⟩
    have h2 : ℓ (v i) = 0 := by
      have : v i = ∑ j, bS.repr ⟨v i, hvS⟩ j • ((bS j : S) : Fin LD.k → ZMod 2) := by
        have := congrArg Subtype.val hrep
        rw [Submodule.coe_sum] at this
        simp only [Submodule.coe_smul] at this
        exact this.symm
      rw [this, map_sum]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [map_smul, hb j, smul_zero]
    exact h2
  · intro hv i
    have hle : S ≤ LinearMap.ker ℓ := by
      rw [hS, Submodule.span_le]
      rintro _ ⟨i', rfl⟩
      exact hv i'
    have := hle (hwS i)
    rw [LinearMap.mem_ker] at this
    simp only [hℓ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [mul_comm]

/-- The chain realising a measurement pattern. -/
def measChain (LD : LogicalBasis D) {k : ℕ} (z : Fin k → C.ι → ZMod 2)
    (w : Fin k → Fin LD.k → ZMod 2) : (chainMapComplex C D).ι → ZMod 2 :=
  fun p => ∑ j, ∑ β, w j β * z j p.1 * LD.zrep β p.2

lemma measChain_mem (LD : LogicalBasis D) {k : ℕ} (z : Fin k → C.ι → ZMod 2)
    (w : Fin k → Fin LD.k → ZMod 2) (hz : ∀ j, z j ∈ C.cycles (-1)) :
    measChain C D LD z w ∈ (chainMapComplex C D).cycles (-1) := by
  refine Submodule.mem_inf.mpr ⟨fun p hp => ?_, LinearMap.mem_ker.mpr ?_⟩
  · simp only [measChain]
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun β _ => ?_))
    have hz1 := (Submodule.mem_inf.mp (hz j)).1
    have hz2 := (Submodule.mem_inf.mp (LD.zrep_mem β)).1
    by_cases h1 : C.deg p.1 = -1
    · have h2 : D.deg p.2 ≠ 0 := by
        intro h2
        apply hp
        show D.deg p.2 - -C.deg p.1 = -1
        rw [h1, h2]
        rfl
      rw [hz2 p.2 h2, mul_zero]
    · rw [hz1 p.1 h1, mul_zero, zero_mul]
  · funext p
    obtain ⟨x, y⟩ := p
    have h := bdMap_ihom C.dual D (measChain C D LD z w) x y
    refine h.trans ?_
    show ∑ m, D.bd y m * measChain C D LD z w (x, m) +
      ∑ m : C.ι, C.bd x m * measChain C D LD z w (m, y) = 0
    simp only [measChain, Finset.mul_sum]
    have t1 : ∑ m, ∑ j, ∑ β, D.bd y m * (w j β * z j x * LD.zrep β m) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun β _ => ?_)
      have := zrep_bd' D LD β y
      calc ∑ m, D.bd y m * (w j β * z j x * LD.zrep β m)
          = (∑ m, D.bd y m * LD.zrep β m) * (w j β * z j x) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    have t2 : ∑ m : C.ι, ∑ j, ∑ β, C.bd x m * (w j β * z j m * LD.zrep β y) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun β _ => ?_)
      have : ∑ m, C.bd x m * z j m = 0 := by
        have := congrFun (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (hz j)).2) x
        simp only [bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        exact this
      calc ∑ m : C.ι, C.bd x m * (w j β * z j m * LD.zrep β y)
          = (∑ m, C.bd x m * z j m) * (w j β * LD.zrep β y) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    rw [t1, t2, add_zero]

lemma measChain_pair (LD : LogicalBasis D) (cb : CohomBasis C (-1)) (z : Fin cb.k → C.ι → ZMod 2)
    (w : Fin cb.k → Fin LD.k → ZMod 2)
    (hdual : ∀ i j, C.pair (cb.xrep i) (z j) = if i = j then 1 else 0) (i : Fin cb.k)
    (β : Fin LD.k) :
    D.pair (LD.xrep β) (applyMap (measChain C D LD z w) (cb.xrep i)) = w i β := by
  have h1 : applyMap (measChain C D LD z w) (cb.xrep i) = ∑ β', w i β' • LD.zrep β' := by
    funext y
    show ∑ x : C.ι, (∑ j, ∑ β', w j β' * z j x * LD.zrep β' y) * cb.xrep i x = _
    simp only [Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have : ∀ j : Fin cb.k, ∑ x : C.ι, ∑ β', w j β' * z j x * LD.zrep β' y * cb.xrep i x =
        ∑ β', w j β' * LD.zrep β' y * C.pair (cb.xrep i) (z j) := by
      intro j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun β' _ => ?_)
      simp only [pair, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    simp only [this, hdual]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun β' _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · simp
  rw [h1]
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ β' : Fin LD.k, ∑ x : D.ι, LD.xrep β x * (w i β' * LD.zrep β' x) =
      w i β' * D.pair (LD.xrep β) (LD.zrep β') := by
    intro β'
    simp only [pair, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  simp only [this, LD.dual]
  rw [Finset.sum_eq_single β]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb), mul_zero]
  · simp

end Main

end CM15

open CM15 in
/-- **Theorem III.15**, arXiv:2609.02999v1, pp. 18-19. -/
theorem solution (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (LC : LogicalBasis C) (LD : LogicalBasis D) (cb : CohomBasis C (-1))
    (ψa : State (ClusterQ C)) (hψa : ψa ∈ clusterSpace C) :
    -- (1) logical CZ gates from `H_0`
    (∀ φ ∈ (chainMapComplex C D).cycles 0,
      Preserves (czGate C D φ) (pairCodeSpace C D) ∧
      ∃ T : Fin LD.k → Fin LC.k → ZMod 2, ∀ (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2),
        czGate C D φ *ᵥ pairLogState LC LD sC sD =
          sgn2 (∑ α, ∑ β, T β α * sC α * sD β) • pairLogState LC LD sC sD) ∧
    (∀ φ ∈ (chainMapComplex C D).cycles 0, ∀ ψ ∈ (chainMapComplex C D).cycles 0,
      φ - ψ ∈ (chainMapComplex C D).boundaries 0 →
        ∀ v ∈ pairCodeSpace C D, czGate C D φ *ᵥ v = czGate C D ψ *ᵥ v) ∧
    -- (2) logical Z measurements from `H_{-1}`
    (∀ φ ∈ (chainMapComplex C D).cycles (-1),
      ∀ (mX : Cfg (C.BasisAt (-1))) (mZ : Cfg C.Qubit),
        ∃ (a b : D.Qubit → ZMod 2) (lam : Fin cb.k → ZMod 2) (c : ℂ),
          ∀ sD : Fin LD.k → ZMod 2,
            pauliOp a b *ᵥ measureAncZ mZ (measureAncX mX
                (surgeryCZ C D φ *ᵥ surgInit ψa (logState LD sD))) =
              (if ∀ i, ∑ β, sD β * D.pair (LD.xrep β) (applyMap φ (cb.xrep i)) = lam i then c
                else 0) • logState LD sD) ∧
    (∀ φ ∈ (chainMapComplex C D).cycles (-1), ∀ ψ ∈ (chainMapComplex C D).cycles (-1),
      φ - ψ ∈ (chainMapComplex C D).boundaries (-1) →
        ∀ i β, D.pair (LD.xrep β) (applyMap φ (cb.xrep i)) =
          D.pair (LD.xrep β) (applyMap ψ (cb.xrep i))) ∧
    -- (3) exhaustiveness
    (∀ T : Fin LD.k → Fin LC.k → ZMod 2, ∃ φ ∈ (chainMapComplex C D).cycles 0,
      ∀ (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2),
        czGate C D φ *ᵥ pairLogState LC LD sC sD =
          sgn2 (∑ α, ∑ β, T β α * sC α * sD β) • pairLogState LC LD sC sD) ∧
    (∀ (r : ℕ) (v : Fin r → Fin LD.k → ZMod 2),
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ cb.k →
      ∃ φ ∈ (chainMapComplex C D).cycles (-1),
        ∀ (mX : Cfg (C.BasisAt (-1))) (mZ : Cfg C.Qubit),
          ∃ (a b : D.Qubit → ZMod 2) (lam : Fin r → ZMod 2) (c : ℂ),
            ∀ sD : Fin LD.k → ZMod 2,
              pauliOp a b *ᵥ measureAncZ mZ (measureAncX mX
                  (surgeryCZ C D φ *ᵥ surgInit ψa (logState LD sD))) =
                (if ∀ i, ∑ β, v i β * sD β = lam i then c else 0) • logState LD sD) := by
  refine ⟨fun φ hφ => ⟨((theorem_III_5 C D hC hD LC LD).1 φ hφ).1, logCZ LC LD φ,
      ((theorem_III_5 C D hC hD LC LD).1 φ hφ).2⟩,
    fun φ _ ψ _ hb v hv => cz_hom_inv C D hC hD φ ψ hb v hv,
    fun φ hφ mX mZ => theorem_III_8 C D hC hD φ hφ cb LD ψa hψa mX mZ,
    fun φ _ ψ _ hb i β => meas_hom_inv C D φ ψ hb cb LD i β,
    fun T => ⟨czChain C D LC LD T, czChain_mem C D LC LD T, fun sC sD => ?_⟩, ?_⟩
  · have := ((theorem_III_5 C D hC hD LC LD).1 _ (czChain_mem C D LC LD T)).2 sC sD
    simp only [logCZ_czChain C D LC LD T] at this
    exact this
  · intro r v hrank
    obtain ⟨w, hw⟩ := span_family D LD r v cb.k hrank
    choose z hz hdual using dual_cycles C hC cb
    refine ⟨measChain C D LD z w, measChain_mem C D LD z w hz, fun mX mZ => ?_⟩
    obtain ⟨a, b, lam', c', h⟩ := theorem_III_8 C D hC hD _ (measChain_mem C D LD z w hz) cb LD
      ψa hψa mX mZ
    have hW : ∀ i β, D.pair (LD.xrep β) (applyMap (measChain C D LD z w) (cb.xrep i)) = w i β :=
      measChain_pair C D LD cb z w (fun i j => hdual j i)
    have hcond : ∀ sD : Fin LD.k → ZMod 2,
        (∀ i, ∑ β, sD β * D.pair (LD.xrep β) (applyMap (measChain C D LD z w) (cb.xrep i)) =
          lam' i) ↔ (∀ i, ∑ β, sD β * w i β = lam' i) := by
      intro sD
      simp only [hW]
    by_cases hcons : ∃ s0 : Fin LD.k → ZMod 2, ∀ i, ∑ β, s0 β * w i β = lam' i
    · obtain ⟨s0, hs0⟩ := hcons
      refine ⟨a, b, fun i => ∑ β, v i β * s0 β, c', fun sD => ?_⟩
      rw [h sD]
      have hsub : ∀ (u : Fin LD.k → ZMod 2) (i : Fin cb.k),
          ∑ β, (sD - s0) β * w i β = ∑ β, sD β * w i β - ∑ β, s0 β * w i β := by
        intro u i
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have hsub' : ∀ i : Fin r,
          ∑ β, v i β * (sD - s0) β = ∑ β, v i β * sD β - ∑ β, v i β * s0 β := by
        intro i
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have hPQ : (∀ i, ∑ β, sD β * w i β = lam' i) ↔
          (∀ i, ∑ β, v i β * sD β = ∑ β, v i β * s0 β) := by
        constructor
        · intro hP
          have h0 := (hw (sD - s0)).mp (fun i => by rw [hsub sD i, hP i, hs0 i, sub_self])
          intro i
          have := h0 i
          rw [hsub' i] at this
          exact sub_eq_zero.mp this
        · intro hQ
          have h0 := (hw (sD - s0)).mpr (fun i => by rw [hsub' i, hQ i, sub_self])
          intro i
          have := h0 i
          rw [hsub sD i, hs0 i] at this
          exact sub_eq_zero.mp this
      by_cases hP : ∀ i, ∑ β, sD β * D.pair (LD.xrep β) (applyMap (measChain C D LD z w) (cb.xrep i)) =
          lam' i
      · rw [if_pos hP, if_pos (hPQ.mp ((hcond sD).mp hP))]
      · rw [if_neg hP, if_neg (fun hQ => hP ((hcond sD).mpr (hPQ.mpr hQ)))]
    · refine ⟨a, b, 0, 0, fun sD => ?_⟩
      rw [h sD, if_neg (fun hc => hcons ⟨sD, (hcond sD).mp hc⟩)]
      simp
