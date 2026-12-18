-- Prove2me | solution 1 for ChainMapHierarchy.theorem_III_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:19:22.336409+00:00
-- url     : https://prove2.me/submissions/ccda412e-bbd7-45b3-b5b8-075535db1559

import Mathlib
import Definitions.hex_86.hex_b8.Def_ChainMapHierarchy_ChainGates

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open BasedComplex

namespace CM5

variable {C : F2Complex}

def permOp {Q : Type} [Fintype Q] (f : Cfg Q → Cfg Q) : Op Q :=
  Matrix.of fun y' y => if y' = f y then 1 else 0

lemma permOp_mulVec {Q : Type} [Fintype Q] (f : Cfg Q → Cfg Q) (hf : ∀ y, f (f y) = y)
    (ψ : State Q) (y' : Cfg Q) : (permOp f *ᵥ ψ) y' = ψ (f y') := by
  simp only [permOp, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y')]
  · rw [hf, if_pos rfl, one_mul]
  · intro y _ hy
    have : ¬ y' = f y := by
      intro h
      apply hy
      rw [h, hf]
    rw [if_neg this, zero_mul]
  · simp

lemma cfg_add_self {Q : Type} (a : Q → ZMod 2) : a + a = 0 := by
  funext q
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  simp [this]

lemma xOp_mulVec {Q : Type} [Fintype Q] (a : Q → ZMod 2) (ψ : State Q) (y : Cfg Q) :
    (xOp a *ᵥ ψ) y = ψ (y + a) := by
  have h : xOp a = permOp (fun t => t + a) := by
    ext s t
    simp [xOp, permOp]
  rw [h, permOp_mulVec _ (fun t => by
    show t + a + a = t
    rw [add_assoc, cfg_add_self, add_zero])]

lemma zOp_mulVec {Q : Type} [Fintype Q] (b : Q → ZMod 2) (ψ : State Q) (y : Cfg Q) :
    (zOp b *ᵥ ψ) y = sgn2 (dot b y) * ψ y := by
  simp [zOp, Matrix.mulVec_diagonal]

lemma mem_codeSpaceOf {Q : Type} [Fintype Q] (Zc Xc : Set (Q → ZMod 2)) (ψ : State Q) :
    ψ ∈ codeSpaceOf Zc Xc ↔ (∀ z ∈ Zc, zOp z *ᵥ ψ = ψ) ∧ (∀ x ∈ Xc, xOp x *ᵥ ψ = ψ) := by
  simp [codeSpaceOf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma sgn2_eq_one {t : ZMod 2} (h : sgn2 t = 1) : t = 0 := by
  by_contra ht
  simp only [sgn2, if_neg ht] at h
  norm_num at h

lemma cobd_basisVec (x p : C.ι) : C.cobdMap (C.basisVec x) p = C.bd x p := by
  simp [cobdMap, basisVec, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]

lemma cobd_cobd (hC : C.IsChainComplex) (β : C.ι → ZMod 2) : C.cobdMap (C.cobdMap β) = 0 := by
  have h : C.bdᵀ * C.bdᵀ = 0 := by
    rw [← Matrix.transpose_mul, hC.2, Matrix.transpose_zero]
  simp only [cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]


lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma dot_add_right {Q : Type} [Fintype Q] (b s t : Q → ZMod 2) :
    dot b (s + t) = dot b s + dot b t := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma sum_deg0 (f : C.ι → ZMod 2) (hf : ∀ x, C.deg x ≠ 0 → f x = 0) :
    ∑ x, f x = ∑ q : C.Qubit, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => C.deg x = 0))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => C.deg x = 0) (Finset.univ.filter fun x => C.deg x = 0)
    (by simp) f]

lemma ofQ_apply_q (u : C.Qubit → ZMod 2) (q : C.Qubit) : C.ofQ u q.1 = u q := by
  simp [ofQ, q.2]

lemma ofQ_ne (u : C.Qubit → ZMod 2) (x : C.ι) (hx : C.deg x ≠ 0) : C.ofQ u x = 0 := by
  simp [ofQ, hx]

lemma ofQ_add (u v : C.Qubit → ZMod 2) : C.ofQ (u + v) = C.ofQ u + C.ofQ v := by
  funext x
  by_cases hx : C.deg x = 0 <;> simp [ofQ, hx]

lemma ofQ_toQ (a : C.ι → ZMod 2) (ha : a ∈ C.degSubmodule 0) : C.ofQ (C.toQ a) = a := by
  funext x
  by_cases hx : C.deg x = 0
  · simp [ofQ, toQ, hx]
  · simp only [ofQ, dif_neg hx]
    exact (ha x hx).symm

lemma toQ_ofQ (u : C.Qubit → ZMod 2) : C.toQ (C.ofQ u) = u := by
  funext q
  exact ofQ_apply_q u q

lemma toQ_add (a b : C.ι → ZMod 2) : C.toQ (a + b) = C.toQ a + C.toQ b := rfl

lemma ofQ_mem_deg (u : C.Qubit → ZMod 2) : C.ofQ u ∈ C.degSubmodule 0 := by
  intro x hx
  exact ofQ_ne u x hx

lemma dot_zcheck (p : C.ι) (y : C.Qubit → ZMod 2) :
    dot (C.toQ (C.bdMap (C.basisVec p))) y = C.cobdMap (C.ofQ y) p := by
  have h1 : C.cobdMap (C.ofQ y) p = ∑ x, C.ofQ y x * C.bd x p := by
    simp [cobdMap, Matrix.vecMul, dotProduct]
  rw [h1, sum_deg0 _ (fun x hx => by rw [ofQ_ne y x hx, zero_mul])]
  simp only [dot, toQ, bdMap, basisVec, Matrix.mulVecLin_apply, ofQ_apply_q]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Matrix.mulVec_single_one, Matrix.col_apply, mul_comm]

lemma cobd_deg0_off (hC : C.IsChainComplex) (a : C.ι → ZMod 2) (ha : a ∈ C.degSubmodule 0)
    (p : C.ι) (hp : C.deg p ≠ 1) : C.cobdMap a p = 0 := by
  simp only [cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases hx : C.deg x = 0
  · have : C.bd x p = 0 := by
      by_contra h
      have := hC.1 x p h
      omega
    rw [this, zero_mul]
  · rw [ha x hx, mul_zero]

lemma mem_cocycles_iff (hC : C.IsChainComplex) (y : C.Qubit → ZMod 2) :
    C.ofQ y ∈ C.cocycles 0 ↔ ∀ p, C.deg p = 1 → C.cobdMap (C.ofQ y) p = 0 := by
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
    by_cases hp : C.deg p = 1
    · exact h p hp
    · exact cobd_deg0_off hC _ (ofQ_mem_deg y) p hp

lemma cobd_basis_deg (hC : C.IsChainComplex) (v : C.ι) (hv : C.deg v = -1) :
    C.cobdMap (C.basisVec v) ∈ C.degSubmodule 0 := by
  intro x hx
  rw [cobd_basisVec]
  by_contra h
  have := hC.1 v x h
  omega

lemma dot_comm' {Q : Type} [Fintype Q] (b s : Q → ZMod 2) : dot b s = dot s b := by
  simp only [dot, mul_comm]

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

lemma cob_le_coc (hC : C.IsChainComplex) : C.coboundaries 0 ≤ C.cocycles 0 := by
  intro c hc
  obtain ⟨hc0, hc1⟩ := Submodule.mem_inf.mp hc
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hc1
  exact Submodule.mem_inf.mpr ⟨hc0, LinearMap.mem_ker.mpr (cobd_cobd hC w)⟩

lemma ofQ_zero : C.ofQ 0 = 0 := by
  funext x
  simp [ofQ]

lemma xcheck_mem_cob (hC : C.IsChainComplex) (v : C.ι) (hv : C.deg v = -1) :
    C.cobdMap (C.basisVec v) ∈ C.coboundaries 0 :=
  Submodule.mem_inf.mpr ⟨cobd_basis_deg hC v hv, LinearMap.mem_range_self _ _⟩

lemma sum_degj (j : ℤ) (f : C.ι → ZMod 2) (hf : ∀ x, C.deg x ≠ j → f x = 0) :
    ∑ x, f x = ∑ q : {x : C.ι // C.deg x = j}, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => C.deg x = j))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => C.deg x = j) (Finset.univ.filter fun x => C.deg x = j)
    (by simp) f]

def ext0 (C : F2Complex) (j : ℤ) : ({x : C.ι // C.deg x = j} → ZMod 2) →ₗ[ZMod 2] (C.ι → ZMod 2) where
  toFun u x := if h : C.deg x = j then u ⟨x, h⟩ else 0
  map_add' u v := by
    funext x
    by_cases h : C.deg x = j <;> simp [h]
  map_smul' c u := by
    funext x
    by_cases h : C.deg x = j <;> simp [h]

lemma ext0_apply_q (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (q : {x : C.ι // C.deg x = j}) :
    ext0 C j u q.1 = u q := by
  simp [ext0, q.2]

lemma ext0_ne (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (x : C.ι) (hx : C.deg x ≠ j) :
    ext0 C j u x = 0 := by
  simp [ext0, hx]

lemma ext0_inj (j : ℤ) : Function.Injective (ext0 C j) := by
  intro u v h
  funext q
  rw [← ext0_apply_q j u q, ← ext0_apply_q j v q, h]

lemma ext0_toQ (a : C.ι → ZMod 2) (ha : a ∈ C.degSubmodule 0) :
    ext0 C 0 (fun q => a q.1) = a := by
  funext x
  by_cases hx : C.deg x = 0
  · simp [ext0, hx]
  · simp only [ext0, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hx]
    exact (ha x hx).symm

lemma ext0_mem (u : {x : C.ι // C.deg x = 0} → ZMod 2) : ext0 C 0 u ∈ C.degSubmodule 0 :=
  fun x hx => ext0_ne 0 u x hx

def A0 (C : F2Complex) : Matrix {x : C.ι // C.deg x = -1} {x : C.ι // C.deg x = 0} (ZMod 2) :=
  fun v q => C.bd v.1 q.1

lemma cobd_ext0 (hC : C.IsChainComplex) (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (z : C.ι) :
    C.cobdMap (ext0 C j u) z = if h : j + 1 = C.deg z then
      ∑ q : {x : C.ι // C.deg x = j}, C.bd q.1 z * u q else 0 := by
  have h1 : C.cobdMap (ext0 C j u) z = ∑ x, ext0 C j u x * C.bd x z := by
    simp [cobdMap, Matrix.vecMul, dotProduct]
  rw [h1, sum_degj j _ (fun x hx => by rw [ext0_ne j u x hx, zero_mul])]
  simp only [ext0_apply_q]
  split_ifs with h
  · refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  · refine Finset.sum_eq_zero (fun q _ => ?_)
    have : C.bd q.1 z = 0 := by
      by_contra hne
      have := hC.1 q.1 z hne
      rw [q.2] at this
      exact h this
    rw [this, mul_zero]

lemma coboundaries_eq (hC : C.IsChainComplex) :
    C.coboundaries 0 = (LinearMap.range (Matrix.mulVecLin (A0 C)ᵀ)).map (ext0 C 0) := by
  ext a
  constructor
  · intro ha
    have ha0 := (Submodule.mem_inf.mp ha).1
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp ha).2
    refine ⟨fun q => a q.1, ⟨fun v => w v.1, ?_⟩, ext0_toQ a ha0⟩
    funext q
    have h := congrFun hw q.1
    have h1 : C.cobdMap w q.1 = ∑ x, w x * C.bd x q.1 := by
      simp [cobdMap, Matrix.vecMul, dotProduct]
    rw [h1, sum_degj (-1) _ (fun x hx => by
      have : C.bd x q.1 = 0 := by
        by_contra hne
        have := hC.1 x q.1 hne
        rw [q.2] at this
        exact hx (by omega)
      rw [this, mul_zero])] at h
    rw [← h]
    simp only [A0, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  · rintro ⟨u, ⟨w, rfl⟩, rfl⟩
    refine Submodule.mem_inf.mpr ⟨ext0_mem _, LinearMap.mem_range.mpr ⟨ext0 C (-1) w, ?_⟩⟩
    funext z
    rw [cobd_ext0 hC (-1) w z]
    split_ifs with h
    · have hz : C.deg z = 0 := by omega
      rw [show z = (⟨z, hz⟩ : {x : C.ι // C.deg x = 0}).1 from rfl, ext0_apply_q]
      simp only [A0, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      try (refine Finset.sum_congr rfl (fun v _ => ?_); ring)
    · have hz : C.deg z ≠ 0 := by omega
      rw [ext0_ne 0 _ z hz]


lemma toQ_ext0 (u : {x : C.ι // C.deg x = 0} → ZMod 2) : C.toQ (ext0 C 0 u) = u := by
  funext q
  exact ext0_apply_q 0 u q


lemma sgn2_add (s t : ZMod 2) : sgn2 (s + t) = sgn2 s * sgn2 t := by
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp [sgn2] <;> decide

lemma pair_add_left (a b z : C.ι → ZMod 2) : C.pair (a + b) z = C.pair a z + C.pair b z := by
  simp [pair, add_mul, Finset.sum_add_distrib]

lemma pair_add_right (a b z : C.ι → ZMod 2) : C.pair z (a + b) = C.pair z a + C.pair z b := by
  simp [pair, mul_add, Finset.sum_add_distrib]

lemma pair_sum_smul_left {k : ℕ} (c : Fin k → ZMod 2) (x : Fin k → C.ι → ZMod 2)
    (z : C.ι → ZMod 2) : C.pair (∑ α, c α • x α) z = ∑ α, c α * C.pair (x α) z := by
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun e _ => ?_))
  ring

lemma pair_sum_smul_right {k : ℕ} (c : Fin k → ZMod 2) (x : Fin k → C.ι → ZMod 2)
    (z : C.ι → ZMod 2) : C.pair z (∑ α, c α • x α) = ∑ α, c α * C.pair z (x α) := by
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun e _ => ?_))
  ring

/-- `⟨b, ∂u⟩ = ⟨d b, u⟩`. -/
lemma pair_bd (b u : C.ι → ZMod 2) : C.pair b (C.bd *ᵥ u) = C.pair (C.cobdMap b) u := by
  simp only [pair, cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
  ring

lemma pair_cobd_cycle (b z : C.ι → ZMod 2) (hb : b ∈ C.coboundaries 0) (hz : z ∈ C.cycles 0) :
    C.pair b z = 0 := by
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hb).2
  have hz2 : C.bdMap z = 0 := (Submodule.mem_inf.mp hz).2
  have h := pair_bd v z
  have e1 : C.bd *ᵥ z = 0 := hz2
  rw [e1] at h
  have e2 : C.pair v 0 = 0 := by simp [pair]
  rw [e2] at h
  rw [← h]

lemma cocycle_decomp (LB : LogicalBasis C) (c : C.ι → ZMod 2) (hc : c ∈ C.cocycles 0) :
    c - ∑ β, C.pair c (LB.zrep β) • LB.xrep β ∈ C.coboundaries 0 := by
  have hc' : c ∈ C.coboundaries 0 ⊔ Submodule.span (ZMod 2) (Set.range LB.xrep) := by
    rw [LB.x_span]
    exact hc
  obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp hc'
  obtain ⟨cc, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hw
  have hcoef : ∀ β, C.pair (b + ∑ α, cc α • LB.xrep α) (LB.zrep β) = cc β := by
    intro β
    rw [pair_add_left, pair_cobd_cycle b _ hb (LB.zrep_mem β), zero_add, pair_sum_smul_left]
    simp only [LB.dual]
    simp
  simp only [hcoef]
  rw [add_sub_cancel_right]
  exact hb


/-! ### The joint code space of two codes -/

variable {D : F2Complex}

lemma dot_inl {A B : Type} [Fintype A] [Fintype B] (u : A → ZMod 2) (y : A ⊕ B → ZMod 2) :
    dot (Sum.elim u 0) y = dot u (fun a => y (Sum.inl a)) := by
  simp [dot, Fintype.sum_sum_type]

lemma dot_inr {A B : Type} [Fintype A] [Fintype B] (u : B → ZMod 2) (y : A ⊕ B → ZMod 2) :
    dot (Sum.elim 0 u) y = dot u (fun b => y (Sum.inr b)) := by
  simp [dot, Fintype.sum_sum_type]

lemma mem_pair_iff (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (Ψ : State (C.Qubit ⊕ D.Qubit)) :
    Ψ ∈ pairCodeSpace C D ↔
      (∀ y, Ψ y ≠ 0 → C.ofQ (fun e => y (Sum.inl e)) ∈ C.cocycles 0 ∧
        D.ofQ (fun e => y (Sum.inr e)) ∈ D.cocycles 0) ∧
      (∀ v, C.deg v = -1 → ∀ y, Ψ (y + Sum.elim (C.toQ (C.cobdMap (C.basisVec v)))
        (0 : D.Qubit → ZMod 2)) = Ψ y) ∧
      (∀ v, D.deg v = -1 → ∀ y, Ψ (y + Sum.elim (0 : C.Qubit → ZMod 2)
        (D.toQ (D.cobdMap (D.basisVec v)))) = Ψ y) := by
  rw [pairCodeSpace, mem_codeSpaceOf]
  constructor
  · rintro ⟨hZ, hX⟩
    refine ⟨fun y hy => ⟨?_, ?_⟩, fun v hv y => ?_, fun v hv y => ?_⟩
    · rw [mem_cocycles_iff hC]
      intro p hp
      have h1 := congrFun (hZ _ (Or.inl ⟨_, ⟨p, hp, rfl⟩, rfl⟩)) y
      rw [zOp_mulVec, dot_inl, dot_zcheck] at h1
      exact sgn2_eq_one (mul_right_cancel₀ hy (h1.trans (one_mul _).symm))
    · rw [mem_cocycles_iff hD]
      intro p hp
      have h1 := congrFun (hZ _ (Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩)) y
      rw [zOp_mulVec, dot_inr, dot_zcheck] at h1
      exact sgn2_eq_one (mul_right_cancel₀ hy (h1.trans (one_mul _).symm))
    · have h1 := congrFun (hX _ (Or.inl ⟨_, ⟨v, hv, rfl⟩, rfl⟩)) y
      rw [xOp_mulVec] at h1
      exact h1
    · have h1 := congrFun (hX _ (Or.inr ⟨_, ⟨v, hv, rfl⟩, rfl⟩)) y
      rw [xOp_mulVec] at h1
      exact h1
  · rintro ⟨hZ, hXC, hXD⟩
    refine ⟨fun z hz => ?_, fun x hx => ?_⟩
    · funext y
      rw [zOp_mulVec]
      by_cases hy : Ψ y = 0
      · rw [hy, mul_zero]
      · rcases hz with ⟨u, ⟨p, hp, rfl⟩, rfl⟩ | ⟨u, ⟨p, hp, rfl⟩, rfl⟩
        · rw [dot_inl, dot_zcheck, (mem_cocycles_iff hC _).mp (hZ y hy).1 p hp]
          simp [sgn2]
        · rw [dot_inr, dot_zcheck, (mem_cocycles_iff hD _).mp (hZ y hy).2 p hp]
          simp [sgn2]
    · funext y
      rw [xOp_mulVec]
      rcases hx with ⟨u, ⟨v, hv, rfl⟩, rfl⟩ | ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      · exact hXC v hv y
      · exact hXD v hv y

/-! ### Cycles of internal homs are chain maps -/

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

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

lemma ihom_cycle (X Y : F2Complex) (f : (ihom X Y).ι → ZMod 2)
    (hf : f ∈ (ihom X Y).cycles 0) : Y.bd * toMap f = toMap f * X.bd := by
  ext y x
  have h := congrFun (hf.2 : (ihom X Y).bdMap f = 0) (x, y)
  simp only [bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h
  change ∑ p : X.ι × Y.ι, (ihom X Y).bd ((x, y) : X.ι × Y.ι) p * f p = 0 at h
  simp only [ihom_bd_apply', add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type] at h
  have e1 : ∑ p1 : X.ι, ∑ p2 : Y.ι, (if x = p1 then Y.bd y p2 else 0) * f (p1, p2) =
      ∑ m, Y.bd y m * f (x, m) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero (fun m _ => by simp [Ne.symm hb])
    · simp
  have e2 : ∑ p1 : X.ι, ∑ p2 : Y.ι, (if y = p2 then X.bd p1 x else 0) * f (p1, p2) =
      ∑ m, X.bd m x * f (m, y) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [e1, e2] at h
  simp only [Matrix.mul_apply, toMap]
  have h2 : ∑ m, Y.bd y m * f (x, m) = ∑ m, X.bd m x * f (m, y) := by
    have h3 := congrArg (· + ∑ m, X.bd m x * f (m, y)) h
    simp only [zero_add] at h3
    rw [add_assoc, zmod2_add_self, add_zero] at h3
    exact h3
  rw [h2]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring


/-! ### The logical `CZ` -/

lemma phaseOp_mulVec' {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (P : Cfg Q → ZMod 2)
    (ψ : State Q) (y : Cfg Q) :
    @Matrix.mulVec (Cfg Q) (Cfg Q) ℂ _ inst (phaseOp P) ψ y = sgn2 (P y) * ψ y := by
  simp only [Matrix.mulVec, dotProduct, phaseOp, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single y]
  · rw [if_pos rfl]
  · intro t _ ht
    rw [if_neg (Ne.symm ht), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The matrix of a chain of `[C^•, D_•]` (with `C`-indices). -/
def Fm (φ : (chainMapComplex C D).ι → ZMod 2) : Matrix D.ι C.ι (ZMod 2) := fun y x => φ (x, y)

lemma applyMap_eq (φ : (chainMapComplex C D).ι → ZMod 2) (a : C.ι → ZMod 2) :
    applyMap φ a = Fm φ *ᵥ a := rfl

lemma Fm_cm (φ : (chainMapComplex C D).ι → ZMod 2) (hφ : φ ∈ (chainMapComplex C D).cycles 0) :
    D.bd * Fm φ = Fm φ * C.bdᵀ := ihom_cycle C.dual D φ hφ

/-- The bilinear form `B(a, b) = ⟨b, φ(a)⟩`. -/
def Bf (φ : (chainMapComplex C D).ι → ZMod 2) (a : C.ι → ZMod 2) (b : D.ι → ZMod 2) : ZMod 2 :=
  D.pair b (applyMap φ a)

lemma Bf_add_left (φ : (chainMapComplex C D).ι → ZMod 2) (a a' : C.ι → ZMod 2) (b : D.ι → ZMod 2) :
    Bf φ (a + a') b = Bf φ a b + Bf φ a' b := by
  simp only [Bf, applyMap_eq]
  rw [Matrix.mulVec_add, pair_add_right]

lemma Bf_add_right (φ : (chainMapComplex C D).ι → ZMod 2) (a : C.ι → ZMod 2) (b b' : D.ι → ZMod 2) :
    Bf φ a (b + b') = Bf φ a b + Bf φ a b' := by
  simp only [Bf, pair_add_left]

lemma pair_zero_left (u : C.ι → ZMod 2) : C.pair 0 u = 0 := by simp [pair]

lemma Bf_cobd_left (φ : (chainMapComplex C D).ι → ZMod 2) (hφ : φ ∈ (chainMapComplex C D).cycles 0)
    (w : C.ι → ZMod 2) (b : D.ι → ZMod 2) (hb : b ∈ D.cocycles 0) :
    Bf φ (C.cobdMap w) b = 0 := by
  have hcm := Fm_cm φ hφ
  have hb1 : D.cobdMap b = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hb).2
  have e : applyMap φ (C.cobdMap w) = D.bd *ᵥ (Fm φ *ᵥ w) := by
    rw [applyMap_eq]
    show Fm φ *ᵥ (C.bdᵀ *ᵥ w) = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcm]
  rw [Bf, e, pair_bd, hb1, pair_zero_left]

lemma Bf_cobd_right (φ : (chainMapComplex C D).ι → ZMod 2) (hφ : φ ∈ (chainMapComplex C D).cycles 0)
    (a : C.ι → ZMod 2) (ha : a ∈ C.cocycles 0) (w : D.ι → ZMod 2) :
    Bf φ a (D.cobdMap w) = 0 := by
  have hcm := Fm_cm φ hφ
  have ha1 : C.cobdMap a = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp ha).2
  have e : D.bd *ᵥ applyMap φ a = 0 := by
    rw [applyMap_eq, Matrix.mulVec_mulVec, hcm, ← Matrix.mulVec_mulVec]
    have : C.bdᵀ *ᵥ a = 0 := ha1
    rw [this, Matrix.mulVec_zero]
  rw [Bf, ← pair_bd, e]
  simp [pair]

lemma czPhase_eq (φ : (chainMapComplex C D).ι → ZMod 2) (y : C.Qubit ⊕ D.Qubit → ZMod 2) :
    (∑ e : C.Qubit, ∑ e' : D.Qubit, φ (e.1, e'.1) * y (Sum.inl e) * y (Sum.inr e')) =
      Bf φ (C.ofQ fun e => y (Sum.inl e)) (D.ofQ fun e => y (Sum.inr e)) := by
  have h1 : Bf φ (C.ofQ fun e => y (Sum.inl e)) (D.ofQ fun e => y (Sum.inr e)) =
      ∑ x : D.ι, D.ofQ (fun e => y (Sum.inr e)) x *
        ∑ z : C.ι, φ (z, x) * C.ofQ (fun e => y (Sum.inl e)) z := by
    simp only [Bf, pair, applyMap_eq, Fm, Matrix.mulVec, dotProduct]
  rw [h1, sum_deg0 _ (fun x hx => by rw [ofQ_ne _ x hx, zero_mul])]
  simp only [ofQ_apply_q]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  rw [Finset.mul_sum, sum_deg0 _ (fun x hx => by rw [ofQ_ne _ x hx, mul_zero, mul_zero])]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [ofQ_apply_q]
  ring

lemma Bf_logical (φ : (chainMapComplex C D).ι → ZMod 2) (LC : LogicalBasis C) (LD : LogicalBasis D)
    (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2) :
    Bf φ (∑ α, sC α • LC.xrep α) (∑ β, sD β • LD.xrep β) =
      ∑ α, ∑ β, logCZ LC LD φ β α * sC α * sD β := by
  rw [Bf, applyMap_eq, Matrix.mulVec_sum, pair_sum_smul_left]
  simp only [Matrix.mulVec_smul, pair_sum_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
  simp only [logCZ, applyMap_eq]
  ring

lemma xsum_mem (LB : LogicalBasis C) (s : Fin LB.k → ZMod 2) :
    ∑ α, s α • LB.xrep α ∈ C.cocycles 0 :=
  Submodule.sum_mem _ (fun α _ => Submodule.smul_mem _ _ (LB.xrep_mem α))

lemma partA (hC : C.IsChainComplex) (hD : D.IsChainComplex) (LC : LogicalBasis C)
    (LD : LogicalBasis D) (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : φ ∈ (chainMapComplex C D).cycles 0) :
    Preserves (czGate C D φ) (pairCodeSpace C D) ∧
      ∀ (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2),
        czGate C D φ *ᵥ pairLogState LC LD sC sD =
          sgn2 (∑ α, ∑ β, logCZ LC LD φ β α * sC α * sD β) • pairLogState LC LD sC sD := by
  refine ⟨fun Ψ hΨ => ?_, fun sC sD => ?_⟩
  · rw [mem_pair_iff hC hD] at hΨ ⊢
    obtain ⟨hZ, hXC, hXD⟩ := hΨ
    refine ⟨fun y hy => ?_, fun v hv y => ?_, fun v hv y => ?_⟩
    · apply hZ y
      intro h
      apply hy
      unfold czGate
      rw [phaseOp_mulVec', h, mul_zero]
    · unfold czGate
      rw [phaseOp_mulVec', phaseOp_mulVec', hXC v hv y]
      by_cases hy : Ψ y = 0
      · rw [hy, mul_zero, mul_zero]
      · congr 2
        rw [czPhase_eq, czPhase_eq]
        have e1 : (C.ofQ fun e => (y + Sum.elim (C.toQ (C.cobdMap (C.basisVec v)))
            (0 : D.Qubit → ZMod 2)) (Sum.inl e)) =
            C.ofQ (fun e => y (Sum.inl e)) + C.cobdMap (C.basisVec v) := by
          have h := ofQ_add (fun e => y (Sum.inl e)) (C.toQ (C.cobdMap (C.basisVec v)))
          rw [ofQ_toQ _ (cobd_basis_deg hC v hv)] at h
          rw [← h]
          congr 1
        have e2 : (D.ofQ fun e => (y + Sum.elim (C.toQ (C.cobdMap (C.basisVec v)))
            (0 : D.Qubit → ZMod 2)) (Sum.inr e)) = D.ofQ (fun e => y (Sum.inr e)) := by
          congr 1
          funext e
          simp
        rw [e1, e2, Bf_add_left, Bf_cobd_left φ hφ _ _ (hZ y hy).2, add_zero]
    · unfold czGate
      rw [phaseOp_mulVec', phaseOp_mulVec', hXD v hv y]
      by_cases hy : Ψ y = 0
      · rw [hy, mul_zero, mul_zero]
      · congr 2
        rw [czPhase_eq, czPhase_eq]
        have e1 : (D.ofQ fun e => (y + Sum.elim (0 : C.Qubit → ZMod 2)
            (D.toQ (D.cobdMap (D.basisVec v)))) (Sum.inr e)) =
            D.ofQ (fun e => y (Sum.inr e)) + D.cobdMap (D.basisVec v) := by
          have h := ofQ_add (fun e => y (Sum.inr e)) (D.toQ (D.cobdMap (D.basisVec v)))
          rw [ofQ_toQ _ (cobd_basis_deg hD v hv)] at h
          rw [← h]
          congr 1
        have e2 : (C.ofQ fun e => (y + Sum.elim (0 : C.Qubit → ZMod 2)
            (D.toQ (D.cobdMap (D.basisVec v)))) (Sum.inl e)) = C.ofQ (fun e => y (Sum.inl e)) := by
          congr 1
          funext e
          simp
        rw [e1, e2, Bf_add_right, Bf_cobd_right φ hφ _ (hZ y hy).1, add_zero]
  · funext y
    unfold czGate
    rw [phaseOp_mulVec', Pi.smul_apply, smul_eq_mul]
    by_cases hy : pairLogState LC LD sC sD y = 0
    · rw [hy, mul_zero, mul_zero]
    · congr 1
      congr 1
      rw [czPhase_eq]
      simp only [pairLogState, tensorState, logState] at hy
      have hyC : C.ofQ (fun e => y (Sum.inl e)) - ∑ α, sC α • LC.xrep α ∈ C.coboundaries 0 := by
        by_contra h
        apply hy
        rw [if_neg h, zero_mul]
      have hyD : D.ofQ (fun e => y (Sum.inr e)) - ∑ β, sD β • LD.xrep β ∈ D.coboundaries 0 := by
        by_contra h
        apply hy
        rw [if_neg h, mul_zero]
      obtain ⟨wC, hwC⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hyC).2
      obtain ⟨wD, hwD⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hyD).2
      have eC : C.ofQ (fun e => y (Sum.inl e)) = ∑ α, sC α • LC.xrep α + C.cobdMap wC := by
        rw [hwC]; abel
      have eD : D.ofQ (fun e => y (Sum.inr e)) = ∑ β, sD β • LD.xrep β + D.cobdMap wD := by
        rw [hwD]; abel
      have hcD : ∑ β, sD β • LD.xrep β + D.cobdMap wD ∈ D.cocycles 0 := by
        rw [← eD]
        exact cob_le_coc hD hyD |> fun h => by
          have := Submodule.add_mem _ h (xsum_mem LD sD)
          simpa using this
      rw [eC, eD, Bf_add_left, Bf_cobd_left φ hφ _ _ hcD, add_zero, Bf_add_right,
        Bf_cobd_right φ hφ _ (xsum_mem LC sC), add_zero, Bf_logical]


/-! ### The logical `CNOT` -/

/-- The matrix of a chain of `[C^•, D^•]`. -/
def Gm (ψ : (ihom C.dual D.dual).ι → ZMod 2) : Matrix D.ι C.ι (ZMod 2) := fun y x => ψ (x, y)

lemma Gm_cm (ψ : (ihom C.dual D.dual).ι → ZMod 2) (hψ : ψ ∈ (ihom C.dual D.dual).cycles 0) :
    D.bdᵀ * Gm ψ = Gm ψ * C.bdᵀ := ihom_cycle C.dual D.dual ψ hψ

lemma Gm_deg (ψ : (ihom C.dual D.dual).ι → ZMod 2) (hψ : ψ ∈ (ihom C.dual D.dual).cycles 0)
    (a : C.ι → ZMod 2) (ha : a ∈ C.degSubmodule 0) : Gm ψ *ᵥ a ∈ D.degSubmodule 0 := by
  intro y hy
  simp only [Gm, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases hx : C.deg x = 0
  · have : ψ (x, y) = 0 := by
      apply hψ.1 (x, y)
      show -D.deg y - -C.deg x ≠ 0
      omega
    rw [this, zero_mul]
  · rw [ha x hx, mul_zero]

lemma Gm_cobd (ψ : (ihom C.dual D.dual).ι → ZMod 2) (hψ : ψ ∈ (ihom C.dual D.dual).cycles 0)
    (w : C.ι → ZMod 2) : Gm ψ *ᵥ C.cobdMap w = D.cobdMap (Gm ψ *ᵥ w) := by
  show Gm ψ *ᵥ (C.bdᵀ *ᵥ w) = D.bdᵀ *ᵥ (Gm ψ *ᵥ w)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Gm_cm ψ hψ]

lemma Gm_cocycle (ψ : (ihom C.dual D.dual).ι → ZMod 2) (hψ : ψ ∈ (ihom C.dual D.dual).cycles 0)
    (a : C.ι → ZMod 2) (ha : a ∈ C.cocycles 0) : Gm ψ *ᵥ a ∈ D.cocycles 0 := by
  have ha1 : C.cobdMap a = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp ha).2
  refine Submodule.mem_inf.mpr ⟨Gm_deg ψ hψ a (Submodule.mem_inf.mp ha).1, LinearMap.mem_ker.mpr ?_⟩
  rw [← Gm_cobd ψ hψ, ha1, Matrix.mulVec_zero]

lemma Gm_cob (ψ : (ihom C.dual D.dual).ι → ZMod 2) (hψ : ψ ∈ (ihom C.dual D.dual).cycles 0)
    (c : C.ι → ZMod 2) (hc : c ∈ C.coboundaries 0) : Gm ψ *ᵥ c ∈ D.coboundaries 0 := by
  obtain ⟨hc0, hc1⟩ := Submodule.mem_inf.mp hc
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hc1
  refine Submodule.mem_inf.mpr ⟨Gm_deg ψ hψ _ hc0, ?_⟩
  rw [Gm_cobd ψ hψ]
  exact LinearMap.mem_range_self _ _

lemma cnotImage_eq (ψ : (ihom C.dual D.dual).ι → ZMod 2) (yC : C.Qubit → ZMod 2) :
    cnotImage C D ψ yC = D.toQ (Gm ψ *ᵥ C.ofQ yC) := by
  funext e'
  simp only [cnotImage, toQ, Gm, Matrix.mulVec, dotProduct]
  rw [sum_deg0 _ (fun x hx => by rw [ofQ_ne _ x hx, mul_zero])]
  simp only [ofQ_apply_q]

lemma ofQ_cnotImage (ψ : (ihom C.dual D.dual).ι → ZMod 2) (hψ : ψ ∈ (ihom C.dual D.dual).cycles 0)
    (yC : C.Qubit → ZMod 2) : D.ofQ (cnotImage C D ψ yC) = Gm ψ *ᵥ C.ofQ yC := by
  rw [cnotImage_eq, ofQ_toQ _ (Gm_deg ψ hψ _ (ofQ_mem_deg yC))]

/-- The permutation of configurations implemented by `U_CNOT`. -/
def Lmap (ψ : (ihom C.dual D.dual).ι → ZMod 2) (y : C.Qubit ⊕ D.Qubit → ZMod 2) :
    C.Qubit ⊕ D.Qubit → ZMod 2 :=
  y + Sum.elim (0 : C.Qubit → ZMod 2) (cnotImage C D ψ fun e => y (Sum.inl e))

lemma cnotGate_mulVec' (inst : Fintype (Cfg (C.Qubit ⊕ D.Qubit)))
    (ψ : (ihom C.dual D.dual).ι → ZMod 2) (Ψ : State (C.Qubit ⊕ D.Qubit))
    (y : C.Qubit ⊕ D.Qubit → ZMod 2) :
    @Matrix.mulVec _ _ ℂ _ inst (cnotGate C D ψ) Ψ y = Ψ (Lmap ψ y) := by
  simp only [Matrix.mulVec, dotProduct, cnotGate, Matrix.of_apply]
  have hL1 : (fun e => Lmap ψ y (Sum.inl e)) = fun e => y (Sum.inl e) := by
    funext e
    simp [Lmap]
  have hcond : (fun e => y (Sum.inl e)) = (fun e => Lmap ψ y (Sum.inl e)) ∧
      (fun e' => y (Sum.inr e')) = (fun e' => Lmap ψ y (Sum.inr e')) +
        cnotImage C D ψ (fun e => Lmap ψ y (Sum.inl e)) := by
    refine ⟨hL1.symm, ?_⟩
    rw [hL1]
    funext e'
    simp only [Lmap, Pi.add_apply, Sum.elim_inr]
    rw [add_assoc, zmod2_add_self, add_zero]
  rw [Finset.sum_eq_single (Lmap ψ y)]
  · rw [if_pos hcond, one_mul]
  · intro t _ ht
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    apply ht
    funext p
    rcases p with e | e'
    · have := congrFun h1 e
      simp only [Lmap, Pi.add_apply, Sum.elim_inl, Pi.zero_apply, add_zero]
      exact this.symm
    · have := congrFun h2 e'
      simp only [Pi.add_apply] at this
      simp only [Lmap, Pi.add_apply, Sum.elim_inr]
      rw [this, ← h1, add_assoc, zmod2_add_self, add_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma zmod2_neg_fun {ι : Type} (u : ι → ZMod 2) : -u = u := by
  funext x
  simp only [Pi.neg_apply]
  rcases zmod2_cases (u x) with h | h <;> rw [h] <;> decide

/-- Coboundary shifts on the `D` side. -/
lemma shift_cob_D (hC : C.IsChainComplex) (hD : D.IsChainComplex) (Ψ : State (C.Qubit ⊕ D.Qubit))
    (hΨ : Ψ ∈ pairCodeSpace C D) (c : D.ι → ZMod 2) (hc : c ∈ D.coboundaries 0)
    (y : C.Qubit ⊕ D.Qubit → ZMod 2) :
    Ψ (y + Sum.elim (0 : C.Qubit → ZMod 2) (D.toQ c)) = Ψ y := by
  obtain ⟨_, _, hX⟩ := (mem_pair_iff hC hD Ψ).mp hΨ
  rw [coboundaries_eq hD] at hc
  obtain ⟨u, ⟨w, rfl⟩, rfl⟩ := hc
  have hu : D.toQ (ext0 D 0 (Matrix.mulVecLin (A0 D)ᵀ w)) =
      ∑ v, w v • D.toQ (D.cobdMap (D.basisVec v.1)) := by
    rw [toQ_ext0]
    funext q
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, A0,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toQ, cobd_basisVec]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  rw [hu]
  have hsplit : ∀ (s : Finset {x : D.ι // D.deg x = -1}) (y : C.Qubit ⊕ D.Qubit → ZMod 2),
      Ψ (y + Sum.elim (0 : C.Qubit → ZMod 2) (∑ v ∈ s, w v • D.toQ (D.cobdMap (D.basisVec v.1)))) =
        Ψ y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y
      have : Sum.elim (0 : C.Qubit → ZMod 2) (∑ v ∈ (∅ : Finset {x : D.ι // D.deg x = -1}),
          w v • D.toQ (D.cobdMap (D.basisVec v.1))) = 0 := by
        funext p
        rcases p with e | e <;> simp
      rw [this, add_zero]
    | insert a s ha ih =>
      intro y
      rw [Finset.sum_insert ha]
      have : Sum.elim (0 : C.Qubit → ZMod 2) (w a • D.toQ (D.cobdMap (D.basisVec a.1)) +
          ∑ v ∈ s, w v • D.toQ (D.cobdMap (D.basisVec v.1))) =
          Sum.elim (0 : C.Qubit → ZMod 2) (w a • D.toQ (D.cobdMap (D.basisVec a.1))) +
          Sum.elim (0 : C.Qubit → ZMod 2) (∑ v ∈ s, w v • D.toQ (D.cobdMap (D.basisVec v.1))) := by
        funext p
        rcases p with e | e <;> simp
      rw [this, ← add_assoc, ih]
      rcases zmod2_cases (w a) with h | h
      · rw [h, zero_smul]
        have : Sum.elim (0 : C.Qubit → ZMod 2) (0 : D.Qubit → ZMod 2) = 0 := by
          funext p
          rcases p with e | e <;> simp
        rw [this, add_zero]
      · rw [h, one_smul]
        exact hX a.1 a.2 y
  exact hsplit Finset.univ y

lemma partB (hC : C.IsChainComplex) (hD : D.IsChainComplex) (LC : LogicalBasis C)
    (LD : LogicalBasis D) (ψ : (ihom C.dual D.dual).ι → ZMod 2)
    (hψ : ψ ∈ (ihom C.dual D.dual).cycles 0) :
    Preserves (cnotGate C D ψ) (pairCodeSpace C D) ∧
      ∀ (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2),
        cnotGate C D ψ *ᵥ pairLogState LC LD sC sD =
          pairLogState LC LD sC (sD + fun β => ∑ α, logCNOT LC LD ψ β α * sC α) := by
  have hLC : ∀ y : C.Qubit ⊕ D.Qubit → ZMod 2,
      (fun e => Lmap ψ y (Sum.inl e)) = fun e => y (Sum.inl e) := by
    intro y
    funext e
    simp [Lmap]
  have hLD : ∀ y : C.Qubit ⊕ D.Qubit → ZMod 2,
      (fun e => Lmap ψ y (Sum.inr e)) =
        (fun e => y (Sum.inr e)) + cnotImage C D ψ (fun e => y (Sum.inl e)) := by
    intro y
    funext e
    simp [Lmap]
  refine ⟨fun Ψ hΨ => ?_, fun sC sD => ?_⟩
  · have hΨ' := hΨ
    rw [mem_pair_iff hC hD] at hΨ ⊢
    obtain ⟨hZ, hXC, hXD⟩ := hΨ
    refine ⟨fun y hy => ?_, fun v hv y => ?_, fun v hv y => ?_⟩
    · rw [cnotGate_mulVec'] at hy
      obtain ⟨h1, h2⟩ := hZ _ hy
      rw [hLC] at h1
      refine ⟨h1, ?_⟩
      rw [hLD, ofQ_add, ofQ_cnotImage ψ hψ] at h2
      have h3 := Gm_cocycle ψ hψ _ h1
      have h4 := Submodule.sub_mem _ h2 h3
      simpa using h4
    · rw [cnotGate_mulVec', cnotGate_mulVec']
      have e : Lmap ψ (y + Sum.elim (C.toQ (C.cobdMap (C.basisVec v))) (0 : D.Qubit → ZMod 2)) =
          (Lmap ψ y + Sum.elim (C.toQ (C.cobdMap (C.basisVec v))) (0 : D.Qubit → ZMod 2)) +
            Sum.elim (0 : C.Qubit → ZMod 2) (D.toQ (Gm ψ *ᵥ C.cobdMap (C.basisVec v))) := by
        funext p
        rcases p with e | e'
        · simp [Lmap]
        · simp only [Lmap, Pi.add_apply, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, add_zero]
          rw [cnotImage_eq, cnotImage_eq]
          have : C.ofQ (fun e => y (Sum.inl e) + C.toQ (C.cobdMap (C.basisVec v)) e) =
              C.ofQ (fun e => y (Sum.inl e)) + C.cobdMap (C.basisVec v) := by
            have h := ofQ_add (fun e => y (Sum.inl e)) (C.toQ (C.cobdMap (C.basisVec v)))
            rw [ofQ_toQ _ (cobd_basis_deg hC v hv)] at h
            rw [← h]
            rfl
          rw [this, Matrix.mulVec_add]
          simp only [toQ, Pi.add_apply]
          ring
      rw [e, shift_cob_D hC hD Ψ hΨ' _ (Gm_cob ψ hψ _ (xcheck_mem_cob hC v hv)), hXC v hv]
    · rw [cnotGate_mulVec', cnotGate_mulVec']
      have e : Lmap ψ (y + Sum.elim (0 : C.Qubit → ZMod 2) (D.toQ (D.cobdMap (D.basisVec v)))) =
          Lmap ψ y + Sum.elim (0 : C.Qubit → ZMod 2) (D.toQ (D.cobdMap (D.basisVec v))) := by
        funext p
        rcases p with e | e'
        · simp [Lmap]
        · simp only [Lmap, Pi.add_apply, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, add_zero]
          ring
      rw [e, hXD v hv]
  · funext y
    rw [cnotGate_mulVec']
    simp only [pairLogState, tensorState]
    rw [hLC, hLD]
    by_cases hyC : logState LC sC (fun e => y (Sum.inl e)) = 0
    · rw [hyC, zero_mul, zero_mul]
    · congr 1
      have hmem : C.ofQ (fun e => y (Sum.inl e)) - ∑ α, sC α • LC.xrep α ∈ C.coboundaries 0 := by
        by_contra h
        apply hyC
        simp only [logState, if_neg h]
      simp only [logState]
      set t : Fin LD.k → ZMod 2 := fun β => ∑ α, logCNOT LC LD ψ β α * sC α with htdef
      have hdiff : (D.ofQ ((fun e => y (Sum.inr e)) + cnotImage C D ψ (fun e => y (Sum.inl e))) -
            ∑ β, sD β • LD.xrep β) -
          (D.ofQ (fun e => y (Sum.inr e)) - ∑ β, (sD + t) β • LD.xrep β) ∈ D.coboundaries 0 := by
        rw [ofQ_add, ofQ_cnotImage ψ hψ]
        have e1 : (D.ofQ (fun e => y (Sum.inr e)) + Gm ψ *ᵥ C.ofQ (fun e => y (Sum.inl e)) -
              ∑ β, sD β • LD.xrep β) -
            (D.ofQ (fun e => y (Sum.inr e)) - ∑ β, (sD + t) β • LD.xrep β) =
            Gm ψ *ᵥ (C.ofQ (fun e => y (Sum.inl e)) - ∑ α, sC α • LC.xrep α) +
              ∑ α, sC α • (Gm ψ *ᵥ LC.xrep α -
                ∑ β, D.pair (Gm ψ *ᵥ LC.xrep α) (LD.zrep β) • LD.xrep β) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_sum]
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.mulVec_smul,
            smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
          have e2 : ∑ x, ∑ x_1, (sC x * D.pair (Gm ψ *ᵥ LC.xrep x) (LD.zrep x_1)) • LD.xrep x_1 =
              ∑ β, t β • LD.xrep β := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun β _ => ?_)
            rw [htdef]
            simp only [Finset.sum_smul, logCNOT, applyMap]
            refine Finset.sum_congr rfl (fun α _ => ?_)
            rw [mul_comm]
            rfl
          rw [e2]
          have hneg : ∀ u : D.ι → ZMod 2, -u = u := zmod2_neg_fun
          set A := D.ofQ (fun e => y (Sum.inr e)) with hA
          set G := Gm ψ *ᵥ C.ofQ (fun e => y (Sum.inl e)) with hG
          set S := ∑ β, sD β • LD.xrep β with hS
          set T := ∑ β, t β • LD.xrep β with hT
          set X := ∑ x, sC x • Gm ψ *ᵥ LC.xrep x with hX
          calc A + G - S - (A - (S + T)) = G + T := by abel
            _ = G + -T := by rw [hneg T]
            _ = G - X + (X - T) := by abel
        rw [e1]
        refine Submodule.add_mem _ (Gm_cob ψ hψ _ hmem) ?_
        refine Submodule.sum_mem _ (fun α _ => Submodule.smul_mem _ _ ?_)
        exact cocycle_decomp LD _ (Gm_cocycle ψ hψ _ (LC.xrep_mem α))
      by_cases h1 : D.ofQ ((fun e => y (Sum.inr e)) + cnotImage C D ψ (fun e => y (Sum.inl e))) -
          ∑ β, sD β • LD.xrep β ∈ D.coboundaries 0
      · have h2 : D.ofQ (fun e => y (Sum.inr e)) - ∑ β, (sD + t) β • LD.xrep β ∈
            D.coboundaries 0 := by
          have := Submodule.sub_mem _ h1 hdiff
          simpa using this
        rw [if_pos h1, if_pos h2]
      · have h2 : D.ofQ (fun e => y (Sum.inr e)) - ∑ β, (sD + t) β • LD.xrep β ∉
            D.coboundaries 0 := by
          intro h2
          apply h1
          have := Submodule.add_mem _ hdiff h2
          simpa using this
        rw [if_neg h1, if_neg h2]


/-! ### Greedy colouring of the interaction graph -/

lemma greedy_color {E : Type} [Fintype E] [DecidableEq E] (adj : E → E → Prop)
    (hirr : ∀ e, ¬ adj e e) (hsymm : ∀ e f, adj e f → adj f e) (Δ : ℕ)
    (hdeg : ∀ e, (Finset.univ.filter (adj e)).card ≤ Δ) :
    ∃ c : E → Fin (Δ + 1), ∀ e f, adj e f → c e ≠ c f := by
  have key : ∀ S : Finset E, ∃ c : E → Fin (Δ + 1), ∀ e ∈ S, ∀ f ∈ S, adj e f → c e ≠ c f := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun e he => absurd he (Finset.notMem_empty e)⟩
    | insert a S ha ih =>
      obtain ⟨c, hc⟩ := ih
      have hused : ((S.filter (adj a)).image c).card < Δ + 1 := by
        calc ((S.filter (adj a)).image c).card ≤ (S.filter (adj a)).card := Finset.card_image_le
          _ ≤ (Finset.univ.filter (adj a)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
          _ ≤ Δ := hdeg a
          _ < Δ + 1 := Nat.lt_succ_self _
      obtain ⟨k, hk⟩ : ∃ k : Fin (Δ + 1), k ∉ (S.filter (adj a)).image c := by
        by_contra h
        push_neg at h
        have h1 : (Finset.univ : Finset (Fin (Δ + 1))) ⊆ (S.filter (adj a)).image c :=
          fun k _ => h k
        have h2 := Finset.card_le_card h1
        rw [Finset.card_univ, Fintype.card_fin] at h2
        omega
      refine ⟨Function.update c a k, fun e he f hf hef => ?_⟩
      rw [Finset.mem_insert] at he hf
      by_cases hea : e = a
      · subst hea
        have hfe : f ≠ e := fun h => hirr e (h ▸ hef)
        have hfS : f ∈ S := hf.resolve_left hfe
        rw [Function.update_self, Function.update_of_ne hfe]
        intro h
        apply hk
        rw [h]
        exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hfS, hef⟩)
      · have heS : e ∈ S := he.resolve_left hea
        by_cases hfa : f = a
        · subst hfa
          rw [Function.update_self, Function.update_of_ne hea]
          intro h
          apply hk
          rw [← h]
          exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨heS, hsymm _ _ hef⟩)
        · have hfS : f ∈ S := hf.resolve_left hfa
          rw [Function.update_of_ne hea, Function.update_of_ne hfa]
          exact hc e heS f hfS hef
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨c, fun e f h => hc e (Finset.mem_univ _) f (Finset.mem_univ _) h⟩

/-- The edges of a (bipartite) interaction pattern. -/
abbrev Edge (C D : F2Complex) (M : C.Qubit → D.Qubit → ZMod 2) : Type :=
  {p : C.Qubit × D.Qubit // M p.1 p.2 ≠ 0}

/-- Two distinct edges sharing an endpoint. -/
def Conflict {M : C.Qubit → D.Qubit → ZMod 2} (p q : Edge C D M) : Prop :=
  p ≠ q ∧ (p.1.1 = q.1.1 ∨ p.1.2 = q.1.2)

lemma conflict_card (M : C.Qubit → D.Qubit → ZMod 2) (w : ℕ) (hM : MatSparse M w)
    (p : Edge C D M) :
    (Finset.univ.filter (Conflict p)).card ≤ 2 * (w - 1) := by
  set R := Finset.univ.filter (fun q : Edge C D M => q.1.1 = p.1.1) with hR
  set K := Finset.univ.filter (fun q : Edge C D M => q.1.2 = p.1.2) with hK
  have hRw : R.card ≤ w := by
    refine le_trans ?_ (hM.1 p.1.1)
    refine Finset.card_le_card_of_injOn (fun q => q.1.2) ?_ ?_
    · intro q hq
      simp only [hR, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [← hq]
      exact q.2
    · intro q hq q' hq' h
      simp only [hR, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq hq'
      exact Subtype.ext (Prod.ext (hq.trans hq'.symm) h)
  have hKw : K.card ≤ w := by
    refine le_trans ?_ (hM.2 p.1.2)
    refine Finset.card_le_card_of_injOn (fun q => q.1.1) ?_ ?_
    · intro q hq
      simp only [hK, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [← hq]
      exact q.2
    · intro q hq q' hq' h
      simp only [hK, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq hq'
      exact Subtype.ext (Prod.ext h (hq.trans hq'.symm))
  have hpR : p ∈ R := by simp [hR]
  have hpK : p ∈ K := by simp [hK]
  have hsub : Finset.univ.filter (Conflict p) ⊆ R.erase p ∪ K.erase p := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Conflict] at hq
    obtain ⟨hne, h | h⟩ := hq
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨Ne.symm hne, by simp [hR, h]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨Ne.symm hne, by simp [hK, h]⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (R.erase p) (K.erase p)
  rw [Finset.card_erase_of_mem hpR, Finset.card_erase_of_mem hpK] at h2
  omega

lemma exists_coloring (M : C.Qubit → D.Qubit → ZMod 2) (w : ℕ) (hM : MatSparse M w) :
    ∃ c : Edge C D M → Fin (2 * (w - 1) + 1), ∀ p q, Conflict p q → c p ≠ c q :=
  greedy_color Conflict (fun p h => h.1 rfl)
    (fun p q h => ⟨Ne.symm h.1, h.2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩)
    _ (conflict_card M w hM)


/-! ### Products of diagonal phase gates -/

lemma phaseOp_mul {Q : Type} [Fintype Q] (P R : Cfg Q → ZMod 2) :
    phaseOp P * phaseOp R = phaseOp (fun y => P y + R y) := by
  simp only [phaseOp, Matrix.diagonal_mul_diagonal, sgn2_add]

lemma phaseOp_zero {Q : Type} [Fintype Q] : phaseOp (fun _ : Cfg Q => (0 : ZMod 2)) = 1 := by
  simp only [phaseOp, sgn2, if_true]
  exact Matrix.diagonal_one

lemma list_prod_phaseOp {Q : Type} [Fintype Q] {α : Type} (l : List α) (P : α → Cfg Q → ZMod 2) :
    (l.map fun a => phaseOp (P a)).prod = phaseOp (fun y => (l.map fun a => P a y).sum) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil]; exact phaseOp_zero.symm
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih, phaseOp_mul]

/-- The `CZ` gate on an edge. -/
def czGateOf {M : C.Qubit → D.Qubit → ZMod 2} (p : Edge C D M) : Gate (C.Qubit ⊕ D.Qubit) :=
  ⟨{Sum.inl p.1.1, Sum.inr p.1.2}, czOp (Sum.inl p.1.1) (Sum.inr p.1.2)⟩

lemma disjoint_supp {M : C.Qubit → D.Qubit → ZMod 2} (p q : Edge C D M) (h1 : p.1.1 ≠ q.1.1)
    (h2 : p.1.2 ≠ q.1.2) :
    Disjoint ({Sum.inl p.1.1, Sum.inr p.1.2} : Finset (C.Qubit ⊕ D.Qubit))
      {Sum.inl q.1.1, Sum.inr q.1.2} := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with h | h
  · exact h1 (Sum.inl_injective h)
  · exact Sum.inl_ne_inr h
  · exact Sum.inr_ne_inl h
  · exact h2 (Sum.inr_injective h)

lemma class_pairwise {M : C.Qubit → D.Qubit → ZMod 2} {n : ℕ} (c : Edge C D M → Fin n)
    (hc : ∀ p q, Conflict p q → c p ≠ c q) (k : Fin n) (p q : Edge C D M)
    (hp : c p = k) (hq : c q = k) (hpq : p ≠ q) : p.1.1 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2 := by
  constructor
  · intro h
    exact hc p q ⟨hpq, Or.inl h⟩ (hp.trans hq.symm)
  · intro h
    exact hc p q ⟨hpq, Or.inr h⟩ (hp.trans hq.symm)

lemma sum_fin_list {n : ℕ} {β : Type} [AddCommMonoid β] (f : Fin n → β) :
    ((List.finRange n).map f).sum = ∑ k, f k := by
  rw [Fin.sum_univ_def]

/-- The phase of `U_CZ` as a sum over edges. -/
lemma czGate_eq_edges (φ : (chainMapComplex C D).ι → ZMod 2) :
    czGate C D φ = phaseOp (fun y => ∑ p : Edge C D (fun e e' => φ (e.1, e'.1)),
      y (Sum.inl p.1.1) * y (Sum.inr p.1.2)) := by
  unfold czGate
  congr 1
  funext y
  symm
  calc ∑ p : Edge C D (fun e e' => φ (e.1, e'.1)), y (Sum.inl p.1.1) * y (Sum.inr p.1.2)
      = ∑ q ∈ Finset.univ.filter (fun q : C.Qubit × D.Qubit => φ (q.1.1, q.2.1) ≠ 0),
          y (Sum.inl q.1) * y (Sum.inr q.2) :=
        (Finset.sum_subtype _ (by simp) (fun q : C.Qubit × D.Qubit =>
          y (Sum.inl q.1) * y (Sum.inr q.2))).symm
    _ = ∑ q : C.Qubit × D.Qubit, if φ (q.1.1, q.2.1) ≠ 0 then
          y (Sum.inl q.1) * y (Sum.inr q.2) else 0 := Finset.sum_filter _ _
    _ = ∑ q : C.Qubit × D.Qubit, φ (q.1.1, q.2.1) * y (Sum.inl q.1) * y (Sum.inr q.2) := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        by_cases h : φ (q.1.1, q.2.1) = 0
        · rw [if_neg (not_not.mpr h), h, zero_mul, zero_mul]
        · rw [if_pos h]
          rcases zmod2_cases (φ (q.1.1, q.2.1)) with h1 | h1
          · exact absurd h1 h
          · rw [h1, one_mul]
    _ = ∑ e : C.Qubit, ∑ e' : D.Qubit, φ (e.1, e'.1) * y (Sum.inl e) * y (Sum.inr e') :=
        Fintype.sum_prod_type _

lemma partC (φ : (chainMapComplex C D).ι → ZMod 2) (w : ℕ)
    (hw : MatSparse (fun (e : C.Qubit) (e' : D.Qubit) => φ (e.1, e'.1)) w) :
    HasDepthAtMost IsCZGate (2 * (w - 1) + 1) (czGate C D φ) := by
  obtain ⟨c, hc⟩ := exists_coloring (fun (e : C.Qubit) (e' : D.Qubit) => φ (e.1, e'.1)) w hw
  set L : Fin (2 * (w - 1) + 1) → List (Gate (C.Qubit ⊕ D.Qubit)) := fun k =>
    ((Finset.univ.filter fun p => c p = k).toList).map czGateOf with hLdef
  refine ⟨(List.finRange (2 * (w - 1) + 1)).map L, ?_, ?_, ?_⟩
  · intro Lk hLk
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hLk
    refine ⟨fun g hg => ?_, ?_⟩
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
      refine ⟨Sum.inl p.1.1, Sum.inr p.1.2, Sum.inl_ne_inr, ?_⟩
      unfold czGateOf
      congr 1
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
    · rw [hLdef, List.pairwise_map]
      refine List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _) (fun p hp q hq hpq => ?_)
      rw [Finset.mem_toList, Finset.mem_filter] at hp hq
      obtain ⟨h1, h2⟩ := class_pairwise c hc k p q hp.2 hq.2 hpq
      exact disjoint_supp p q h1 h2
  · simp
  · rw [czGate_eq_edges]
    unfold circuitOp
    have hlayer : ∀ k, layerOp (L k) = phaseOp (fun y => ∑ p ∈ Finset.univ.filter (fun p => c p = k),
        y (Sum.inl p.1.1) * y (Sum.inr p.1.2)) := by
      intro k
      unfold layerOp
      rw [hLdef]
      simp only [List.map_map]
      have : (Gate.op ∘ czGateOf) = fun p : Edge C D (fun e e' => φ (e.1, e'.1)) =>
          phaseOp (fun y : Cfg (C.Qubit ⊕ D.Qubit) => y (Sum.inl p.1.1) * y (Sum.inr p.1.2)) := by
        funext p
        rfl
      rw [this, list_prod_phaseOp, ]
      congr 1
      funext y
      rw [Finset.sum_map_toList]
    rw [List.map_map]
    have : (layerOp ∘ L) = fun k => phaseOp (fun y => ∑ p ∈ Finset.univ.filter (fun p => c p = k),
        y (Sum.inl p.1.1) * y (Sum.inr p.1.2)) := by
      funext k
      exact hlayer k
    rw [this, ← List.map_reverse, list_prod_phaseOp]
    congr 1
    funext y
    rw [List.map_reverse, List.sum_reverse, sum_fin_list]
    exact Finset.sum_fiberwise _ _ _


/-! ### Products of `CNOT` gates -/

def permOp' {Q : Type} [Fintype Q] (f : Cfg Q → Cfg Q) : Op Q :=
  Matrix.of fun y' y => if y' = f y then 1 else 0

lemma permOp'_mul {Q : Type} [Fintype Q] (f g : Cfg Q → Cfg Q) :
    permOp' f * permOp' g = permOp' (f ∘ g) := by
  ext y' y
  simp only [Matrix.mul_apply, permOp', Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (g y)]
  · simp
  · intro z _ hz
    rw [if_neg hz, mul_zero]
  · simp

lemma permOp'_id {Q : Type} [Fintype Q] : permOp' (fun y : Cfg Q => y) = 1 := by
  ext y' y
  simp [permOp', Matrix.one_apply]

/-- The shift implemented by the `CNOT` gate of an edge. -/
def shiftE {M : C.Qubit → D.Qubit → ZMod 2} (p : Edge C D M) (s : Cfg (C.Qubit ⊕ D.Qubit)) :
    Cfg (C.Qubit ⊕ D.Qubit) :=
  s + Pi.single (Sum.inr p.1.2) (s (Sum.inl p.1.1))

/-- The `CNOT` gate on an edge. -/
def cnotGateOf {M : C.Qubit → D.Qubit → ZMod 2} (p : Edge C D M) : Gate (C.Qubit ⊕ D.Qubit) :=
  ⟨{Sum.inl p.1.1, Sum.inr p.1.2}, cnotOp (Sum.inl p.1.1) (Sum.inr p.1.2)⟩

lemma cnotOp_eq {M : C.Qubit → D.Qubit → ZMod 2} (p : Edge C D M) :
    cnotOp (Sum.inl p.1.1) (Sum.inr p.1.2) = permOp' (shiftE p) := by
  ext s s'
  simp only [cnotOp, permOp', shiftE, Matrix.of_apply]
  congr 3
  funext x
  by_cases hx : x = Sum.inr p.1.2 <;> simp [Pi.single_apply, hx]

lemma single_inr_inl {M : C.Qubit → D.Qubit → ZMod 2} (l : List (Edge C D M))
    (s : Cfg (C.Qubit ⊕ D.Qubit)) (e : C.Qubit) :
    (l.map fun p => (Pi.single (Sum.inr p.1.2) (s (Sum.inl p.1.1)) :
      Cfg (C.Qubit ⊕ D.Qubit))).sum (Sum.inl e) = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply]
    rw [ih, Pi.single_eq_of_ne (Sum.inl_ne_inr), add_zero]

lemma list_prod_perm_shift {Q : Type} [Fintype Q] {α : Type} (Ctrl : Set Q) (l : List α)
    (u : α → Cfg Q → Cfg Q) (h1 : ∀ a s x, x ∈ Ctrl → u a s x = 0)
    (h2 : ∀ a s t, (∀ x ∈ Ctrl, t x = 0) → u a (s + t) = u a s) :
    (l.map fun a => permOp' (fun s => s + u a s)).prod =
      permOp' (fun s => s + (l.map fun a => u a s).sum) := by
  have hvan : ∀ (l : List α) s x, x ∈ Ctrl → (l.map fun a => u a s).sum x = 0 := by
    intro l s x hx
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply]
      rw [ih, h1 a s x hx, add_zero]
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, add_zero]
    exact permOp'_id.symm
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, permOp'_mul]
    congr 1
    funext s
    simp only [Function.comp_apply, List.sum_cons]
    rw [h2 a s _ (fun x hx => hvan l s x hx)]
    abel

lemma cnotGate_eq_edges (ψ : (ihom C.dual D.dual).ι → ZMod 2) :
    cnotGate C D ψ = permOp' (fun y => y + ∑ p : Edge C D (fun e e' => ψ (e.1, e'.1)),
      (Pi.single (Sum.inr p.1.2) (y (Sum.inl p.1.1)) : Cfg (C.Qubit ⊕ D.Qubit))) := by
  have hsum : ∀ y : Cfg (C.Qubit ⊕ D.Qubit),
      (∑ p : Edge C D (fun e e' => ψ (e.1, e'.1)),
        (Pi.single (Sum.inr p.1.2) (y (Sum.inl p.1.1)) : Cfg (C.Qubit ⊕ D.Qubit))) =
      Sum.elim (0 : C.Qubit → ZMod 2) (cnotImage C D ψ fun e => y (Sum.inl e)) := by
    intro y
    funext q
    rcases q with e | e'
    · simp only [Finset.sum_apply, Sum.elim_inl, Pi.zero_apply]
      exact Finset.sum_eq_zero (fun p _ => Pi.single_eq_of_ne Sum.inl_ne_inr _)
    · simp only [Finset.sum_apply, Sum.elim_inr, cnotImage]
      calc ∑ p : Edge C D (fun e e' => ψ (e.1, e'.1)),
            (Pi.single (Sum.inr p.1.2) (y (Sum.inl p.1.1)) : Cfg (C.Qubit ⊕ D.Qubit)) (Sum.inr e')
          = ∑ q ∈ Finset.univ.filter (fun q : C.Qubit × D.Qubit => ψ (q.1.1, q.2.1) ≠ 0),
              (Pi.single (Sum.inr q.2) (y (Sum.inl q.1)) : Cfg (C.Qubit ⊕ D.Qubit)) (Sum.inr e') :=
            (Finset.sum_subtype _ (by simp) (fun q : C.Qubit × D.Qubit =>
              (Pi.single (Sum.inr q.2) (y (Sum.inl q.1)) : Cfg (C.Qubit ⊕ D.Qubit))
                (Sum.inr e'))).symm
        _ = ∑ q : C.Qubit × D.Qubit, if ψ (q.1.1, q.2.1) ≠ 0 then
              (Pi.single (Sum.inr q.2) (y (Sum.inl q.1)) : Cfg (C.Qubit ⊕ D.Qubit)) (Sum.inr e')
              else 0 := Finset.sum_filter _ _
        _ = ∑ e : C.Qubit, ∑ e'' : D.Qubit, if ψ (e.1, e''.1) ≠ 0 then
              (Pi.single (Sum.inr e'') (y (Sum.inl e)) : Cfg (C.Qubit ⊕ D.Qubit)) (Sum.inr e')
              else 0 := Fintype.sum_prod_type _
        _ = ∑ e : C.Qubit, ψ (e.1, e'.1) * y (Sum.inl e) := by
            refine Finset.sum_congr rfl (fun e _ => ?_)
            rw [Finset.sum_eq_single e']
            · rw [Pi.single_eq_same]
              by_cases h : ψ (e.1, e'.1) = 0
              · rw [if_neg (not_not.mpr h), h, zero_mul]
              · rw [if_pos h]
                rcases zmod2_cases (ψ (e.1, e'.1)) with h1 | h1
                · exact absurd h1 h
                · rw [h1, one_mul]
            · intro b _ hb
              rw [Pi.single_eq_of_ne (fun h => hb (Sum.inr_injective h).symm)]
              simp
            · simp
  ext y' y
  simp only [cnotGate, permOp', Matrix.of_apply]
  rw [hsum]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    funext q
    rcases q with e | e'
    · have := congrFun h1 e
      simp [this]
    · have := congrFun h2 e'
      simp only [Pi.add_apply] at this
      simp [this]
  · intro h
    refine ⟨?_, ?_⟩
    · funext e
      rw [h]
      simp
    · funext e'
      rw [h]
      simp

lemma partD (ψ : (ihom C.dual D.dual).ι → ZMod 2) (w : ℕ)
    (hw : MatSparse (fun (e : C.Qubit) (e' : D.Qubit) => ψ (e.1, e'.1)) w) :
    HasDepthAtMost IsCNOTGate (2 * (w - 1) + 1) (cnotGate C D ψ) := by
  obtain ⟨c, hc⟩ := exists_coloring (fun (e : C.Qubit) (e' : D.Qubit) => ψ (e.1, e'.1)) w hw
  set cls : Fin (2 * (w - 1) + 1) → List (Edge C D (fun e e' => ψ (e.1, e'.1))) := fun k =>
    (Finset.univ.filter fun p => c p = k).toList with hcls
  set L : Fin (2 * (w - 1) + 1) → List (Gate (C.Qubit ⊕ D.Qubit)) := fun k =>
    (cls k).map cnotGateOf with hLdef
  set Ctrl : Set (C.Qubit ⊕ D.Qubit) := Set.range Sum.inl with hCtrl
  have hsh1 : ∀ (p : Edge C D (fun e e' => ψ (e.1, e'.1))) (s : Cfg (C.Qubit ⊕ D.Qubit)) x,
      x ∈ Ctrl → (Pi.single (Sum.inr p.1.2) (s (Sum.inl p.1.1)) : Cfg (C.Qubit ⊕ D.Qubit)) x = 0 := by
    rintro p s x ⟨e, rfl⟩
    exact Pi.single_eq_of_ne Sum.inl_ne_inr _
  have hsh2 : ∀ (p : Edge C D (fun e e' => ψ (e.1, e'.1))) (s t : Cfg (C.Qubit ⊕ D.Qubit)),
      (∀ x ∈ Ctrl, t x = 0) →
      (Pi.single (Sum.inr p.1.2) ((s + t) (Sum.inl p.1.1)) : Cfg (C.Qubit ⊕ D.Qubit)) =
        Pi.single (Sum.inr p.1.2) (s (Sum.inl p.1.1)) := by
    intro p s t ht
    rw [Pi.add_apply, ht _ ⟨p.1.1, rfl⟩, add_zero]
  refine ⟨(List.finRange (2 * (w - 1) + 1)).map L, ?_, ?_, ?_⟩
  · intro Lk hLk
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hLk
    refine ⟨fun g hg => ?_, ?_⟩
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
      refine ⟨Sum.inl p.1.1, Sum.inr p.1.2, Sum.inl_ne_inr, ?_⟩
      unfold cnotGateOf
      congr 1
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
    · rw [hLdef, List.pairwise_map]
      refine List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _) (fun p hp q hq hpq => ?_)
      rw [Finset.mem_toList, Finset.mem_filter] at hp hq
      obtain ⟨h1, h2⟩ := class_pairwise c hc k p q hp.2 hq.2 hpq
      exact disjoint_supp p q h1 h2
  · simp
  · rw [cnotGate_eq_edges]
    have hlayer : ∀ k, layerOp (L k) = permOp' (fun s => s + ((cls k).map fun p =>
        (Pi.single (Sum.inr p.1.2) (s (Sum.inl p.1.1)) : Cfg (C.Qubit ⊕ D.Qubit))).sum) := by
      intro k
      unfold layerOp
      rw [hLdef]
      simp only [List.map_map]
      have : (Gate.op ∘ cnotGateOf) = fun p : Edge C D (fun e e' => ψ (e.1, e'.1)) =>
          permOp' (fun s => s + (Pi.single (Sum.inr p.1.2) (s (Sum.inl p.1.1)) :
            Cfg (C.Qubit ⊕ D.Qubit))) := by
        funext p
        exact cnotOp_eq p
      rw [this]
      exact list_prod_perm_shift Ctrl (cls k)
        (fun p s => (Pi.single (Sum.inr p.1.2) (s (Sum.inl p.1.1)) : Cfg (C.Qubit ⊕ D.Qubit)))
        hsh1 hsh2
    unfold circuitOp
    rw [← List.map_reverse, ← List.map_reverse, List.map_map]
    have hcomp : (layerOp ∘ L) = fun k => permOp' (fun s => s + ((cls k).map fun p =>
        (Pi.single (Sum.inr p.1.2) (s (Sum.inl p.1.1)) : Cfg (C.Qubit ⊕ D.Qubit))).sum) := by
      funext k
      exact hlayer k
    rw [hcomp]
    rw [list_prod_perm_shift Ctrl (List.finRange (2 * (w - 1) + 1)).reverse
      (fun k s => ((cls k).map fun p =>
        (Pi.single (Sum.inr p.1.2) (s (Sum.inl p.1.1)) : Cfg (C.Qubit ⊕ D.Qubit))).sum)]
    · congr 1
      funext y
      congr 1
      simp only [List.map_reverse, List.sum_reverse, sum_fin_list, hcls, Finset.sum_map_toList]
      exact Finset.sum_fiberwise _ _ _
    · intro k s x hx
      induction (cls k) with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply]
        rw [ih, hsh1 a s x hx, add_zero]
    · intro k s t ht
      congr 1
      refine List.map_congr_left (fun p _ => ?_)
      exact hsh2 p s t ht

end CM5

open CM5 in
/-- **Theorem III.5** ((Transversal) logical gates from (sparse) chain maps), arXiv:2609.02999v1,
pp. 12-13. -/
theorem solution (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (LC : LogicalBasis C) (LD : LogicalBasis D) :
    (∀ φ ∈ (chainMapComplex C D).cycles 0,
      Preserves (czGate C D φ) (pairCodeSpace C D) ∧
      ∀ (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2),
        czGate C D φ *ᵥ pairLogState LC LD sC sD =
          sgn2 (∑ α, ∑ β, logCZ LC LD φ β α * sC α * sD β) • pairLogState LC LD sC sD) ∧
    (∀ ψ ∈ (ihom C.dual D.dual).cycles 0,
      Preserves (cnotGate C D ψ) (pairCodeSpace C D) ∧
      ∀ (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2),
        cnotGate C D ψ *ᵥ pairLogState LC LD sC sD =
          pairLogState LC LD sC (sD + fun β => ∑ α, logCNOT LC LD ψ β α * sC α)) ∧
    (∀ φ ∈ (chainMapComplex C D).cycles 0, ∀ w : ℕ,
      MatSparse (fun (e : C.Qubit) (e' : D.Qubit) => φ (e.1, e'.1)) w →
        HasDepthAtMost IsCZGate (2 * (w - 1) + 1) (czGate C D φ)) ∧
    (∀ ψ ∈ (ihom C.dual D.dual).cycles 0, ∀ w : ℕ,
      MatSparse (fun (e : C.Qubit) (e' : D.Qubit) => ψ (e.1, e'.1)) w →
        HasDepthAtMost IsCNOTGate (2 * (w - 1) + 1) (cnotGate C D ψ)) :=
  ⟨fun φ hφ => partA hC hD LC LD φ hφ, fun ψ hψ => partB hC hD LC LD ψ hψ,
    fun φ _ w hw => partC φ w hw, fun ψ _ w hw => partD ψ w hw⟩
