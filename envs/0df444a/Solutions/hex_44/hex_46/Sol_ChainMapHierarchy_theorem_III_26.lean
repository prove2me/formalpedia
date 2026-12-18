-- Prove2me | solution 1 for ChainMapHierarchy.theorem_III_26
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:29:42.317213+00:00
-- url     : https://prove2.me/submissions/ede5401b-ff84-48dc-bf54-875531e3d91d

import Mathlib
import Definitions.hex_2e.hex_9e.Def_ChainMapHierarchy_IntraBlock

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open BasedComplex

namespace CM26

/-! ### `ℤ₄` arithmetic -/

lemma iPow4_add (k l : ZMod 4) : iPow4 (k + l) = iPow4 k * iPow4 l := by
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  unfold iPow4
  rw [← pow_add]
  have : (k + l).val = (k.val + l.val) % 4 := ZMod.val_add k l
  rw [this]
  conv_rhs => rw [← Nat.div_add_mod (k.val + l.val) 4, pow_add, pow_mul, hI4, one_pow, one_mul]

lemma iPow4_zero : iPow4 0 = 1 := by simp [iPow4]

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

lemma red2_cases (x : ZMod 4) : (x = 0 ∧ red2 x = 0) ∨ (x = 1 ∧ red2 x = 1) ∨
    (x = 2 ∧ red2 x = 0) ∨ (x = 3 ∧ red2 x = 1) := by
  rcases zmod4_cases x with rfl | rfl | rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · right; left; exact ⟨rfl, rfl⟩
  · right; right; left; exact ⟨rfl, rfl⟩
  · right; right; right; exact ⟨rfl, rfl⟩

lemma iPow4_two_mul (t : ZMod 2) : iPow4 (2 * naive4 t) = sgn2 t := by
  rcases zmod2_cases t with rfl | rfl
  · rw [show (2 : ZMod 4) * naive4 0 = 0 from rfl]
    simp [iPow4, sgn2]
  · rw [show (2 : ZMod 4) * naive4 1 = 2 from rfl]
    simp only [iPow4, sgn2]
    rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq, if_neg one_ne_zero]

lemma star_iPow4 (k : ZMod 4) : star (iPow4 k) = iPow4 (-k) := by
  rcases zmod4_cases k with rfl | rfl | rfl | rfl
  · simp [iPow4]
  · simp only [iPow4]
    rw [show (-(1 : ZMod 4)).val = 3 from rfl, show (1 : ZMod 4).val = 1 from rfl]
    simp [pow_succ, Complex.ext_iff]
  · simp only [iPow4]
    rw [show (-(2 : ZMod 4)).val = 2 from rfl, show (2 : ZMod 4).val = 2 from rfl]
    simp [pow_succ, Complex.ext_iff]
  · simp only [iPow4]
    rw [show (-(3 : ZMod 4)).val = 1 from rfl, show (3 : ZMod 4).val = 3 from rfl]
    simp [pow_succ, Complex.ext_iff]

lemma naive4_add (s t : ZMod 2) :
    naive4 (s + t) = naive4 s + naive4 t + 2 * (naive4 s * naive4 t) := by
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;> rfl

lemma red2_naive4 (t : ZMod 2) : red2 (naive4 t) = t := by
  rcases zmod2_cases t with rfl | rfl <;> rfl

lemma lift_eq (x x' : ZMod 4) (h : red2 x = red2 x') : ∃ r, x = x' + 2 * r := by
  rcases red2_cases x with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;>
  rcases red2_cases x' with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ <;>
  (try rw [hx] at h) <;> (try rw [hx'] at h) <;>
  first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact absurd h zero_ne_one | exact absurd h one_ne_zero

lemma two_mul_eq_zero (x : ZMod 4) (h : red2 x = 0) : 2 * x = 0 := by
  rcases red2_cases x with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> rw [hx] at h <;>
  first | rfl | exact absurd h one_ne_zero

lemma two_mul_naive (x : ZMod 4) : 2 * naive4 (red2 x) = 2 * x := by
  rcases red2_cases x with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> rw [hx] <;> rfl

lemma four_eq_zero : (4 : ZMod 4) = 0 := rfl

/-! ### Symmetric quadratic forms over `ℤ₄` -/

section Quad

variable {ι : Type} [Fintype ι] (M : ι → ι → ZMod 4)

def BQ (x y : ι → ZMod 4) : ZMod 4 := ∑ p, ∑ q, x p * M p q * y q

lemma BQ_symm (hM : ∀ p q, M p q = M q p) (x y : ι → ZMod 4) : BQ M x y = BQ M y x := by
  unfold BQ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  rw [hM]
  ring

lemma BQ_add_left (x x' y : ι → ZMod 4) : BQ M (x + x') y = BQ M x y + BQ M x' y := by
  simp only [BQ, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma BQ_add_right (x y y' : ι → ZMod 4) : BQ M x (y + y') = BQ M x y + BQ M x y' := by
  simp only [BQ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma BQ_smul_right (c : ZMod 4) (x y : ι → ZMod 4) : BQ M x (c • y) = c * BQ M x y := by
  simp only [BQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  ring

lemma BQ_smul_left (c : ZMod 4) (x y : ι → ZMod 4) : BQ M (c • x) y = c * BQ M x y := by
  simp only [BQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  ring

lemma QQ_add (hM : ∀ p q, M p q = M q p) (x y : ι → ZMod 4) :
    BQ M (x + y) (x + y) = BQ M x x + 2 * BQ M x y + BQ M y y := by
  rw [BQ_add_left, BQ_add_right, BQ_add_right, BQ_symm M hM y x]
  ring

lemma QQ_two (hM : ∀ p q, M p q = M q p) (x v : ι → ZMod 4) :
    BQ M (x + (2 : ZMod 4) • v) (x + (2 : ZMod 4) • v) = BQ M x x := by
  rw [QQ_add M hM, BQ_smul_right, BQ_smul_left, BQ_smul_right]
  have h4 : (2 : ZMod 4) * (2 * BQ M x v) = 0 := by
    rw [← mul_assoc, show (2 : ZMod 4) * 2 = 0 from rfl, zero_mul]
  have h4' : (2 : ZMod 4) * (2 * BQ M v v) = 0 := by
    rw [← mul_assoc, show (2 : ZMod 4) * 2 = 0 from rfl, zero_mul]
  rw [h4, h4']
  ring

lemma BQ_two (x y v : ι → ZMod 4) : 2 * BQ M x (y + (2 : ZMod 4) • v) = 2 * BQ M x y := by
  have h4 : (2 : ZMod 4) * (2 * BQ M x v) = 0 := by
    rw [← mul_assoc, show (2 : ZMod 4) * 2 = 0 from rfl, zero_mul]
  rw [BQ_add_right, BQ_smul_right, mul_add, h4, add_zero]

end Quad


/-! ### The boundary of the `ℤ₄` chain map complex -/

section Bd

variable {R : Type} [CommRing R] (X Y : BasedComplex R)

lemma ihomR_bd_apply (q p : X.ι × Y.ι) :
    (ihomR X Y).bd q p =
      (if q.1 = p.1 then Y.bd q.2 p.2 else 0) -
        sgnZ R (Y.deg p.2 - X.deg p.1) * (if q.2 = p.2 then X.bd p.1 q.1 else 0) := by
  show homBdR X Y (Y.deg p.2 - X.deg p.1) (elemMap X Y p) q.2 q.1 = _
  simp only [homBdR, elemMap, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  congr 1
  · by_cases h : q.1 = p.1
    · rw [if_pos h, Finset.sum_eq_single p.2]
      · simp [h]
      · intro m _ hm
        simp [hm]
      · simp
    · rw [if_neg h]
      exact Finset.sum_eq_zero (fun m _ => by simp [h])
  · congr 1
    by_cases h : q.2 = p.2
    · rw [if_pos h, Finset.sum_eq_single p.1]
      · simp [h]
      · intro m _ hm
        simp [hm]
      · simp
    · rw [if_neg h]
      exact Finset.sum_eq_zero (fun m _ => by simp [h])

/-- The boundary of a homogeneous chain of `[X, Y]` as a map. -/
lemma ihomR_bdMap (j : ℤ) (f : (ihomR X Y).ι → R) (hf : f ∈ (ihomR X Y).degSubmodule j)
    (x : X.ι) (y : Y.ι) :
    (ihomR X Y).bdMap f ((x, y) : X.ι × Y.ι) =
      ∑ m, Y.bd y m * f (x, m) - sgnZ R j * ∑ m, f (m, y) * X.bd m x := by
  have h1 : (ihomR X Y).bdMap f ((x, y) : X.ι × Y.ι) =
      ∑ p : X.ι × Y.ι, ((if x = p.1 then Y.bd y p.2 else 0) -
        sgnZ R j * (if y = p.2 then X.bd p.1 x else 0)) * f p := by
    show ∑ p : X.ι × Y.ι, (ihomR X Y).bd ((x, y) : X.ι × Y.ι) p * f p = _
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [ihomR_bd_apply]
    by_cases hp : f p = 0
    · rw [hp, mul_zero, mul_zero]
    · have : (ihomR X Y).deg p = j := by
        by_contra h
        exact hp (hf p h)
      have hd : Y.deg p.2 - X.deg p.1 = j := this
      rw [hd]
  rw [h1, Fintype.sum_prod_type]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
  congr 1
  · rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      simp
    · intro b _ hb
      exact Finset.sum_eq_zero (fun m _ => by simp [Ne.symm hb])
    · simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_eq_single y]
    · simp
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

end Bd


/-! ### The group commutator of a diagonal gate with `X_a` -/

lemma cfg_add_self {Q : Type} (a : Q → ZMod 2) : a + a = 0 := by
  funext q
  have : ∀ x : ZMod 2, x + x = 0 := by
    intro x
    rcases zmod2_cases x with rfl | rfl <;> rfl
  simp [this]

lemma grpComm_diag {Q : Type} [Fintype Q] (d : Cfg Q → ℂ) (a : Q → ZMod 2) (s t : Cfg Q) :
    grpComm (Matrix.diagonal d) (xOp a) s t = if s = t then star (d (s + a)) * d s else 0 := by
  unfold grpComm
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single t]
  · rw [Matrix.diagonal_apply_eq, Matrix.mul_apply]
    rw [Finset.sum_eq_single (t + a)]
    · simp only [xOp, Matrix.of_apply, if_pos rfl, mul_one]
      rw [Matrix.mul_apply, Finset.sum_eq_single (t + a)]
      · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
        simp only [xOp, Matrix.of_apply]
        by_cases h : s = t
        · subst h
          simp
        · rw [if_neg h]
          have : ¬ t + a = s + a := by
            intro h'
            apply h
            have := congrArg (· + a) h'
            simp only [add_assoc, cfg_add_self, add_zero] at this
            exact this.symm
          simp [this]
      · intro w _ hw
        rw [Matrix.conjTranspose_apply (Matrix.diagonal d), Matrix.diagonal_apply_ne _ (Ne.symm hw)]
        simp
      · simp
    · intro u _ hu
      simp only [xOp, Matrix.of_apply, if_neg hu, mul_zero]
    · simp
  · intro w _ hw
    rw [Matrix.diagonal_apply_ne _ hw, mul_zero]
  · simp

/-! ### Tools for `F2Complex` code spaces -/

lemma mem_codeSpaceOf {Q : Type} [Fintype Q] (Zc Xc : Set (Q → ZMod 2)) (ψ : State Q) :
    ψ ∈ codeSpaceOf Zc Xc ↔ (∀ z ∈ Zc, zOp z *ᵥ ψ = ψ) ∧ (∀ x ∈ Xc, xOp x *ᵥ ψ = ψ) := by
  simp [codeSpaceOf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma sgn2_eq_one {t : ZMod 2} (h : sgn2 t = 1) : t = 0 := by
  by_contra ht
  simp only [sgn2, if_neg ht] at h
  norm_num at h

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


section Single
variable {X : F2Complex}

lemma sum_deg0 (f : X.ι → ZMod 2) (hf : ∀ x, X.deg x ≠ 0 → f x = 0) :
    ∑ x, f x = ∑ q : X.Qubit, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => X.deg x = 0))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => X.deg x = 0) (Finset.univ.filter fun x => X.deg x = 0)
    (by simp) f]

lemma ofQ_apply_q' (u : X.Qubit → ZMod 2) (q : X.Qubit) : X.ofQ u q.1 = u q := by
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

lemma toQ_ofQ (u : X.Qubit → ZMod 2) : X.toQ (X.ofQ u) = u := by
  funext q
  exact ofQ_apply_q' u q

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
  simp only [dot, toQ, bdMap, basisVec, Matrix.mulVecLin_apply, ofQ_apply_q']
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

lemma xcheck_mem_cob (hX : X.IsChainComplex) (v : X.ι) (hv : X.deg v = -1) :
    X.cobdMap (X.basisVec v) ∈ X.coboundaries 0 :=
  Submodule.mem_inf.mpr ⟨cobd_basis_deg hX v hv, LinearMap.mem_range_self _ _⟩


end Single

section Main

variable (C : F2Complex) (bd4 : Matrix C.ι C.ι (ZMod 4))

/-- The quadratic form matrix on qubits. -/
def Mq (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4) :
    C.Qubit → C.Qubit → ZMod 4 := fun a b => φt (b.1, a.1)

lemma vS_eq (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4) :
    vS C bd4 φt = Matrix.diagonal fun y =>
      iPow4 (BQ (Mq C bd4 φt) (fun q => naive4 (y q)) (fun q => naive4 (y q))) := rfl

lemma Mq_symm (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (hsym : φt ∈ symSubcomplex (liftComplex C bd4) 0) : ∀ p q, Mq C bd4 φt p q = Mq C bd4 φt q p := by
  intro p q
  have h : φt ∈ (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).degSubmodule 0 ⊓
      ⨅ a ∈ symConstraints (liftComplex C bd4), LinearMap.ker a := hsym
  have h2 := (Submodule.mem_inf.mp h).2
  rw [Submodule.mem_iInf] at h2
  set A := (LinearMap.proj (R := ZMod 4)
      (φ := fun _ : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι => ZMod 4) (q.1, p.1) -
      LinearMap.proj (R := ZMod 4)
      (φ := fun _ : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι => ZMod 4) (p.1, q.1))
    with hA
  have ha : A ∈ symConstraints (liftComplex C bd4) := ⟨q.1, p.1, q.2, p.2, rfl⟩
  have h3 := h2 A
  rw [Submodule.mem_iInf] at h3
  have h4 := LinearMap.mem_ker.mp (h3 ha)
  rw [hA] at h4
  simp only [LinearMap.sub_apply, LinearMap.proj_apply] at h4
  exact sub_eq_zero.mp h4

lemma Q_shift (M : C.Qubit → C.Qubit → ZMod 4) (hM : ∀ p q, M p q = M q p) (y a : Cfg C.Qubit)
    (at' : C.Qubit → ZMod 4) (hat : ∀ q, red2 (at' q) = a q) :
    BQ M (fun q => naive4 ((y + a) q)) (fun q => naive4 ((y + a) q)) =
      BQ M (fun q => naive4 (y q)) (fun q => naive4 (y q)) + BQ M at' at' +
        2 * BQ M (fun q => naive4 (y q)) at' := by
  have h1 : (fun q => naive4 ((y + a) q)) = ((fun q => naive4 (y q)) + fun q => naive4 (a q)) +
      (2 : ZMod 4) • (fun q => naive4 (y q) * naive4 (a q)) := by
    funext q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact naive4_add (y q) (a q)
  have hex : ∀ q, ∃ r, naive4 (a q) = at' q + 2 * r := by
    intro q
    exact lift_eq _ _ (by rw [red2_naive4, hat])
  choose r hr using hex
  have h2 : (fun q => naive4 (a q)) = at' + (2 : ZMod 4) • r := by
    funext q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hr q
  rw [h1, QQ_two M hM, QQ_add M hM, h2, QQ_two M hM, BQ_two]
  ring


lemma sum_deg0' (f : C.ι → ZMod 4) (hf : ∀ x, C.deg x ≠ 0 → f x = 0) :
    ∑ x, f x = ∑ q : C.Qubit, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => C.deg x = 0))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => C.deg x = 0) (Finset.univ.filter fun x => C.deg x = 0)
    (by simp) f]

lemma ofQ_apply_q (u : C.Qubit → ZMod 2) (q : C.Qubit) : C.ofQ u q.1 = u q := by
  simp [ofQ, q.2]

lemma phi_deg0 (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (hφ : φt ∈ (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).degSubmodule 0)
    (x y : C.ι) (h : φt (x, y) ≠ 0) : C.deg y + C.deg x = 0 := by
  by_contra hc
  apply h
  apply hφ (x, y)
  show C.deg y - -C.deg x ≠ 0
  omega

lemma applyMapR_q (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (at' : C.ι → ZMod 4) (hat0 : ∀ x, C.deg x ≠ 0 → at' x = 0) (x : C.ι) :
    applyMapR φt at' x = ∑ q : C.Qubit, φt (q.1, x) * at' q.1 := by
  show ∑ x', φt (x', x) * at' x' = _
  exact sum_deg0' C (fun x' => φt (x', x) * at' x')
    (fun x' hx' => by rw [hat0 x' hx', mul_zero])

lemma S1_eq (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (at' : C.ι → ZMod 4) (hat0 : ∀ x, C.deg x ≠ 0 → at' x = 0) :
    ∑ x, at' x * applyMapR φt at' x =
      BQ (Mq C bd4 φt) (fun q => at' q.1) (fun q => at' q.1) := by
  rw [sum_deg0' C (fun x => at' x * applyMapR φt at' x)
    (fun x hx => by rw [hat0 x hx, zero_mul])]
  simp only [BQ, Mq, applyMapR_q C bd4 φt at' hat0, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  ring

lemma red2_sum {ι : Type} [Fintype ι] (f : ι → ZMod 4) : red2 (∑ i, f i) = ∑ i, red2 (f i) := by
  unfold red2
  exact map_sum _ _ _

lemma red2_mul (x y : ZMod 4) : red2 (x * y) = red2 x * red2 y := by
  unfold red2
  exact map_mul _ _ _

lemma b_dot (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (at' : C.ι → ZMod 4) (hat0 : ∀ x, C.deg x ≠ 0 → at' x = 0) (y : Cfg C.Qubit) :
    2 * naive4 (dot (C.toQ fun x => red2 (applyMapR φt at' x)) y) =
      2 * BQ (Mq C bd4 φt) (fun q => naive4 (y q)) (fun q => at' q.1) := by
  have h1 : dot (C.toQ fun x => red2 (applyMapR φt at' x)) y =
      red2 (∑ p : C.Qubit, applyMapR φt at' p.1 * naive4 (y p)) := by
    rw [red2_sum]
    simp only [dot, toQ, red2_mul, red2_naive4]
  rw [h1, two_mul_naive]
  congr 1
  simp only [BQ, Mq, applyMapR_q C bd4 φt at' hat0, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  ring

lemma part1 (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (hsym : φt ∈ symSubcomplex (liftComplex C bd4) 0) (a : C.Qubit → ZMod 2) (at' : C.ι → ZMod 4)
    (hat : at' ∈ (liftComplex C bd4).cocycles 0) (hred : (fun x => red2 (at' x)) = C.ofQ a) :
    grpComm (vS C bd4 φt) (xOp a) =
      iPow4 (-(∑ x, at' x * applyMapR φt at' x)) •
        zOp (C.toQ fun x => red2 (applyMapR φt at' x)) := by
  have hat0 : ∀ x, C.deg x ≠ 0 → at' x = 0 := fun x hx => hat.1 x hx
  have hlift : ∀ q : C.Qubit, red2 (at' q.1) = a q := fun q =>
    (congrFun hred q.1).trans (ofQ_apply_q C a q)
  ext s t
  rw [vS_eq, grpComm_diag]
  simp only [Matrix.smul_apply, smul_eq_mul, zOp, Matrix.diagonal_apply]
  by_cases h : s = t
  · subst h
    simp only [if_true]
    rw [star_iPow4, ← iPow4_add, Q_shift C (Mq C bd4 φt) (Mq_symm C bd4 φt hsym) s a _ hlift,
      S1_eq C bd4 φt at' hat0, ← iPow4_two_mul, b_dot C bd4 φt at' hat0, ← iPow4_add]
    congr 1
    have h4 : (4 : ZMod 4) = 0 := rfl
    linear_combination (-BQ (Mq C bd4 φt) (fun q => naive4 (s q)) (fun q => at' q.1)) * h4
  · simp only [if_neg h, mul_zero]


lemma sgnZ_zero : sgnZ (ZMod 4) 0 = 1 := by simp [sgnZ]

lemma sgnZ_one : sgnZ (ZMod 4) 1 = -1 := by
  simp only [sgnZ]
  rw [if_neg Int.not_even_one]

lemma cm_id (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (hφt : φt ∈ (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).cycles 0) (x y : C.ι) :
    ∑ m : C.ι, bd4 y m * φt (x, m) = ∑ m : C.ι, φt (m, y) * bd4 x m := by
  have h := ihomR_bdMap (liftComplex C bd4).dual (liftComplex C bd4) 0 φt hφt.1 x y
  have h0 : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).bdMap φt = 0 := hφt.2
  rw [h0, sgnZ_zero, one_mul] at h
  have h2 := (sub_eq_zero.mp h.symm)
  exact h2

lemma lift_deg (hlift : IsZ4Lift C bd4) (x y : C.ι) (h : bd4 x y ≠ 0) : C.deg x + 1 = C.deg y :=
  hlift.1.1 x y h

lemma part2 (hC : C.IsChainComplex) (hlift : IsZ4Lift C bd4)
    (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (hφt : φt ∈ (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).cycles 0)
    (hsym : φt ∈ symSubcomplex (liftComplex C bd4) 0) :
    Preserves (vS C bd4 φt) C.codeSpace := by
  intro Ψ hΨ
  rw [codeSpace, mem_codeSpaceOf] at hΨ ⊢
  obtain ⟨hZ, hX⟩ := hΨ
  have hZ' : ∀ z ∈ C.zChecks, ∀ y, sgn2 (dot z y) * Ψ y = Ψ y := by
    intro z hz y
    have := congrFun (hZ z hz) y
    rwa [zOp_mulVec'] at this
  refine ⟨fun z hz => ?_, fun x hx => ?_⟩
  · funext y
    rw [zOp_mulVec', vS_eq]
    simp only [Matrix.mulVec_diagonal]
    rw [mul_left_comm, hZ' z hz y]
  · funext y
    rw [xOp_mulVec', vS_eq]
    simp only [Matrix.mulVec_diagonal]
    have hΨx : Ψ (y + x) = Ψ y := by
      have := congrFun (hX x hx) y
      rwa [xOp_mulVec'] at this
    rw [hΨx]
    by_cases hy0 : Ψ y = 0
    · rw [hy0, mul_zero, mul_zero]
    · congr 1
      obtain ⟨v, hv, rfl⟩ := hx
      have hcoc : ∀ p, C.deg p = 1 → C.cobdMap (C.ofQ y) p = 0 := by
        intro p hp
        have h1 := hZ' _ ⟨p, hp, rfl⟩ y
        have h2 := sgn2_eq_one (mul_right_cancel₀ hy0 (h1.trans (one_mul _).symm))
        rw [dot_zcheck] at h2
        exact h2
      set at'' : C.Qubit → ZMod 4 := fun q => bd4 v q.1 with hat''
      have hl : ∀ q, red2 (at'' q) = (C.toQ (C.cobdMap (C.basisVec v))) q := by
        intro q
        simp only [hat'', toQ, cobd_basisVec]
        exact hlift.2 v q.1
      rw [Q_shift C _ (Mq_symm C bd4 φt hsym) y _ at'' hl]
      -- the chain map identity on the relevant entries
      have hinner : ∀ p : C.ι, ∑ q : C.Qubit, φt (q.1, p) * bd4 v q.1 =
          ∑ m : C.ι, bd4 p m * φt (v, m) := by
        intro p
        rw [cm_id C bd4 φt hφt v p]
        refine (sum_deg0' C (fun m => φt (m, p) * bd4 v m) (fun m hm => ?_)).symm
        by_cases h : bd4 v m = 0
        · rw [h, mul_zero]
        · have := lift_deg C bd4 hlift v m h
          omega
      have hA : BQ (Mq C bd4 φt) at'' at'' = 0 := by
        show ∑ p : C.Qubit, ∑ q : C.Qubit, bd4 v p.1 * φt (q.1, p.1) * bd4 v q.1 = 0
        have e : ∀ p : C.Qubit, ∑ q : C.Qubit, bd4 v p.1 * φt (q.1, p.1) * bd4 v q.1 =
            bd4 v p.1 * ∑ m : C.ι, bd4 p.1 m * φt (v, m) := by
          intro p
          rw [← hinner, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          ring
        rw [Finset.sum_congr rfl (fun p _ => e p)]
        have e2 : ∑ p : C.Qubit, bd4 v p.1 * ∑ m : C.ι, bd4 p.1 m * φt (v, m) =
            ∑ z : C.ι, bd4 v z * ∑ m : C.ι, bd4 z m * φt (v, m) := by
          refine (sum_deg0' C (fun z => bd4 v z * ∑ m : C.ι, bd4 z m * φt (v, m))
            (fun z hz => ?_)).symm
          by_cases h : bd4 v z = 0
          · rw [h, zero_mul]
          · have := lift_deg C bd4 hlift v z h
            omega
        rw [e2]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun m _ => ?_)
        have hbb : ∑ z : C.ι, (liftComplex C bd4).bd v z * (liftComplex C bd4).bd z m = 0 :=
          congrFun (congrFun hlift.1.2 v) m
        have : ∑ z : C.ι, bd4 v z * (bd4 z m * φt (v, m)) =
            (∑ z : C.ι, (liftComplex C bd4).bd v z * (liftComplex C bd4).bd z m) * φt (v, m) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          show _ = bd4 v z * bd4 z m * φt (v, m)
          ring
        rw [this, hbb, zero_mul]
      have hB : 2 * BQ (Mq C bd4 φt) (fun q => naive4 (y q)) at'' = 0 := by
        show 2 * ∑ p : C.Qubit, ∑ q : C.Qubit, naive4 (y p) * φt (q.1, p.1) * bd4 v q.1 = 0
        have e : ∀ p : C.Qubit, ∑ q : C.Qubit, naive4 (y p) * φt (q.1, p.1) * bd4 v q.1 =
            naive4 (y p) * ∑ m : C.ι, bd4 p.1 m * φt (v, m) := by
          intro p
          rw [← hinner, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          ring
        rw [Finset.sum_congr rfl (fun p _ => e p)]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hm : ∀ m : C.ι, 2 * ∑ p : C.Qubit, bd4 p.1 m * naive4 (y p) = 0 := by
          intro m
          apply two_mul_eq_zero
          rw [red2_sum]
          simp only [red2_mul, red2_naive4, hlift.2]
          by_cases hdm : C.deg m = 1
          · have := hcoc m hdm
            rw [← this]
            have h1 : C.cobdMap (C.ofQ y) m = ∑ x, C.ofQ y x * C.bd x m := by
              simp [cobdMap, Matrix.vecMul, dotProduct]
            rw [h1, sum_deg0 _ (fun x hx => by rw [ofQ_ne y x hx, zero_mul])]
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [ofQ_apply_q']
            ring
          · refine Finset.sum_eq_zero (fun q _ => ?_)
            have : C.bd q.1 m = 0 := by
              by_contra h
              have := hC.1 _ _ h
              rw [q.2] at this
              exact hdm (by omega)
            rw [this, zero_mul]
        refine Finset.sum_eq_zero (fun m _ => ?_)
        have : ∑ p : C.Qubit, 2 * (naive4 (y p) * (bd4 p.1 m * φt (v, m))) =
            (2 * ∑ p : C.Qubit, bd4 p.1 m * naive4 (y p)) * φt (v, m) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          ring
        rw [this, hm m, zero_mul]
      rw [hA, hB, add_zero, add_zero]


lemma isCC_of_lift (hlift : IsZ4Lift C bd4) : C.IsChainComplex := by
  refine ⟨fun x y h => ?_, ?_⟩
  · apply lift_deg C bd4 hlift x y
    intro h0
    apply h
    rw [← hlift.2 x y, h0]
    rfl
  · ext x z
    have hbb : ∑ y : C.ι, (liftComplex C bd4).bd x y * (liftComplex C bd4).bd y z = 0 :=
      congrFun (congrFun hlift.1.2 x) z
    show ∑ y, C.bd x y * C.bd y z = 0
    have : ∑ y, C.bd x y * C.bd y z = red2 (∑ y : C.ι, bd4 x y * bd4 y z) := by
      rw [red2_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [red2_mul, hlift.2, hlift.2]
    rw [this]
    have h2 : ∑ y : C.ι, bd4 x y * bd4 y z = 0 := hbb
    rw [h2]
    rfl

lemma part3 (hC : C.IsChainComplex) (hnice : IsNiceLift C bd4)
    (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (hsym : φt ∈ symSubcomplex (liftComplex C bd4) 0)
    (φt' : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (hsym' : φt' ∈ symSubcomplex (liftComplex C bd4) 0)
    (Q : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (hQ1 : Q ∈ symSubcomplex (liftComplex C bd4) 1)
    (hQeq : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).bdMap Q = φt - φt')
    (v : State C.Qubit) (hv : v ∈ C.codeSpace) : vS C bd4 φt *ᵥ v = vS C bd4 φt' *ᵥ v := by
  rw [codeSpace, mem_codeSpaceOf] at hv
  obtain ⟨hZ, _⟩ := hv
  have hZ' : ∀ z ∈ C.zChecks, ∀ y, sgn2 (dot z y) * v y = v y := by
    intro z hz y
    have := congrFun (hZ z hz) y
    rwa [zOp_mulVec'] at this
  funext y
  rw [vS_eq, vS_eq]
  simp only [Matrix.mulVec_diagonal]
  by_cases hy0 : v y = 0
  · rw [hy0, mul_zero, mul_zero]
  congr 2
  have hcoc : C.ofQ y ∈ C.cocycles 0 := by
    rw [mem_cocycles_iff hC]
    intro p hp
    have h1 := hZ' _ ⟨p, hp, rfl⟩ y
    have h2 := sgn2_eq_one (mul_right_cancel₀ hy0 (h1.trans (one_mul _).symm))
    rw [dot_zcheck] at h2
    exact h2
  obtain ⟨yt, hyt, hytred⟩ := hnice.2 0 (C.ofQ y) hcoc
  have hMd : ∀ p q, Mq C bd4 φt p q - Mq C bd4 φt' p q =
      Mq C bd4 ((ihomR (liftComplex C bd4).dual (liftComplex C bd4)).bdMap Q) p q := by
    intro p q
    rw [hQeq]
    rfl
  have hsymD : ∀ p q, Mq C bd4 ((ihomR (liftComplex C bd4).dual (liftComplex C bd4)).bdMap Q) p q =
      Mq C bd4 ((ihomR (liftComplex C bd4).dual (liftComplex C bd4)).bdMap Q) q p := by
    intro p q
    rw [← hMd, ← hMd, Mq_symm C bd4 φt hsym p q, Mq_symm C bd4 φt' hsym' p q]
  have hex : ∀ q : C.Qubit, ∃ r, naive4 (y q) = yt q.1 + 2 * r := by
    intro q
    apply lift_eq
    rw [red2_naive4]
    exact ((congrFun hytred q.1).trans (ofQ_apply_q C y q)).symm
  choose r hr using hex
  have hyy : (fun q => naive4 (y q)) = (fun q : C.Qubit => yt q.1) + (2 : ZMod 4) • r := by
    funext q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hr q
  have hdiff : BQ (Mq C bd4 φt) (fun q => naive4 (y q)) (fun q => naive4 (y q)) -
      BQ (Mq C bd4 φt') (fun q => naive4 (y q)) (fun q => naive4 (y q)) =
      BQ (Mq C bd4 ((ihomR (liftComplex C bd4).dual (liftComplex C bd4)).bdMap Q))
        (fun q => naive4 (y q)) (fun q => naive4 (y q)) := by
    simp only [BQ, ← Finset.sum_sub_distrib, ← hMd]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    ring
  have hQdeg : Q ∈ (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).degSubmodule 1 := by
    have h := hQ1.1
    simpa using h
  have hd : ∀ m : C.ι, ∑ p : C.Qubit, yt p.1 * bd4 p.1 m = 0 := by
    intro m
    have h1 : (liftComplex C bd4).cobdMap yt = 0 := hyt.2
    have h3 : (liftComplex C bd4).cobdMap yt m = ∑ x : C.ι, yt x * bd4 x m := by
      show ∑ x : C.ι, bd4 x m * yt x = _
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    have h2 : ∑ x : C.ι, yt x * bd4 x m = 0 := by
      rw [← h3, h1]
      rfl
    exact (sum_deg0' C (fun x => yt x * bd4 x m) (fun x hx => by
      rw [hyt.1 x hx, zero_mul])).symm.trans h2
  have hzero : BQ (Mq C bd4 ((ihomR (liftComplex C bd4).dual (liftComplex C bd4)).bdMap Q))
      (fun q => naive4 (y q)) (fun q => naive4 (y q)) = 0 := by
    rw [hyy, QQ_two _ hsymD]
    have hb : ∀ p q : C.Qubit,
        Mq C bd4 ((ihomR (liftComplex C bd4).dual (liftComplex C bd4)).bdMap Q) p q =
          ∑ m : C.ι, bd4 p.1 m * Q (q.1, m) + ∑ m : C.ι, Q (m, p.1) * bd4 q.1 m := by
      intro p q
      show (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).bdMap Q (q.1, p.1) = _
      rw [ihomR_bdMap (liftComplex C bd4).dual (liftComplex C bd4) 1 Q hQdeg q.1 p.1, sgnZ_one]
      rw [neg_one_mul, sub_neg_eq_add]
      rfl
    simp only [BQ, hb, mul_add, add_mul, Finset.sum_add_distrib]
    have t1 : ∑ p : C.Qubit, ∑ q : C.Qubit, yt p.1 * (∑ m : C.ι, bd4 p.1 m * Q (q.1, m)) * yt q.1 = 0 := by
      have : ∀ p q : C.Qubit, yt p.1 * (∑ m : C.ι, bd4 p.1 m * Q (q.1, m)) * yt q.1 =
          ∑ m : C.ι, (yt p.1 * bd4 p.1 m) * (Q (q.1, m) * yt q.1) := by
        intro p q
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        ring
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun q _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      rw [← Finset.sum_mul, hd m, zero_mul]
    have t2 : ∑ p : C.Qubit, ∑ q : C.Qubit, yt p.1 * (∑ m : C.ι, Q (m, p.1) * bd4 q.1 m) * yt q.1 = 0 := by
      have : ∀ p q : C.Qubit, yt p.1 * (∑ m : C.ι, Q (m, p.1) * bd4 q.1 m) * yt q.1 =
          ∑ m : C.ι, (yt p.1 * Q (m, p.1)) * (yt q.1 * bd4 q.1 m) := by
        intro p q
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        ring
      simp only [this]
      refine Finset.sum_eq_zero (fun p _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      rw [← Finset.mul_sum, hd m, mul_zero]
    rw [t1, t2, add_zero]
  rw [hzero] at hdiff
  exact sub_eq_zero.mp hdiff

end Main

end CM26

open CM26 in
/-- **Theorem III.26** (Intra-block diagonal logical Clifford gates), arXiv:2609.02999v1,
pp. 30-31. -/
theorem solution (C : F2Complex) (bd4 : Matrix C.ι C.ι (ZMod 4))
    (hlift : IsZ4Lift C bd4) (hnice : IsNiceLift C bd4)
    (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (hφt : φt ∈ (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).cycles 0)
    (hsym : φt ∈ symSubcomplex (liftComplex C bd4) 0) :
    (∀ (a : C.Qubit → ZMod 2) (at' : C.ι → ZMod 4),
      at' ∈ (liftComplex C bd4).cocycles 0 → (fun x => red2 (at' x)) = C.ofQ a →
        grpComm (vS C bd4 φt) (xOp a) =
          iPow4 (-(∑ x, at' x * applyMapR φt at' x)) •
            zOp (C.toQ fun x => red2 (applyMapR φt at' x))) ∧
    Preserves (vS C bd4 φt) C.codeSpace ∧
    (∀ φt' : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4,
      φt' ∈ (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).cycles 0 →
      φt' ∈ symSubcomplex (liftComplex C bd4) 0 →
      (∃ Q ∈ symSubcomplex (liftComplex C bd4) 1,
        (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).bdMap Q = φt - φt') →
      ∀ v ∈ C.codeSpace, vS C bd4 φt *ᵥ v = vS C bd4 φt' *ᵥ v) := by
  have hC := isCC_of_lift C bd4 hlift
  refine ⟨fun a at' hat hred => part1 C bd4 φt hsym a at' hat hred,
    part2 C bd4 hC hlift φt hφt hsym, fun φt' _ hsym' hQ v hv => ?_⟩
  obtain ⟨Q, hQ1, hQeq⟩ := hQ
  exact part3 C bd4 hC hnice φt hsym φt' hsym' Q hQ1 hQeq v hv
