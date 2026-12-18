-- Prove2me | solution 1 for QSpeedupDepth.claim_9_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:51:29.78731+00:00
-- url     : https://prove2.me/submissions/a2c1424c-6207-4222-b477-535aa3eee246

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_e3.hex_a6.Def_QSpeedupDepth_Conjectures
import Definitions.hex_4c.hex_f3.Def_QSpeedupDepth_Restrictions
import Definitions.hex_21.hex_d5.Def_QMAvsQCMAH_DTree
import Theorems.hex_1d.hex_d4.Thm_QSpeedupDepth_claim_8_3
import Theorems.hex_f0.hex_4a.Thm_QSpeedupDepth_lemma_4_7

set_option autoImplicit false

open QSpeedupDepth

namespace C93

open Matrix ParallelQueryAlg
open scoped Kronecker

/-! ## Generic: matrices and isometries on `EuclideanSpace` -/

section LIE
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma norm_sq_eq {κ : Type} [Fintype κ] (w : EuclideanSpace ℂ κ) : ‖w‖ ^ 2 = ∑ b, ‖w b‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)]

lemma norm_sq_eq_dot {κ : Type} [Fintype κ] (f : κ → ℂ) :
    ((∑ b, ‖f b‖ ^ 2 : ℝ) : ℂ) = star f ⬝ᵥ f := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.conj_mul']

lemma unitary_dot (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) (f : ι → ℂ) :
    star (M *ᵥ f) ⬝ᵥ (M *ᵥ f) = star f ⬝ᵥ f := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose, hM, Matrix.vecMul_one]

/-- The linear isometry equivalence `w ↦ M w` of a unitary matrix. -/
noncomputable def lieOf (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun w := WithLp.toLp 2 (M *ᵥ WithLp.ofLp w)
  invFun w := WithLp.toLp 2 (Mᴴ *ᵥ WithLp.ofLp w)
  map_add' x y := by simp [Matrix.mulVec_add]
  map_smul' c x := by simp [Matrix.mulVec_smul]
  left_inv w := by
    simp only [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, WithLp.toLp_ofLp]
  right_inv w := by
    have hM' : M * Mᴴ = 1 := mul_eq_one_comm.mp hM
    simp only [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hM', Matrix.one_mulVec, WithLp.toLp_ofLp]
  norm_map' w := by
    have h1 := norm_sq_eq_dot (M *ᵥ WithLp.ofLp w)
    have h2 := norm_sq_eq_dot (WithLp.ofLp w)
    rw [unitary_dot M hM] at h1
    have h3 : (∑ b, ‖(M *ᵥ WithLp.ofLp w) b‖ ^ 2 : ℝ) = ∑ b, ‖(WithLp.ofLp w) b‖ ^ 2 := by
      exact_mod_cast h1.trans h2.symm
    have e1 : ‖(WithLp.toLp 2 (M *ᵥ WithLp.ofLp w) : EuclideanSpace ℂ ι)‖ ^ 2 =
        ∑ b, ‖(M *ᵥ WithLp.ofLp w) b‖ ^ 2 := norm_sq_eq _
    have e2 : ‖w‖ ^ 2 = ∑ b, ‖(WithLp.ofLp w) b‖ ^ 2 := norm_sq_eq w
    have e3 := e1.trans (h3.trans e2.symm)
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp e3

lemma lieOf_apply (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) (w : EuclideanSpace ℂ ι) (b : ι) :
    (lieOf M hM w) b = (M *ᵥ WithLp.ofLp w) b := rfl

/-- The matrix of a linear map on `EuclideanSpace`. -/
noncomputable def matOf (V : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun b b' => (V (EuclideanSpace.single b' 1)) b

lemma matOf_mulVec (V : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (w : EuclideanSpace ℂ ι) :
    matOf V *ᵥ WithLp.ofLp w = WithLp.ofLp (V w) := by
  have hw : w = ∑ b', (WithLp.ofLp w b') • EuclideanSpace.single b' (1 : ℂ) := by
    ext b
    simp [PiLp.single_apply, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw]
  ext b
  simp only [map_sum, map_smul, Matrix.mulVec, dotProduct, matOf, Matrix.of_apply]
  simp [Finset.sum_apply, mul_comm]

lemma matOf_unitary (V : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    (matOf V.toLinearEquiv.toLinearMap)ᴴ * matOf V.toLinearEquiv.toLinearMap = 1 := by
  ext b1 b2
  have h := V.inner_map_map (EuclideanSpace.single b1 (1 : ℂ)) (EuclideanSpace.single b2 1)
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h
  simp only [RCLike.inner_apply] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, matOf, Matrix.of_apply, Matrix.one_apply]
  have h2 : ∑ b, star ((V (EuclideanSpace.single b1 (1 : ℂ))) b) *
      (V (EuclideanSpace.single b2 (1 : ℂ))) b =
      (starRingEnd ℂ) 1 * (EuclideanSpace.single b2 (1 : ℂ)).ofLp b1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [RCLike.star_def, mul_comm]
  calc (∑ j, star ((V.toLinearEquiv.toLinearMap (EuclideanSpace.single b1 (1 : ℂ))).ofLp j) *
        (V.toLinearEquiv.toLinearMap (EuclideanSpace.single b2 (1 : ℂ))).ofLp j)
      = ∑ b, star ((V (EuclideanSpace.single b1 (1 : ℂ))) b) *
          (V (EuclideanSpace.single b2 (1 : ℂ))) b := rfl
    _ = (starRingEnd ℂ) 1 * (EuclideanSpace.single b2 (1 : ℂ)).ofLp b1 := h2
    _ = if b1 = b2 then 1 else 0 := by simp [PiLp.single_apply, eq_comm]

end LIE

section Norms
variable {N t d : ℕ}

lemma norm_oracle {anc : ℕ} (x : Cube N) (v : QState N t anc) : ‖oracle x v‖ = ‖v‖ := by
  have hph : ∀ b : QBasis N t anc, ‖phase x b‖ = 1 := by
    intro b
    unfold phase
    rw [norm_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs <;> simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [oracle, PiLp.toLp_apply, norm_mul, hph, one_mul]

lemma norm_preAux (A : ParallelQueryAlg N t d) (x : Cube N) :
    ∀ (j : ℕ) (h : j < d), ‖A.preAux x j h‖ = 1
  | 0, h => by
      simp only [preAux, LinearIsometryEquiv.norm_map]
      exact A.init_norm
  | j + 1, h => by
      simp only [preAux, LinearIsometryEquiv.norm_map, norm_oracle]
      exact norm_preAux A x j (Nat.lt_of_succ_lt h)

end Norms

/-! ## The restricted algorithm `A_π` on `N + L` bits -/

section Restricted
variable {N t : ℕ}

/-- Work register × (registers and ancilla of `A`) × a uniformly random salt. -/
abbrev ZB (N L anc : ℕ) := RegBasis (N + L) × (QBasis N 1 anc × Fin L)

/-- Base value of the work register. -/
def w0 (N L : ℕ) (hL : 1 ≤ L) : RegBasis (N + L) := (⟨0, by omega⟩, false)

/-- Where the work register points: the register of `A` if its index is free, the salt-indexed dummy
coordinate (with bit `0`) if its index is fixed by `π`. -/
def gR {anc L : ℕ} (π : Restr N) (b : QBasis N 1 anc) (s : Fin L) : RegBasis (N + L) :=
  match π (b.1 0).1 with
  | none => (Fin.castAdd L (b.1 0).1, (b.1 0).2)
  | some _ => (Fin.natAdd N s, false)

/-- Load the work register: swap `w0` with `gR`. -/
def loadE {anc L : ℕ} (hL : 1 ≤ L) (π : Restr N) : ZB N L anc ≃ ZB N L anc where
  toFun z := (Equiv.swap (w0 N L hL) (gR π z.2.1 z.2.2) z.1, z.2)
  invFun z := (Equiv.swap (w0 N L hL) (gR π z.2.1 z.2.2) z.1, z.2)
  left_inv z := by simp
  right_inv z := by simp

lemma loadE_apply {anc L : ℕ} (hL : 1 ≤ L) (π : Restr N) (z : ZB N L anc) :
    loadE hL π z = (Equiv.swap (w0 N L hL) (gR π z.2.1 z.2.2) z.1, z.2) := rfl

lemma loadE_symm_apply {anc L : ℕ} (hL : 1 ≤ L) (π : Restr N) (z : ZB N L anc) :
    (loadE hL π).symm z = (Equiv.swap (w0 N L hL) (gR π z.2.1 z.2.2) z.1, z.2) := rfl

/-- The phase of the fixed coordinates: `(-1)^{v_i β}` if `π i = some v_i`. -/
def phs {anc : ℕ} (π : Restr N) (b : QBasis N 1 anc) : ℂ :=
  match π (b.1 0).1 with
  | none => 1
  | some v => if (v && (b.1 0).2) then -1 else 1

lemma phs_sq {anc : ℕ} (π : Restr N) (b : QBasis N 1 anc) : star (phs π b) * phs π b = 1 := by
  unfold phs
  split
  · simp
  · split_ifs <;> simp

noncomputable def Dop {anc L : ℕ} (π : Restr N) :
    EuclideanSpace ℂ (ZB N L anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZB N L anc) :=
  lieOf (Matrix.diagonal fun z : ZB N L anc => phs π z.2.1) (by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext z
    exact phs_sq π z.2.1)

lemma Dop_apply {anc L : ℕ} (π : Restr N) (h : EuclideanSpace ℂ (ZB N L anc)) (z : ZB N L anc) :
    (Dop π h) z = phs π z.2.1 * h z := by
  rw [Dop, lieOf_apply, Matrix.mulVec_diagonal]

/-- `1 ⊗ V ⊗ 1` on the big space. -/
noncomputable def tildeU {anc L : ℕ} (V : QState N 1 anc ≃ₗᵢ[ℂ] QState N 1 anc) :
    EuclideanSpace ℂ (ZB N L anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZB N L anc) :=
  lieOf ((1 : Matrix (RegBasis (N + L)) (RegBasis (N + L)) ℂ) ⊗ₖ
      (matOf V.toLinearEquiv.toLinearMap ⊗ₖ (1 : Matrix (Fin L) (Fin L) ℂ))) (by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, conjTranspose_one, conjTranspose_one, one_mul, one_mul,
      matOf_unitary, Matrix.one_kronecker_one, Matrix.one_kronecker_one])

/-- `|w0⟩ ⊗ ψ ⊗ (uniform salt)`. -/
noncomputable def embR {anc L : ℕ} (hL : 1 ≤ L) (ψ : QState N 1 anc) : EuclideanSpace ℂ (ZB N L anc) :=
  WithLp.toLp 2 (fun z => if z.1 = w0 N L hL then ψ z.2.1 * ((Real.sqrt L)⁻¹ : ℝ) else 0)

lemma embR_apply {anc L : ℕ} (hL : 1 ≤ L) (ψ : QState N 1 anc) (z : ZB N L anc) :
    embR hL ψ z = if z.1 = w0 N L hL then ψ z.2.1 * ((Real.sqrt L)⁻¹ : ℝ) else 0 := rfl

lemma tildeU_embR {anc L : ℕ} (hL : 1 ≤ L) (V : QState N 1 anc ≃ₗᵢ[ℂ] QState N 1 anc)
    (ψ : QState N 1 anc) : tildeU V (embR hL ψ) = embR hL (V ψ) := by
  ext z
  rw [tildeU, lieOf_apply]
  have hV := congrFun (matOf_mulVec V.toLinearEquiv.toLinearMap ψ) z.2.1
  simp only [Matrix.mulVec, dotProduct] at hV ⊢
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (w0 N L hL)]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, embR_apply, if_true]
    by_cases hz : z.1 = w0 N L hL
    · simp only [hz, if_true, one_mul]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single z.2.2]
      · simp only [if_true, mul_one]
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, hV]
        rfl
      · intro s _ hs
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [Ne.symm hs]
      · simp
    · simp [hz]
  · intro w _ hw
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [embR_apply, hw]
  · simp

lemma norm_embR {anc L : ℕ} (hL : 1 ≤ L) (ψ : QState N 1 anc) : ‖embR (L := L) hL ψ‖ = ‖ψ‖ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h : ‖embR (L := L) hL ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    have e : ∑ z : ZB N L anc, ‖embR hL ψ z‖ ^ 2 =
        ∑ w : RegBasis (N + L), ∑ r : QBasis N 1 anc × Fin L, ‖embR hL ψ (w, r)‖ ^ 2 :=
      Fintype.sum_prod_type _
    rw [e, Finset.sum_eq_single (w0 N L hL)]
    · simp only [embR_apply, if_true, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, inv_pow, Real.sq_sqrt hL'.le]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      field_simp
    · intro w _ hw
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [embR_apply, hw]
    · simp
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp h

noncomputable def permE {κ : Type} [Fintype κ] (σ : κ ≃ κ) :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ

lemma permE_apply {κ : Type} [Fintype κ] (σ : κ ≃ κ) (h : EuclideanSpace ℂ κ) (z : κ) :
    (permE σ h) z = h (σ.symm z) := rfl

lemma permE_permE_symm {κ : Type} [Fintype κ] (σ : κ ≃ κ) (h : EuclideanSpace ℂ κ) :
    permE σ.symm (permE σ h) = h := by
  ext z
  rw [permE_apply, permE_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

noncomputable def ancR (N L anc : ℕ) : ℕ := Fintype.card (QBasis N 1 anc × Fin L)

noncomputable def tauR (N L anc : ℕ) : QBasis (N + L) 1 (ancR N L anc) ≃ ZB N L anc :=
  Equiv.prodCongr (Equiv.funUnique (Fin 1) (RegBasis (N + L)))
    (Fintype.equivFin (QBasis N 1 anc × Fin L)).symm

noncomputable def T0R (N L anc : ℕ) :
    QState (N + L) 1 (ancR N L anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZB N L anc) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (tauR N L anc)

lemma T0R_apply (N L anc : ℕ) (v : QState (N + L) 1 (ancR N L anc)) (z : ZB N L anc) :
    (T0R N L anc v) z = v ((tauR N L anc).symm z) := rfl

lemma T0R_apply' (N L anc : ℕ) (v : QState (N + L) 1 (ancR N L anc))
    (b : QBasis (N + L) 1 (ancR N L anc)) : v b = (T0R N L anc v) (tauR N L anc b) := by
  rw [T0R_apply, Equiv.symm_apply_apply]

/-- One-register phase of the oracle on `N + L` bits. -/
def phR {L : ℕ} (y : Cube (N + L)) (r : RegBasis (N + L)) : ℂ := if (y r.1 && r.2) then -1 else 1

lemma T0R_oracle {anc L : ℕ} (y : Cube (N + L)) (v : QState (N + L) 1 (ancR N L anc)) :
    T0R N L anc (oracle y v) = WithLp.toLp 2 (fun z => phR y z.1 * T0R N L anc v z) := by
  ext z
  rw [T0R_apply]
  simp only [oracle, PiLp.toLp_apply, phase]
  rw [Fin.prod_univ_one]
  rfl

/-- The input seen by `A`: the first `N` bits, with `π` applied. -/
def xR {L : ℕ} (π : Restr N) (y : Cube (N + L)) : Cube N := π.apply (fun i => y (Fin.castAdd L i))

lemma oracle_load {anc L : ℕ} (hL : 1 ≤ L) (π : Restr N) (y : Cube (N + L)) (ψ : QState N 1 anc) :
    Dop π (WithLp.toLp 2 (fun z => phR y z.1 * (permE (loadE hL π) (embR hL ψ)) z)) =
      permE (loadE hL π) (embR hL (oracle (xR π y) ψ)) := by
  ext z
  obtain ⟨w, b, s⟩ := z
  rw [Dop_apply]
  simp only [PiLp.toLp_apply, permE_apply, loadE_symm_apply, embR_apply]
  by_cases hw : w = gR π b s
  · subst hw
    simp only [Equiv.swap_apply_right, if_true, oracle, PiLp.toLp_apply, phase, Fin.prod_univ_one]
    have key : phs π b * phR y (gR π b s) =
        (if (xR π y (b.1 0).1 && (b.1 0).2) then -1 else 1) := by
      unfold phs gR phR xR Restr.apply
      rcases hπ : π (b.1 0).1 with _ | v <;> simp [hπ]
    rw [← key]
    ring
  · have hne : Equiv.swap (w0 N L hL) (gR π b s) w ≠ w0 N L hL := by
      rw [Ne, Equiv.swap_apply_eq_iff]
      exact hw
    simp [hne]

noncomputable def slR {anc L : ℕ} (hL : 1 ≤ L) (h : EuclideanSpace ℂ (ZB N L anc)) : QState N 1 anc :=
  WithLp.toLp 2 (fun b => ∑ s : Fin L, h (w0 N L hL, (b, s)) * ((Real.sqrt L)⁻¹ : ℝ))

lemma slR_embR {anc L : ℕ} (hL : 1 ≤ L) (ψ : QState N 1 anc) : slR hL (embR (L := L) hL ψ) = ψ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  ext b
  simp only [slR, embR_apply, PiLp.toLp_apply, if_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← Complex.ofReal_mul,
    ← mul_inv, Real.mul_self_sqrt hL'.le]
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL'.ne'
  have : (L : ℂ) * ((L : ℝ)⁻¹ : ℝ) = 1 := by
    push_cast
    field_simp
  calc (L : ℂ) * (ψ b * (((L : ℝ))⁻¹ : ℝ)) = ψ b * ((L : ℂ) * (((L : ℝ))⁻¹ : ℝ)) := by ring
    _ = ψ b := by rw [this, mul_one]

lemma slice_sq_le {anc L : ℕ} (hL : 1 ≤ L) (h : EuclideanSpace ℂ (ZB N L anc)) :
    ∑ b : QBasis N 1 anc, ∑ s : Fin L, ‖h (w0 N L hL, (b, s))‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  rw [norm_sq_eq]
  have e : ∑ z : ZB N L anc, ‖h z‖ ^ 2 =
      ∑ w : RegBasis (N + L), ∑ r : QBasis N 1 anc × Fin L, ‖h (w, r)‖ ^ 2 :=
    Fintype.sum_prod_type _
  have e2 : ∑ b : QBasis N 1 anc, ∑ s : Fin L, ‖h (w0 N L hL, (b, s))‖ ^ 2 =
      ∑ r : QBasis N 1 anc × Fin L, ‖h (w0 N L hL, r)‖ ^ 2 :=
    (Fintype.sum_prod_type' (fun b s => ‖h (w0 N L hL, (b, s))‖ ^ 2)).symm
  rw [e, e2]
  exact Finset.single_le_sum (f := fun w => ∑ r : QBasis N 1 anc × Fin L, ‖h (w, r)‖ ^ 2)
    (fun w _ => Finset.sum_nonneg fun r _ => sq_nonneg _) (Finset.mem_univ _)

lemma slR_apply_sq_le {anc L : ℕ} (hL : 1 ≤ L) (h : EuclideanSpace ℂ (ZB N L anc))
    (b : QBasis N 1 anc) : ‖(slR hL h) b‖ ^ 2 ≤ ∑ s : Fin L, ‖h (w0 N L hL, (b, s))‖ ^ 2 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  show ‖∑ s : Fin L, h (w0 N L hL, (b, s)) * ((Real.sqrt L)⁻¹ : ℝ)‖ ^ 2 ≤ _
  have h2 : ‖∑ s : Fin L, h (w0 N L hL, (b, s)) * ((Real.sqrt L)⁻¹ : ℝ)‖ ≤
      ∑ s : Fin L, ‖h (w0 N L hL, (b, s))‖ * (Real.sqrt L)⁻¹ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L)))
    (f := fun s => ‖h (w0 N L hL, (b, s))‖ * (Real.sqrt L)⁻¹)
  have h5 : ((Finset.univ : Finset (Fin L)).card : ℝ) *
      ∑ s ∈ Finset.univ, (‖h (w0 N L hL, (b, s))‖ * (Real.sqrt L)⁻¹) ^ 2 =
      ∑ s : Fin L, ‖h (w0 N L hL, (b, s))‖ ^ 2 := by
    rw [Finset.card_univ, Fintype.card_fin]
    simp_rw [mul_pow, inv_pow, Real.sq_sqrt hL'.le]
    rw [← Finset.sum_mul]
    field_simp
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h3.trans h5.le)

lemma norm_slR_le {anc L : ℕ} (hL : 1 ≤ L) (h : EuclideanSpace ℂ (ZB N L anc)) :
    ‖slR hL h‖ ≤ ‖h‖ := by
  have key : ‖slR hL h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [norm_sq_eq (slR hL h)]
    exact (Finset.sum_le_sum fun b _ => slR_apply_sq_le hL h b).trans (slice_sq_le hL h)
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num) |>.mp key

noncomputable def embRL {anc L : ℕ} (hL : 1 ≤ L) : QState N 1 anc →ₗ[ℂ] EuclideanSpace ℂ (ZB N L anc) where
  toFun := embR hL
  map_add' u v := by
    ext z
    simp only [embR_apply, PiLp.add_apply]
    split_ifs <;> simp [add_mul]
  map_smul' c u := by
    ext z
    simp only [embR_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp [mul_assoc]

noncomputable def slRL {anc L : ℕ} (hL : 1 ≤ L) : EuclideanSpace ℂ (ZB N L anc) →ₗ[ℂ] QState N 1 anc where
  toFun := slR hL
  map_add' u v := by
    ext b
    simp [slR, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext b
    simp [slR, Finset.mul_sum, mul_assoc]

noncomputable def M0R (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L) :
    QState (N + L) 1 (ancR N L A.anc) →ₗ[ℂ] QState (N + L) 1 (ancR N L A.anc) :=
  (T0R N L A.anc).symm.toLinearEquiv.toLinearMap ∘ₗ embRL hL ∘ₗ A.M0 ∘ₗ slRL hL ∘ₗ
    (permE (loadE hL π).symm).toLinearEquiv.toLinearMap ∘ₗ (Dop π).toLinearEquiv.toLinearMap ∘ₗ
    (T0R N L A.anc).toLinearEquiv.toLinearMap

lemma M0R_apply (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L)
    (v : QState (N + L) 1 (ancR N L A.anc)) :
    M0R A π L hL v = (T0R N L A.anc).symm (embR hL (A.M0 (slR hL
      (permE (loadE hL π).symm (Dop π (T0R N L A.anc v)))))) := rfl

noncomputable def Ustep (A : ParallelQueryAlg N 1 t) (π : Restr N) {L : ℕ} (hL : 1 ≤ L) (r : ℕ)
    (hr : r < t) : EuclideanSpace ℂ (ZB N L A.anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZB N L A.anc) :=
  if r = 0 then (tildeU (A.U ⟨r, hr⟩)).trans (permE (loadE hL π))
  else (Dop π).trans ((permE (loadE hL π).symm).trans ((tildeU (A.U ⟨r, hr⟩)).trans
    (permE (loadE hL π))))

/-- The restricted algorithm `A_π` (fixed coordinates answered internally, dummy queries spread over
`L` extra coordinates). -/
noncomputable def piAlg (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L) :
    ParallelQueryAlg (N + L) 1 t where
  anc := ancR N L A.anc
  init := (T0R N L A.anc).symm (embR hL A.init)
  init_norm := by rw [LinearIsometryEquiv.norm_map, norm_embR, A.init_norm]
  U := fun r => ((T0R N L A.anc).trans (Ustep A π hL r.val r.isLt)).trans (T0R N L A.anc).symm
  M0 := M0R A π L hL
  M0_contr := fun v => by
    rw [M0R_apply, LinearIsometryEquiv.norm_map, norm_embR]
    calc _ ≤ ‖slR hL (permE (loadE hL π).symm (Dop π (T0R N L A.anc v)))‖ := A.M0_contr _
      _ ≤ ‖permE (loadE hL π).symm (Dop π (T0R N L A.anc v))‖ := norm_slR_le hL _
      _ = ‖v‖ := by
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

lemma pi_U_apply (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L) (j : Fin t)
    (v : QState (N + L) 1 (ancR N L A.anc)) :
    T0R N L A.anc ((piAlg A π L hL).U j v) = Ustep A π hL j.val j.isLt (T0R N L A.anc v) := by
  show T0R N L A.anc ((T0R N L A.anc).symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma pi_oracle_step (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L)
    (y : Cube (N + L)) (w : QState (N + L) 1 (ancR N L A.anc)) (ψ : QState N 1 A.anc)
    (hw : T0R N L A.anc w = permE (loadE hL π) (embR hL ψ)) :
    Dop π (T0R N L A.anc (oracle y w)) = permE (loadE hL π) (embR hL (oracle (xR π y) ψ)) := by
  rw [T0R_oracle, hw]
  exact oracle_load hL π y ψ

lemma piAlg_preAux (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L)
    (y : Cube (N + L)) : ∀ (j : ℕ) (h : j < t),
      T0R N L A.anc ((piAlg A π L hL).preAux y j h) =
        permE (loadE hL π) (embR hL (A.preAux (xR π y) j h))
  | 0, h => by
      simp only [preAux]
      refine (pi_U_apply A π L hL ⟨0, h⟩ _).trans ?_
      show Ustep A π hL 0 h (T0R N L A.anc ((T0R N L A.anc).symm (embR hL A.init))) = _
      rw [LinearIsometryEquiv.apply_symm_apply, Ustep, if_pos rfl, LinearIsometryEquiv.trans_apply,
        tildeU_embR]
  | j + 1, h => by
      simp only [preAux]
      have IH := piAlg_preAux A π L hL y j (Nat.lt_of_succ_lt h)
      have hO := pi_oracle_step A π L hL y _ _ IH
      refine (pi_U_apply A π L hL ⟨j + 1, h⟩ _).trans ?_
      show Ustep A π hL (j + 1) h (T0R N L A.anc (oracle y ((piAlg A π L hL).preAux y j _))) = _
      rw [Ustep, if_neg (Nat.succ_ne_zero j)]
      simp only [LinearIsometryEquiv.trans_apply]
      rw [hO, permE_permE_symm, tildeU_embR]

lemma piAlg_acc (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L) (ht : 1 ≤ t)
    (y : Cube (N + L)) : (piAlg A π L hL).acc y = A.acc (xR π y) := by
  have IH := piAlg_preAux A π L hL y (t - 1) (by omega)
  have hO := pi_oracle_step A π L hL y _ _ IH
  have hfin : (piAlg A π L hL).finalState y =
      oracle y ((piAlg A π L hL).preAux y (t - 1) (by omega)) := by
    unfold finalState
    rw [if_pos ht]
    unfold psi
    rw [dif_pos ⟨ht, le_refl _⟩]
  have hAfin : A.finalState (xR π y) = oracle (xR π y) (A.preAux (xR π y) (t - 1) (by omega)) := by
    unfold finalState
    rw [if_pos ht]
    unfold psi
    rw [dif_pos ⟨ht, le_refl _⟩]
  unfold acc
  show ‖(T0R N L A.anc).symm (embR hL (A.M0 (slR hL (permE (loadE hL π).symm
    (Dop π (T0R N L A.anc ((piAlg A π L hL).finalState y)))))))‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, norm_embR]
  have h2 : slR hL (permE (loadE hL π).symm (Dop π (T0R N L A.anc ((piAlg A π L hL).finalState y)))) =
      A.finalState (xR π y) := by
    have e1 : Dop π (T0R N L A.anc ((piAlg A π L hL).finalState y)) =
        permE (loadE hL π) (embR hL (oracle (xR π y) (A.preAux (xR π y) (t - 1) (by omega)))) := by
      rw [hfin]
      exact hO
    rw [e1, permE_permE_symm, slR_embR, hAfin]
  rw [h2]

lemma mem_qset_one {anc M : ℕ} (b : QBasis M 1 anc) (j : Fin M) : j ∈ qset b ↔ (b.1 0).1 = j := by
  simp only [qset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    rwa [Subsingleton.elim k 0] at hk
  · intro h
    exact ⟨0, h⟩

lemma piAlg_psi_sq (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L) (r : ℕ)
    (y : Cube (N + L)) (b' : QBasis (N + L) 1 (piAlg A π L hL).anc) :
    ‖(piAlg A π L hL).psi r y b'‖ ^ 2 =
      (fun z : ZB N L A.anc => if z.1 = gR π z.2.1 z.2.2 then
        ‖(A.psi r (xR π y)) z.2.1‖ ^ 2 / L else 0) (tauR N L A.anc b') := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  by_cases hr : 1 ≤ r ∧ r ≤ t
  · have h1 : (piAlg A π L hL).psi r y = (piAlg A π L hL).preAux y (r - 1) (by omega) := by
      unfold psi; rw [dif_pos hr]
    have h2 : A.psi r (xR π y) = A.preAux (xR π y) (r - 1) (by omega) := by
      unfold psi; rw [dif_pos hr]
    rw [h1, h2]
    have IH := piAlg_preAux A π L hL y (r - 1) (by omega)
    have e : ((piAlg A π L hL).preAux y (r - 1) (by omega)) b' =
        (permE (loadE hL π) (embR hL (A.preAux (xR π y) (r - 1) (by omega)))) (tauR N L A.anc b') := by
      rw [← IH]
      exact T0R_apply' N L A.anc _ b'
    rw [e, permE_apply, loadE_symm_apply, embR_apply]
    obtain ⟨w, b, s⟩ := tauR N L A.anc b'
    simp only
    by_cases hw : w = gR π b s
    · subst hw
      simp only [Equiv.swap_apply_right, if_true, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, inv_pow, Real.sq_sqrt hL'.le]
      field_simp
    · have hne : Equiv.swap (w0 N L hL) (gR π b s) w ≠ w0 N L hL := by
        rw [Ne, Equiv.swap_apply_eq_iff]; exact hw
      simp [hne, hw]
  · have h1 : (piAlg A π L hL).psi r y = 0 := by unfold psi; rw [dif_neg hr]
    have h2 : A.psi r (xR π y) = 0 := by unfold psi; rw [dif_neg hr]
    rw [h1, h2]
    have e : ((0 : QState (N + L) 1 (piAlg A π L hL).anc) b') = 0 := rfl
    rw [e]
    simp

lemma piAlg_w (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L) (j : Fin (N + L))
    (r : ℕ) (y : Cube (N + L)) :
    (piAlg A π L hL).w j r y = ∑ b : QBasis N 1 A.anc, ∑ s : Fin L,
      (if (gR π b s).1 = j then ‖(A.psi r (xR π y)) b‖ ^ 2 / L else 0) := by
  unfold w
  rw [Finset.sum_filter]
  have h1 : ∀ b' : QBasis (N + L) 1 (piAlg A π L hL).anc,
      (if j ∈ qset b' then ‖(piAlg A π L hL).psi r y b'‖ ^ 2 else 0) =
      (fun z : ZB N L A.anc => if z.1.1 = j then (if z.1 = gR π z.2.1 z.2.2 then
        ‖(A.psi r (xR π y)) z.2.1‖ ^ 2 / L else 0) else 0) (tauR N L A.anc b') := by
    intro b'
    simp only [mem_qset_one]
    rw [piAlg_psi_sq]
    rfl
  rw [Fintype.sum_congr _ _ h1]
  refine (Fintype.sum_equiv (tauR N L A.anc) _ (fun z : ZB N L A.anc => if z.1.1 = j then
    (if z.1 = gR π z.2.1 z.2.2 then ‖(A.psi r (xR π y)) z.2.1‖ ^ 2 / L else 0) else 0)
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (gR π b s)]
  · simp
  · intro w _ hw
    simp [hw]
  · simp

lemma castAdd_ne_natAdd' {L : ℕ} (i : Fin N) (s : Fin L) : Fin.castAdd L i ≠ Fin.natAdd N s := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma gR_fst_free {anc L : ℕ} (π : Restr N) (b : QBasis N 1 anc) (s : Fin L) (i : Fin N)
    (hi : π i = none) : (gR π b s).1 = Fin.castAdd L i ↔ (b.1 0).1 = i := by
  unfold gR
  rcases hπ : π (b.1 0).1 with _ | v
  · simp only
    constructor
    · intro h; exact Fin.castAdd_injective _ _ h
    · intro h; rw [h]
  · simp only
    constructor
    · intro h; exact absurd h.symm (castAdd_ne_natAdd' i s)
    · intro h; rw [h] at hπ; rw [hπ] at hi; exact absurd hi (by simp)

lemma gR_fst_other {anc L : ℕ} (π : Restr N) (b : QBasis N 1 anc) (s : Fin L) (j : Fin (N + L))
    (hj : ∀ i, π i = none → j ≠ Fin.castAdd L i) :
    (gR π b s).1 = j → ∃ l : Fin L, j = Fin.natAdd N l ∧ s = l := by
  unfold gR
  rcases hπ : π (b.1 0).1 with _ | v
  · simp only
    intro h
    exact absurd h.symm (hj _ hπ)
  · simp only
    intro h
    exact ⟨s, h.symm, rfl⟩

lemma piAlg_w_free (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L) (i : Fin N)
    (hi : π i = none) (r : ℕ) (y : Cube (N + L)) :
    (piAlg A π L hL).w (Fin.castAdd L i) r y = A.w i r (xR π y) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [piAlg_w]
  unfold w
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [gR_fst_free π b _ i hi, mem_qset_one]
  split_ifs with h
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp

lemma piAlg_w_other (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L)
    (j : Fin (N + L)) (hj : ∀ i, π i = none → j ≠ Fin.castAdd L i) (r : ℕ) (y : Cube (N + L)) :
    (piAlg A π L hL).w j r y ≤ 1 / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [piAlg_w]
  have hpsi : ∑ b, ‖(A.psi r (xR π y)) b‖ ^ 2 ≤ 1 := by
    have h := norm_sq_eq (A.psi r (xR π y))
    have h2 : ‖A.psi r (xR π y)‖ ≤ 1 := by
      unfold psi
      split_ifs
      · exact (norm_preAux A _ _ _).le
      · simp
    rw [← h]
    have h0 := norm_nonneg (A.psi r (xR π y))
    nlinarith
  calc ∑ b, ∑ s : Fin L, (if (gR π b s).1 = j then ‖(A.psi r (xR π y)) b‖ ^ 2 / L else 0)
      ≤ ∑ b, ‖(A.psi r (xR π y)) b‖ ^ 2 / L := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hex : ∃ l : Fin L, j = Fin.natAdd N l
        · obtain ⟨l, hl⟩ := hex
          rw [Finset.sum_eq_single l]
          · split_ifs
            · exact le_refl _
            · positivity
          · intro s _ hs
            rw [if_neg]
            intro h
            obtain ⟨l', hl', hs'⟩ := gR_fst_other π b s j hj h
            rw [hl] at hl'
            have := Fin.natAdd_injective _ _ hl'
            exact hs (hs'.trans this.symm)
          · simp
        · rw [Finset.sum_eq_zero]
          · positivity
          · intro s _
            rw [if_neg]
            intro h
            obtain ⟨l', hl', _⟩ := gR_fst_other π b s j hj h
            exact hex ⟨l', hl'⟩
    _ = (∑ b, ‖(A.psi r (xR π y)) b‖ ^ 2) / L := by rw [Finset.sum_div]
    _ ≤ 1 / L := div_le_div_of_nonneg_right hpsi hL'.le

end Restricted

/-! ## Averaging over the inputs of `A_π` -/

section Fiber
variable {N : ℕ}

lemma apply_consistent (π : Restr N) (x : Cube N) : π.Consistent (π.apply x) := by
  unfold Restr.Consistent Restr.apply
  funext i
  cases π i <;> simp

def shiftY {L : ℕ} (d : Cube N) (y : Cube (N + L)) : Cube (N + L) :=
  fun j => xor (y j) (if h : j.val < N then d ⟨j.val, h⟩ else false)

lemma shiftY_shiftY {L : ℕ} (d : Cube N) (y : Cube (N + L)) : shiftY d (shiftY d y) = y := by
  funext j
  unfold shiftY
  simp [Bool.xor_assoc]

lemma xR_shiftY {L : ℕ} (π : Restr N) (x x' : Cube N) (hx' : π.Consistent x') (y : Cube (N + L))
    (hy : xR π y = x) : xR π (shiftY (fun i => xor (x i) (x' i)) y) = x' := by
  funext i
  have hyi := congrFun hy i
  have hx'i := congrFun hx' i
  unfold xR Restr.apply at hyi ⊢
  unfold Restr.apply at hx'i
  unfold shiftY
  beta_reduce
  have hlt : (Fin.castAdd L i).val < N := by simp
  rw [dif_pos hlt]
  have heta : (⟨(Fin.castAdd L i).val, hlt⟩ : Fin N) = i := Fin.ext (by simp)
  rw [heta]
  cases hπ : π i with
  | none =>
    simp only [hπ, Option.getD_none] at hyi hx'i ⊢
    rw [hyi]
    cases x i <;> cases x' i <;> rfl
  | some v =>
    simp only [hπ, Option.getD_some] at hyi hx'i ⊢
    exact hx'i

lemma fiber_card_eq {L : ℕ} (π : Restr N) (x x' : Cube N) (hx : π.Consistent x)
    (hx' : π.Consistent x') :
    (Finset.univ.filter (fun y : Cube (N + L) => xR π y = x)).card =
      (Finset.univ.filter (fun y : Cube (N + L) => xR π y = x')).card := by
  have hcomm : (fun i => xor (x' i) (x i)) = (fun i => xor (x i) (x' i)) :=
    funext fun i => Bool.xor_comm _ _
  apply Finset.card_nbij' (shiftY (fun i => xor (x i) (x' i))) (shiftY (fun i => xor (x i) (x' i)))
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
    exact xR_shiftY π x x' hx' y hy
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
    have := xR_shiftY π x' x hx y hy
    rwa [hcomm] at this
  · intro y _
    exact shiftY_shiftY _ y
  · intro y _
    exact shiftY_shiftY _ y

open Classical in
lemma avg_xR {L : ℕ} (π : Restr N) (G : Cube N → ℝ) :
    (∑ y : Cube (N + L), G (xR π y)) / 2 ^ (N + L) =
      (∑ x ∈ Finset.univ.filter (fun x : Cube N => π.Consistent x), G x) /
        ((Finset.univ.filter (fun x : Cube N => π.Consistent x)).card : ℝ) := by
  classical
  set cons := Finset.univ.filter (fun x : Cube N => π.Consistent x) with hcons
  set x0 := π.apply (fun _ => false) with hx0def
  set K := (Finset.univ.filter (fun y : Cube (N + L) => xR π y = x0)).card with hKdef
  have hK : ∀ x ∈ cons, (Finset.univ.filter (fun y : Cube (N + L) => xR π y = x)).card = K := by
    intro x hx
    have hx' : π.Consistent x := by
      simpa [hcons] using hx
    exact fiber_card_eq π x x0 hx' (apply_consistent π _)
  have hmaps : ∀ y ∈ (Finset.univ : Finset (Cube (N + L))), xR π y ∈ cons := by
    intro y _
    simp only [hcons, Finset.mem_filter, Finset.mem_univ, true_and]
    exact apply_consistent π _
  have hsum : ∀ F : Cube N → ℝ, ∑ y : Cube (N + L), F (xR π y) = (K : ℝ) * ∑ x ∈ cons, F x := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_const, hK x hx, nsmul_eq_mul]
  have htot : (2 : ℝ) ^ (N + L) = K * cons.card := by
    have h1 := hsum (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [← h1]
    simp [Finset.card_univ]
  have h2pos : (0 : ℝ) < 2 ^ (N + L) := by positivity
  have hKpos : (0 : ℝ) < K := by
    rcases (Nat.cast_nonneg K : (0 : ℝ) ≤ K).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at htot; linarith
  have hcpos : (0 : ℝ) < cons.card := by
    rcases (Nat.cast_nonneg cons.card : (0 : ℝ) ≤ cons.card).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at htot; linarith
  rw [hsum G, htot]
  field_simp

end Fiber

section RestrictedWeights
variable {N t : ℕ}

lemma piAlg_EW_free (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L) (i : Fin N)
    (hi : π i = none) : (piAlg A π L hL).EW (Fin.castAdd L i) = A.Wpi π i := by
  unfold EW EX W
  simp only [piAlg_w_free A π L hL i hi]
  rw [avg_xR π (fun x => ∑ r ∈ Finset.Icc 1 t, A.w i r x)]
  unfold Wpi
  rw [if_neg (by simp [hi])]
  rfl

lemma piAlg_EW_other (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L)
    (j : Fin (N + L)) (hj : ∀ i, π i = none → j ≠ Fin.castAdd L i) :
    (piAlg A π L hL).EW j ≤ t / L := by
  unfold EW EX W
  have h2 : (0 : ℝ) < 2 ^ (N + L) := by positivity
  rw [div_le_iff₀ h2]
  calc ∑ y, ∑ r ∈ Finset.Icc 1 t, (piAlg A π L hL).w j r y
      ≤ ∑ _y : Cube (N + L), ∑ _r ∈ Finset.Icc 1 t, (1 / L : ℝ) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun r _ => piAlg_w_other A π L hL j hj r y
    _ = t / L * 2 ^ (N + L) := by
        simp [Finset.card_univ]
        ring

open Classical in
lemma piAlg_devProb (A : ParallelQueryAlg N 1 t) (π : Restr N) (L : ℕ) (hL : 1 ≤ L) (ht : 1 ≤ t)
    (ε : ℝ) : (piAlg A π L hL).devProb ε =
      (∑ x ∈ Finset.univ.filter (fun x : Cube N => π.Consistent x),
        (if ε ≤ |A.acc x - EX (piAlg A π L hL).acc| then (1 : ℝ) else 0)) /
        ((Finset.univ.filter (fun x : Cube N => π.Consistent x)).card : ℝ) := by
  classical
  rw [← avg_xR π (fun x => if ε ≤ |A.acc x - EX (piAlg A π L hL).acc| then (1 : ℝ) else 0)]
  unfold devProb prX
  rw [Finset.card_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [piAlg_acc A π L hL ht]

end RestrictedWeights

/-! ## Decision trees: relabelling leaves by the path restriction -/

section Tree
variable {N : ℕ}

open QMAvsQCMAH

/-- Relabel the leaves of `T` by `m (f π)`, where `π` is the path restriction. -/
def relabAux (m : Restr N → ℝ) : (Restr N → Restr N) → DTree (Fin N) Unit → DTree (Fin N) ℝ
  | f, .leaf _ => .leaf (m (f (Restr.empty N)))
  | f, .node i k => .node i (fun b => relabAux m (fun π => f (Restr.extend π i b)) (k b))

lemma relabAux_eval (m : Restr N → ℝ) :
    ∀ (T : DTree (Fin N) Unit) (f : Restr N → Restr N) (x : Cube N),
      (relabAux m f T).eval x = m (f (treePath T x))
  | .leaf _, f, x => rfl
  | .node i k, f, x => by
      show (relabAux m (fun π => f (Restr.extend π i (x i))) (k (x i))).eval x = _
      rw [relabAux_eval m (k (x i))]
      rfl

lemma relabAux_depth (m : Restr N → ℝ) :
    ∀ (T : DTree (Fin N) Unit) (f : Restr N → Restr N), (relabAux m f T).depth = T.depth
  | .leaf _, f => rfl
  | .node i k, f => by
      show max (relabAux m _ (k false)).depth (relabAux m _ (k true)).depth + 1 =
        max (k false).depth (k true).depth + 1
      rw [relabAux_depth m (k false), relabAux_depth m (k true)]

lemma treePath_consistent : ∀ (T : DTree (Fin N) Unit) (x : Cube N), (treePath T x).Consistent x
  | .leaf _, x => by
      unfold treePath Restr.Consistent Restr.apply Restr.empty
      funext i; simp
  | .node i k, x => by
      have IH := treePath_consistent (k (x i)) x
      unfold Restr.Consistent Restr.apply at IH ⊢
      funext j
      simp only [treePath, Restr.extend]
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        exact congrFun IH j

lemma treePath_val (T : DTree (Fin N) Unit) (z : Cube N) (j : Fin N) (v : Bool)
    (h : treePath T z j = some v) : v = z j := by
  have := congrFun (treePath_consistent T z) j
  unfold Restr.apply at this
  rw [h] at this
  simpa using this

lemma treePath_eq_of_consistent :
    ∀ (T : DTree (Fin N) Unit) (z x : Cube N), (treePath T z).Consistent x →
      treePath T x = treePath T z
  | .leaf _, z, x, _ => rfl
  | .node i k, z, x, hc => by
      have hci := congrFun hc i
      unfold Restr.apply at hci
      simp only [treePath, Restr.extend, Function.update_self, Option.getD_some] at hci
      have hxi : x i = z i := hci.symm
      have hc' : (treePath (k (z i)) z).Consistent x := by
        unfold Restr.Consistent Restr.apply
        funext j
        by_cases hj : j = i
        · subst hj
          cases hv : treePath (k (z j)) z j with
          | none => simp
          | some v =>
            have := treePath_val _ z j v hv
            simp [this, hxi]
        · have := congrFun hc j
          unfold Restr.apply at this
          simp only [treePath, Restr.extend, Function.update_of_ne hj] at this
          exact this
      have IH := treePath_eq_of_consistent (k (z i)) z x hc'
      show Restr.extend (treePath (k (x i)) x) i (x i) = Restr.extend (treePath (k (z i)) z) i (z i)
      rw [hxi, IH]

open Classical in
lemma mem_cons_iff (T : DTree (Fin N) Unit) (z x : Cube N) :
    (treePath T z).Consistent x ↔ treePath T x = treePath T z := by
  constructor
  · exact treePath_eq_of_consistent T z x
  · intro h
    rw [← h]
    exact treePath_consistent T x

open Classical in
/-- Counting over the leaves of `T`. -/
lemma tree_count (T : DTree (Fin N) Unit) (Good : Restr N → Prop) (dev : Restr N → Cube N → Prop)
    (β : ℝ) (hβ : 0 ≤ β)
    (hgood : ∀ π : Restr N, Good π →
      (((Finset.univ.filter (fun x : Cube N => π.Consistent x ∧ dev π x)).card : ℝ) ≤
        β * (Finset.univ.filter (fun x : Cube N => π.Consistent x)).card)) :
    ((Finset.univ.filter (fun x : Cube N => Good (treePath T x) ∧ dev (treePath T x) x)).card : ℝ)
      ≤ β * 2 ^ N := by
  set P := fun x : Cube N => treePath T x with hP
  have hmaps : ∀ x ∈ (Finset.univ.filter (fun x : Cube N => Good (P x) ∧ dev (P x) x)),
      P x ∈ Finset.univ.image P := fun x _ => Finset.mem_image_of_mem P (Finset.mem_univ x)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have htot : ((Finset.univ : Finset (Cube N)).card : ℝ) =
      ∑ π ∈ Finset.univ.image P, ((Finset.univ.filter (fun x => P x = π)).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := P) (s := Finset.univ) (t := Finset.univ.image P)
      (fun x _ => Finset.mem_image_of_mem P (Finset.mem_univ x))
    exact_mod_cast this
  have h2N : ((Finset.univ : Finset (Cube N)).card : ℝ) = 2 ^ N := by simp [Finset.card_univ]
  rw [← h2N, htot, Finset.mul_sum]
  push_cast
  refine Finset.sum_le_sum fun π hπ => ?_
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hπ
  have hfib : Finset.univ.filter (fun x => P x = P z) =
      Finset.univ.filter (fun x : Cube N => (P z).Consistent x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP]
    exact (mem_cons_iff T z x).symm
  by_cases hg : Good (P z)
  · have hsub : ((Finset.univ.filter (fun x : Cube N => Good (P x) ∧ dev (P x) x)).filter
        (fun x => P x = P z)) ⊆ Finset.univ.filter (fun x : Cube N => (P z).Consistent x ∧ dev (P z) x) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨⟨_, hd⟩, hpx⟩ := hx
      rw [hpx] at hd
      exact ⟨(mem_cons_iff T z x).mpr hpx, hd⟩
    calc (((Finset.univ.filter (fun x : Cube N => Good (P x) ∧ dev (P x) x)).filter
          (fun x => P x = P z)).card : ℝ)
        ≤ ((Finset.univ.filter (fun x : Cube N => (P z).Consistent x ∧ dev (P z) x)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ β * (Finset.univ.filter (fun x : Cube N => (P z).Consistent x)).card := hgood _ hg
      _ = β * (Finset.univ.filter (fun x => P x = P z)).card := by rw [hfib]
  · have hempty : ((Finset.univ.filter (fun x : Cube N => Good (P x) ∧ dev (P x) x)).filter
        (fun x => P x = P z)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hgx, _⟩, hpx⟩
      rw [hpx] at hgx
      exact hg hgx
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

end Tree

/-! ## Probability helpers -/

section Prob
variable {N : ℕ}

lemma prX_nonneg (P : Cube N → Prop) : 0 ≤ prX P := by
  classical
  unfold prX; positivity

lemma prX_union' (P Q R : Cube N → Prop) (h : ∀ x, P x → Q x ∨ R x) :
    prX P ≤ prX Q + prX R := by
  classical
  unfold prX
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : Finset.univ.filter P ⊆ Finset.univ.filter Q ∪ Finset.univ.filter R := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact h x hx
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  exact_mod_cast h2

lemma prX_eq_card (P : Cube N → Prop) [DecidablePred P] :
    prX P = ((Finset.univ.filter P).card : ℝ) / 2 ^ N := by
  unfold prX
  congr

lemma prX_compl (P : Cube N → Prop) : prX (fun x => ¬ P x) = 1 - prX P := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Cube N))) P
  have h2N : ((Finset.univ : Finset (Cube N)).card : ℝ) = 2 ^ N := by simp [Finset.card_univ]
  have hpos : (0 : ℝ) < 2 ^ N := by positivity
  have h3 : ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter (fun x => ¬ P x)).card : ℝ) =
      2 ^ N := by
    rw [← h2N]; exact_mod_cast h
  rw [prX_eq_card, prX_eq_card]
  field_simp
  linarith

open Classical in
lemma tree_count' (T : QMAvsQCMAH.DTree (Fin N) Unit) (Good : Restr N → Prop)
    (dev : Restr N → Cube N → Prop) (β : ℝ) (hβ : 0 ≤ β)
    (hgood : ∀ π : Restr N, Good π →
      (((Finset.univ.filter (fun x : Cube N => π.Consistent x ∧ dev π x)).card : ℝ) ≤
        β * (Finset.univ.filter (fun x : Cube N => π.Consistent x)).card)) :
    prX (fun x => Good (treePath T x) ∧ dev (treePath T x) x) ≤ β := by
  have h := tree_count T Good dev β hβ hgood
  rw [prX_eq_card, div_le_iff₀ (by positivity)]
  exact h

lemma t0_acc {N : ℕ} (A : ParallelQueryAlg N 1 0) (x : Cube N) : A.acc x = ‖A.M0 A.init‖ ^ 2 := by
  unfold ParallelQueryAlg.acc ParallelQueryAlg.finalState
  rw [if_neg (by omega)]

end Prob

end C93

open C93 in
/-- **Claim 9.3** (Conjecture 1 ⟹ simulation conjecture; arXiv:2608.19158v1, p. 37). -/
theorem solution : Conjecture1 → SimulationConjecture := by
  intro hconj
  obtain ⟨c₃, C₃, hc₃, hC₃, h83⟩ := QSpeedupDepth.claim_8_3 hconj
  obtain ⟨C₇, hC₇, h47⟩ := QSpeedupDepth.lemma_4_7
  set K₁ : ℝ := 2 / c₃ * 4 ^ C₃ with hK₁
  set m : ℝ := max 1 (3 * C₃) with hm
  set K : ℝ := 3 + K₁ with hK
  have hK₁pos : 0 < K₁ := by positivity
  have hKpos : 0 < K := by positivity
  have hm1 : 1 ≤ m := le_max_left _ _
  set C : ℝ := max (C₇ * K ^ C₇) (m * C₇) with hC
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro N t A ε δ hε hδ
  set S : ℝ := 1 + t + 1 / ε + 1 / δ with hS
  have hε' : 0 < 1 / ε := by positivity
  have hδ' : 0 < 1 / δ := by positivity
  have ht0' : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hS1 : (1 : ℝ) ≤ S := by rw [hS]; linarith
  have hCS : (0 : ℝ) ≤ C * S ^ C := by positivity
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨.leaf 0, by simpa [QMAvsQCMAH.DTree.depth] using hCS, ?_⟩
    have := C93.prX_nonneg (fun x : Cube N =>
      |(QMAvsQCMAH.DTree.leaf (0 : ℝ) : QMAvsQCMAH.DTree (Fin N) ℝ).eval x - A.acc x| ≤ ε)
    linarith
  push Not at hδ1
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨.leaf (‖A.M0 A.init‖ ^ 2), by simpa [QMAvsQCMAH.DTree.depth] using hCS, ?_⟩
    have hall : prX (fun x : Cube N =>
        |(QMAvsQCMAH.DTree.leaf (‖A.M0 A.init‖ ^ 2) : QMAvsQCMAH.DTree (Fin N) ℝ).eval x - A.acc x|
          ≤ ε) = 1 := by
      classical
      unfold prX
      rw [Finset.filter_true_of_mem]
      · have hpos : (0 : ℝ) < 2 ^ N := by positivity
        simp [Finset.card_univ]
      · intro x _
        simp only [QMAvsQCMAH.DTree.eval]
        rw [C93.t0_acc A x, sub_self, abs_zero]
        exact hε.le
    rw [hall]
    linarith
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  set η : ℝ := c₃ / 2 * (ε * δ / (4 * t)) ^ C₃ with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨T, hTdepth, hTreg⟩ := h47 N t A η (δ / 2) hη0 (by positivity) (by linarith)
  set L : ℕ := ⌈(t : ℝ) / η⌉₊ + 1 with hLdef
  have hL : 1 ≤ L := Nat.le_add_left 1 _
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have htL : (t : ℝ) / L ≤ η := by
    rw [div_le_iff₀ hLpos]
    have h1 := Nat.le_ceil ((t : ℝ) / η)
    have h2 : (L : ℝ) = ⌈(t : ℝ) / η⌉₊ + 1 := by rw [hLdef]; push_cast; ring
    have h3 : (t : ℝ) / η * η = t := div_mul_cancel₀ _ hη0.ne'
    rw [h2]
    nlinarith
  set mf : Restr N → ℝ := fun π => EX (C93.piAlg A π L hL).acc with hmf
  refine ⟨C93.relabAux mf id T, ?_, ?_⟩
  · -- depth
    rw [C93.relabAux_depth]
    refine hTdepth.trans ?_
    have hSm : S ≤ S ^ m := by
      calc S = S ^ (1 : ℝ) := (Real.rpow_one S).symm
        _ ≤ S ^ m := Real.rpow_le_rpow_of_exponent_le hS1 hm1
    have h1t : 1 + (t : ℝ) ≤ S := by rw [hS]; linarith
    have hlog : Real.log (1 / (δ / 2)) ≤ 2 * S := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (δ / 2) by positivity)
      have h2 : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp
      have h3 : 1 / δ ≤ S := by rw [hS]; linarith
      linarith
    have hinvη : 1 / η ≤ K₁ * S ^ m := by
      have e1 : 1 / η = 2 / c₃ * (4 * t / (ε * δ)) ^ C₃ := by
        rw [hη, one_div, mul_inv, ← Real.inv_rpow (by positivity), inv_div, inv_div]
      have e2 : 4 * (t : ℝ) / (ε * δ) ≤ 4 * S ^ (3 : ℕ) := by
        have h1 : (t : ℝ) / (ε * δ) = t * (1 / ε) * (1 / δ) := by field_simp
        have ht1 : (t : ℝ) ≤ S := by rw [hS]; linarith
        have hε1 : 1 / ε ≤ S := by rw [hS]; linarith
        have hδ2 : 1 / δ ≤ S := by rw [hS]; linarith
        have h2 : (t : ℝ) * (1 / ε) * (1 / δ) ≤ S * S * S := by
          have a1 : (t : ℝ) * (1 / ε) ≤ S * S := mul_le_mul ht1 hε1 hε'.le (by linarith)
          exact mul_le_mul a1 hδ2 hδ'.le (by positivity)
        have h3 : 4 * (t : ℝ) / (ε * δ) = 4 * ((t : ℝ) / (ε * δ)) := by ring
        rw [h3, h1]
        have : S ^ (3 : ℕ) = S * S * S := by ring
        rw [this]
        linarith
      have e3 : (4 * (t : ℝ) / (ε * δ)) ^ C₃ ≤ (4 * S ^ (3 : ℕ)) ^ C₃ :=
        Real.rpow_le_rpow (by positivity) e2 hC₃.le
      have e4 : (4 * S ^ (3 : ℕ)) ^ C₃ = 4 ^ C₃ * S ^ (3 * C₃) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have e5 : S ^ (3 * C₃) ≤ S ^ m := Real.rpow_le_rpow_of_exponent_le hS1 (le_max_right _ _)
      rw [e1, hK₁]
      calc 2 / c₃ * (4 * t / (ε * δ)) ^ C₃ ≤ 2 / c₃ * (4 ^ C₃ * S ^ (3 * C₃)) := by
            rw [← e4]; exact mul_le_mul_of_nonneg_left e3 (by positivity)
        _ ≤ 2 / c₃ * (4 ^ C₃ * S ^ m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left e5 (by positivity)
        _ = 2 / c₃ * 4 ^ C₃ * S ^ m := by ring
    have hX : 1 + t + 1 / η + Real.log (1 / (δ / 2)) ≤ K * S ^ m := by
      rw [hK]
      have : 3 * S ^ m + K₁ * S ^ m = (3 + K₁) * S ^ m := by ring
      linarith
    have hX0 : 0 ≤ 1 + t + 1 / η + Real.log (1 / (δ / 2)) := by
      have : 0 ≤ Real.log (1 / (δ / 2)) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
      have : 0 < 1 / η := by positivity
      linarith
    calc C₇ * (1 + t + 1 / η + Real.log (1 / (δ / 2))) ^ C₇ ≤ C₇ * (K * S ^ m) ^ C₇ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX0 hX hC₇.le) hC₇.le
      _ = C₇ * K ^ C₇ * S ^ (m * C₇) := by
          rw [Real.mul_rpow hKpos.le (by positivity), ← Real.rpow_mul (by positivity)]
          ring
      _ ≤ C * S ^ C := mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow_of_exponent_le hS1 (le_max_right _ _)) (by positivity) hCpos.le
  · -- probability
    have hdev : ∀ π : Restr N, A.IsRegularAt π η → (C93.piAlg A π L hL).devProb ε ≤ δ / 4 := by
      intro π hreg
      obtain ⟨j, hj⟩ := h83 (N + L) t ht (C93.piAlg A π L hL) ε hε
      have hEW : (C93.piAlg A π L hL).EW j ≤ 2 * η := by
        by_cases hj' : ∃ i, π i = none ∧ j = Fin.castAdd L i
        · obtain ⟨i, hi, rfl⟩ := hj'
          rw [C93.piAlg_EW_free A π L hL i hi]
          linarith [hreg i]
        · push Not at hj'
          have := C93.piAlg_EW_other A π L hL j (fun i hi => hj' i hi)
          linarith
      set D := (C93.piAlg A π L hL).devProb ε with hDdef
      have hD0 : 0 ≤ D := C93.prX_nonneg _
      have h1 : c₃ * (ε * D / t) ^ C₃ ≤ c₃ * (ε * δ / (4 * t)) ^ C₃ := by
        have : 2 * η = c₃ * (ε * δ / (4 * t)) ^ C₃ := by rw [hη]; ring
        linarith
      have h2 : (ε * D / t) ^ C₃ ≤ (ε * δ / (4 * t)) ^ C₃ := le_of_mul_le_mul_left h1 hc₃
      have h3 : ε * D / t ≤ ε * δ / (4 * t) :=
        (Real.rpow_le_rpow_iff (by positivity) (by positivity) hC₃).mp h2
      have h4 : ε * D / t = ε / t * D := by ring
      have h5 : ε * δ / (4 * t) = ε / t * (δ / 4) := by field_simp
      rw [h4, h5] at h3
      exact le_of_mul_le_mul_left h3 (by positivity)
    classical
    have hcount := C93.tree_count' T (fun π => A.IsRegularAt π η)
      (fun π x => ε ≤ |A.acc x - mf π|) (δ / 4) (by positivity) (by
        intro π hreg
        have hD := C93.piAlg_devProb A π L hL ht ε
        have hdv := hdev π hreg
        rw [hD] at hdv
        have hsum : (∑ x ∈ Finset.univ.filter (fun x : Cube N => π.Consistent x),
            (if ε ≤ |A.acc x - EX (C93.piAlg A π L hL).acc| then (1 : ℝ) else 0)) =
            ((Finset.univ.filter (fun x : Cube N => π.Consistent x ∧
              ε ≤ |A.acc x - mf π|)).card : ℝ) := by
          rw [Finset.sum_boole, Finset.filter_filter]
        rw [hsum] at hdv
        have hsub : ((Finset.univ.filter (fun x : Cube N => π.Consistent x ∧
            ε ≤ |A.acc x - mf π|)).card : ℝ) ≤
            ((Finset.univ.filter (fun x : Cube N => π.Consistent x)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.1)
        have hnn : (0 : ℝ) ≤ ((Finset.univ.filter (fun x : Cube N => π.Consistent x ∧
              ε ≤ |A.acc x - mf π|)).card : ℝ) := Nat.cast_nonneg _
        rcases (Nat.cast_nonneg (Finset.univ.filter (fun x : Cube N => π.Consistent x)).card :
            (0 : ℝ) ≤ _).lt_or_eq with hcpos | hc0
        · rw [div_le_iff₀ hcpos] at hdv
          linarith
        · rw [← hc0] at hsub ⊢
          linarith)
    have hP : ∀ x, (C93.relabAux mf id T).eval x = mf (treePath T x) :=
      fun x => C93.relabAux_eval mf T id x
    simp only [hP]
    have hbad := C93.prX_union' (fun x => ¬ (|mf (treePath T x) - A.acc x| ≤ ε))
      (fun x => ¬ A.IsRegularAt (treePath T x) η)
      (fun x => A.IsRegularAt (treePath T x) η ∧ ε ≤ |A.acc x - mf (treePath T x)|)
      (fun x hx => by
        by_cases hr : A.IsRegularAt (treePath T x) η
        · right
          refine ⟨hr, ?_⟩
          rw [abs_sub_comm]
          exact le_of_lt (not_le.mp hx)
        · left
          exact hr)
    have hnotreg : prX (fun x => ¬ A.IsRegularAt (treePath T x) η) ≤ δ / 2 := by
      rw [C93.prX_compl]
      linarith
    have hregdev : prX (fun x => A.IsRegularAt (treePath T x) η ∧
        ε ≤ |A.acc x - mf (treePath T x)|) ≤ δ / 4 := by
      exact hcount
    have hcompl := C93.prX_compl (fun x => |mf (treePath T x) - A.acc x| ≤ ε)
    linarith
