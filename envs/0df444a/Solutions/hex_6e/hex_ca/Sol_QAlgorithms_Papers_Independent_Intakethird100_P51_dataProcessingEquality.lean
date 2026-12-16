-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.dataProcessingEquality
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T21:31:06.05818+00:00
-- url     : https://prove2.me/submissions/6c721624-1b0f-44e0-b525-29d6686db1de

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_b1.hex_7d.Thm_QAlgorithms_Papers_Independent_Intakethird100_P84_equalityInMonotonicity
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Intakethird100.P51 (FaithfulDensity logMatrix)
open QAlgorithms.Papers.Independent.Intakethird100.P84 (IsTwoPositive equalityInMonotonicity)
open QAlgorithms.Papers.Independent.Dependency50.P21 (channelAdjoint relativeEntropy IsSupported)
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Renew46.P35 (traceAdjoint)
set_option maxHeartbeats 900000
namespace SupportReduction
variable {A B C K : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
set_option linter.unusedSectionVars false


-- A Kraus map as a linear map, including its two-dimensional amplification.
private def channel (E : K → Matrix B A ℂ) : Mat A →ₗ[ℂ] Mat B where
  toFun := krausApply E
  map_add' X Y := by simp [krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z X := by simp [krausApply, Finset.smul_sum]

private lemma tp {E : K → Matrix B A ℂ} (he : IsKrausFamily E) (X : Mat A) :
    (channel E X).trace = X.trace := by
  change (∑ k, E k * X * (E k)ᴴ).trace = _
  simp only [Matrix.trace_sum, trace_mul_cycle (E _) X _]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, he, Matrix.one_mul]

private lemma psd (E : K → Matrix B A ℂ) {X : Mat A} (h : X.PosSemidef) :
    (channel E X).PosSemidef :=
  posSemidef_sum _ (fun k _ => h.mul_mul_conjTranspose_same (E k))

private lemma two (E : K → Matrix B A ℂ) : IsTwoPositive (channel E) := by
  intro X hx
  let F (k : K) : Matrix (Fin 2 × B) (Fin 2 × A) ℂ :=
    of fun i j => if i.1 = j.1 then E k i.2 j.2 else 0
  have eq : idTensorSuperop (R := Fin 2) (channel E) X = ∑ k, F k * X * (F k)ᴴ := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change krausApply E (Matrix.of (fun i j => X (a,i) (b,j))) i j = _
    fin_cases b <;>
      simp [krausApply, Matrix.mul_apply, Matrix.sum_apply,
      Fintype.sum_prod_type, F, ite_mul]
  rw [eq]
  exact posSemidef_sum _ fun k _ => hx.mul_mul_conjTranspose_same (F k)

private lemma star_map (E : K → Matrix B A ℂ) (X : Mat A) :
    (channel E X)ᴴ = channel E Xᴴ := by
  change (krausApply E X)ᴴ = krausApply E Xᴴ
  simp [krausApply, conjTranspose_sum, Matrix.mul_assoc]

private lemma adjoint (E : K → Matrix B A ℂ) (L : Mat B) :
    channelAdjoint (channel E) L = traceAdjoint (channel E) L := by
  ext i j
  have e : channel E (single j i 1) = (channel E (single i j 1))ᴴ := by
    rw [star_map]; simp
  have d := Subsingleton.elim (Classical.decEq A) (inferInstance : DecidableEq A)
  dsimp only [inferInstance] at d
  rw [traceAdjoint, d, e, trace_mul_comm]
  simp [channelAdjoint, Matrix.trace, Matrix.mul_apply]
  rw [Finset.sum_comm]

-- The nullspace of a faithful input's image is independent of the input.
private lemma null (E : K → Matrix B A ℂ) {X : Mat A} (h : X.PosDef) (v : B → ℂ) :
    channel E X *ᵥ v = 0 ↔ ∀ k, (E k)ᴴ *ᵥ v = 0 := by
  have e : star v ⬝ᵥ (channel E X *ᵥ v) =
      ∑ k, star ((E k)ᴴ *ᵥ v) ⬝ᵥ (X *ᵥ ((E k)ᴴ *ᵥ v)) := by
    change star v ⬝ᵥ ((∑ k, E k * X * (E k)ᴴ) *ᵥ v) = _
    rw [Matrix.sum_mulVec, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec, vecMul_vecMul]
  rw [← (psd E h.posSemidef).dotProduct_mulVec_zero_iff, e,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ => h.posSemidef.dotProduct_mulVec_nonneg _)]
  constructor
  · intro he k
    by_contra hn
    exact (h.dotProduct_mulVec_pos hn).ne' (he k (Finset.mem_univ _))
  · intro he k _
    simp [he k]

private lemma spans {E : K → Matrix B A ℂ} {X : Mat A} (hx : X.PosDef)
    (U : Matrix B C ℂ) (hp : U * Uᴴ * channel E X = channel E X) :
    ∀ k, U * Uᴴ * E k = E k := by
  have e : channel E X * (1 - U * Uᴴ) = 0 := by
    have h := congrArg Matrix.conjTranspose hp
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (psd E hx.posSemidef).1.eq] at h
    rw [Matrix.mul_sub, Matrix.mul_one, h, sub_self]
  intro k
  have z : (E k)ᴴ * (1 - U * Uᴴ) = 0 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec, Matrix.zero_mulVec]
    apply (null E hx _).mp _ k
    rw [mulVec_mulVec, e, Matrix.zero_mulVec]
  have a := congrArg Matrix.conjTranspose z
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_mul, conjTranspose_one,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, conjTranspose_zero, Matrix.sub_mul,
    Matrix.one_mul] at a
  exact (sub_eq_zero.mp a).symm

-- Diagonalize a positive matrix and retain just the positive columns.
private lemma support {R : Mat B} (hr : R.PosSemidef) :
    ∃ (C : Type) (_ : Fintype C) (U : Matrix B C ℂ),
      U * Uᴴ * R = R ∧ (Uᴴ * R * U).PosDef := by
  classical
  let V : Mat B := hr.1.eigenvectorUnitary
  let d := hr.1.eigenvalues
  let C := {i : B // 0 < d i}
  let U : Matrix B C ℂ := V.submatrix id Subtype.val
  have vu : Vᴴ * V = 1 := Unitary.coe_star_mul_self hr.1.eigenvectorUnitary
  have uv : V * Vᴴ = 1 := Unitary.coe_mul_star_self hr.1.eigenvectorUnitary
  have spec : R = V * diagonal (fun i => (d i : ℂ)) * Vᴴ := hr.1.spectral_theorem
  have eq : R * V = V * diagonal (fun i => (d i : ℂ)) := by
    rw [spec, Matrix.mul_assoc, vu, Matrix.mul_one]
  have eu : Uᴴ * U = 1 := by
    ext i j
    change (Vᴴ * V) i.val j.val = _
    simp only [vu, one_apply, Subtype.val_inj]
  have e : R * U = U * diagonal (fun i : C => (d i : ℂ)) := by
    ext i j
    change (R * V) i j.val = _
    rw [eq, mul_diagonal, mul_diagonal]; rfl
  refine ⟨C, inferInstance, U, ?_, ?_⟩
  · have f : U * Uᴴ * (R * V) = R * V := by
      rw [eq, ← Matrix.mul_assoc]
      ext i j
      rw [mul_diagonal, mul_diagonal]
      by_cases h : 0 < d j
      · have z : U * Uᴴ * U = U := by rw [Matrix.mul_assoc, eu, Matrix.mul_one]
        have z' := congrArg (fun M : Matrix B C ℂ => M i ⟨j,h⟩) z
        exact congrArg (· * (d j : ℂ)) z'
      · have z : d j = 0 := le_antisymm (le_of_not_gt h) (hr.eigenvalues_nonneg j)
        simp [z]
    have z := congrArg (fun M : Mat B => M * Vᴴ) f
    simpa only [Matrix.mul_assoc, uv, Matrix.mul_one] using z
  · rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, eu, Matrix.one_mul]
    exact PosDef.diagonal fun i => Complex.zero_lt_real.mpr i.2

private def cut (U : Matrix B C ℂ) (E : K → Matrix B A ℂ) (k : K) := Uᴴ * E k

private lemma cut_apply (U : Matrix B C ℂ) (E : K → Matrix B A ℂ) (X : Mat A) :
    channel (cut U E) X = Uᴴ * channel E X * U := by
  change (∑ k, cut U E k * X * (cut U E k)ᴴ) = Uᴴ * (∑ k, E k * X * (E k)ᴴ) * U
  simp only [cut, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

private lemma cut_family {E : K → Matrix B A ℂ} (he : IsKrausFamily E)
    {U : Matrix B C ℂ} (hp : ∀ k, U * Uᴴ * E k = E k) : IsKrausFamily (cut U E) := by
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro k _
  rw [cut, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc U, hp]

private lemma cut_pd (E : K → Matrix B A ℂ) {X Y : Mat A} (hx : X.PosDef)
    (hy : Y.PosDef) (hr : (channel E X).PosDef) : (channel E Y).PosDef := by
  rw [(psd E hy.posSemidef).posDef_iff_isUnit, ← mulVec_injective_iff_isUnit]
  intro v w h
  have z : channel E Y *ᵥ (v-w) = 0 := by rw [mulVec_sub, h, sub_self]
  have e := (null E hx _).mpr ((null E hy _).mp z)
  rw [mulVec_sub, sub_eq_zero] at e
  exact mulVec_injective_iff_isUnit.mpr hr.isUnit e

private lemma keeps {E : K → Matrix B A ℂ} {U : Matrix B C ℂ}
    (hp : ∀ k, U * Uᴴ * E k = E k) (X : Mat A) :
    U * Uᴴ * channel E X = channel E X := by
  change U * Uᴴ * (∑ k, E k * X * (E k)ᴴ) = ∑ k, E k * X * (E k)ᴴ
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp])

-- A rectangular intertwiner also intertwines finite functional calculus.
private lemma transport {X : Mat B} {Y : Mat C} (hx : X.IsHermitian)
    (hy : Y.IsHermitian) (U : Matrix B C ℂ) (h : X * U = U * Y) (f : ℝ → ℝ) :
    cfc f X * U = U * cfc f Y := by
  let V : Mat B := hx.eigenvectorUnitary
  let W : Mat C := hy.eigenvectorUnitary
  have vl : Vᴴ * V = 1 := Unitary.coe_star_mul_self hx.eigenvectorUnitary
  have vr : V * Vᴴ = 1 := Unitary.coe_mul_star_self hx.eigenvectorUnitary
  have wl : Wᴴ * W = 1 := Unitary.coe_star_mul_self hy.eigenvectorUnitary
  have wr : W * Wᴴ = 1 := Unitary.coe_mul_star_self hy.eigenvectorUnitary
  let D := Vᴴ * U * W
  have e : U = V * D * Wᴴ := by
    unfold D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, vr, Matrix.one_mul, Matrix.mul_assoc, wr, Matrix.mul_one]
  have q : diagonal (fun i => (hx.eigenvalues i : ℂ)) * D =
      D * diagonal (fun j => (hy.eigenvalues j : ℂ)) := by
    have a : Vᴴ * X = diagonal (fun i => (hx.eigenvalues i : ℂ)) * Vᴴ := by
      have z : X = V * diagonal (fun i => (hx.eigenvalues i : ℂ)) * Vᴴ := hx.spectral_theorem
      conv => lhs; rhs; rw [z]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, vl, Matrix.one_mul]
    have b : Y * W = W * diagonal (fun j => (hy.eigenvalues j : ℂ)) := by
      have z : Y = W * diagonal (fun j => (hy.eigenvalues j : ℂ)) * Wᴴ := hy.spectral_theorem
      conv => lhs; lhs; rw [z]
      rw [Matrix.mul_assoc, wl, Matrix.mul_one]
    unfold D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc Vᴴ X U, h]
    simp only [Matrix.mul_assoc, b]
  have qf : diagonal (fun i => (f (hx.eigenvalues i) : ℂ)) * D =
      D * diagonal (fun j => (f (hy.eigenvalues j) : ℂ)) := by
    ext i j
    have eq := congrArg (fun Z : Matrix B C ℂ => Z i j) q
    simp only [diagonal_mul, mul_diagonal] at eq ⊢
    by_cases n : D i j = 0
    · simp [n]
    rw [mul_comm] at eq
    rw [Complex.ofReal_injective (mul_left_cancel₀ n eq), mul_comm]
  have fx : cfc f X = V * diagonal (fun i => (f (hx.eigenvalues i) : ℂ)) * Vᴴ := by
    rw [hx.cfc_eq]; rfl
  have fy : cfc f Y = W * diagonal (fun j => (f (hy.eigenvalues j) : ℂ)) * Wᴴ := by
    rw [hy.cfc_eq]; rfl
  rw [fx, fy, e]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, vl, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, wl,
    Matrix.one_mul, ← Matrix.mul_assoc (diagonal _) D, qf, Matrix.mul_assoc]

private lemma transfer {E : K → Matrix B A ℂ} {U : Matrix B C ℂ}
    (hp : ∀ k, U * Uᴴ * E k = E k) {L : Mat B} {M : Mat C} (hm : L * U = U * M)
    (X : Mat A) : (L * channel E X).trace = (M * channel (cut U E) X).trace := by
  rw [cut_apply]
  calc
    _ = (L * (U * Uᴴ * channel E X)).trace := by rw [keeps hp]
    _ = _ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hm]
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm U]
      simp only [Matrix.mul_assoc]

private lemma transport_log {E : K → Matrix B A ℂ} {U : Matrix B C ℂ}
    (hp : ∀ k, U * Uᴴ * E k = E k) {X : Mat A} (hx : X.PosDef) :
    logMatrix (channel E X) * U = U * logMatrix (channel (cut U E) X) := by
  apply transport (psd E hx.posSemidef).1 (psd (cut U E) hx.posSemidef).1
  rw [cut_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, keeps hp]

private lemma log_value {X Y : Mat A} (hx : X.PosSemidef) (hs : IsSupported X Y) :
    (relativeEntropy X Y).toReal = ((logMatrix X - logMatrix Y) * X).trace.re := by
  have xx : cfc (fun x : ℝ => x * Real.log x) X = X * cfc Real.log X := by
    rw [hx.1.cfc_eq, hx.1.cfc_eq]
    conv => rhs; lhs; rw [hx.1.spectral_theorem]
    simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
    congr 2
    ext i
    simp
  rw [relativeEntropy, if_pos hs, EReal.toReal_coe, xx, ← Matrix.mul_sub, trace_mul_comm]
  rfl

private lemma out_value (E : K → Matrix B A ℂ) {X Y : Mat A} (hx : X.PosDef)
    (hy : Y.PosDef) :
    (relativeEntropy (channel E X) (channel E Y)).toReal =
      ((logMatrix (channel E X) - logMatrix (channel E Y)) * channel E X).trace.re := by
  apply log_value (psd E hx.posSemidef)
  intro v hv
  exact (null E hx v).mpr ((null E hy v).mp hv)

private lemma finite_value {X Y : Mat A} (hx : FaithfulDensity X) (hy : FaithfulDensity Y) :
    (relativeEntropy X Y).toReal = qRelEntropy X Y := by
  have hi : Function.Injective Y.mulVecLin := mulVec_injective_iff_isUnit.mpr hy.1.isUnit
  have hs : IsSupported X Y := by
    unfold IsSupported
    rw [LinearMap.ker_eq_bot.mpr hi]
    exact bot_le
  rw [relativeEntropy, if_pos hs, EReal.toReal_coe, qRelEntropy, trace_add, trace_sub _ X, hx.2,
    hy.2, sub_add_cancel]

private lemma faithful_case [Nonempty A] [Nonempty B] {E : K → Matrix B A ℂ}
    (he : IsKrausFamily E) {X Y : Mat A} (hx : FaithfulDensity X) (hy : FaithfulDensity Y)
    (hr : (channel E X).PosDef) (hs : (channel E Y).PosDef) :
    (relativeEntropy (channel E X) (channel E Y)).toReal = (relativeEntropy X Y).toReal ↔
    logMatrix X - logMatrix Y = traceAdjoint (channel E)
      (logMatrix (channel E X) - logMatrix (channel E Y)) := by
  have tr := (tp he X).trans hx.2
  have ts := (tp he Y).trans hy.2
  rw [finite_value ⟨hr,tr⟩ ⟨hs,ts⟩, finite_value hx hy, eq_comm]
  conv => rhs; rw [eq_comm]
  have tt := tp he
  unfold logMatrix
  have da := Subsingleton.elim (Classical.decEq A) (inferInstance : DecidableEq A)
  have db := Subsingleton.elim (Classical.decEq B) (inferInstance : DecidableEq B)
  dsimp only [inferInstance] at da db
  rw [← da, ← db]
  let : DecidableEq A := Classical.decEq _
  let : DecidableEq B := Classical.decEq _
  exact (equalityInMonotonicity (channel E) (two E)
    tt X Y
    ⟨hx.1.posSemidef,hx.2⟩ ⟨hy.1.posSemidef,hy.2⟩
    ⟨hr.posSemidef,tr⟩ ⟨hs.posSemidef,ts⟩ hx.1.isUnit hy.1.isUnit hr.isUnit hs.isUnit).2
end SupportReduction
open SupportReduction

theorem solution {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (Phi : Superop A B) (hPhi : IsChannel Phi) (rho gamma : Mat A)
    (hr : FaithfulDensity rho) (hg : FaithfulDensity gamma) :
    (relativeEntropy (Phi rho) (Phi gamma)).toReal = (relativeEntropy rho gamma).toReal ↔
      logMatrix rho - logMatrix gamma =
        channelAdjoint Phi (logMatrix (Phi rho) - logMatrix (Phi gamma)) := by
  classical
  obtain ⟨m,E,he,hphi⟩ := hPhi
  have ep : Phi = (channel E : Superop A B) := funext hphi
  rw [ep, adjoint]
  obtain ⟨C,inst,U,hp,hc⟩ := support (psd E hr.1.posSemidef)
  let F := cut U E
  have hspan := spans (E := E) hr.1 U hp
  have hf : IsKrausFamily F := cut_family he hspan
  have hu : (channel F rho).PosDef := by rw [show F = cut U E from rfl, cut_apply]; exact hc
  have hv : (channel F gamma).PosDef := cut_pd F hr.1 hg.1 hu
  have hn : Nonempty C := by
    by_contra! hempty
    have ht := (tp hf rho).trans hr.2
    simp [Matrix.trace] at ht
  let L := logMatrix (channel E rho) - logMatrix (channel E gamma)
  let R := logMatrix (channel F rho) - logMatrix (channel F gamma)
  have hm : L * U = U * R := by
    unfold L R F
    rw [Matrix.sub_mul, Matrix.mul_sub, transport_log hspan hr.1, transport_log hspan hg.1]
  have adj : traceAdjoint (channel E) L = traceAdjoint (channel F) R := by
    ext i j
    exact transfer hspan hm _
  have ee : (relativeEntropy (channel E rho) (channel E gamma)).toReal =
      (relativeEntropy (channel F rho) (channel F gamma)).toReal := by
    rw [out_value E hr.1 hg.1, out_value F hr.1 hg.1]
    exact congrArg Complex.re (transfer hspan hm rho)
  rw [ee, adj]
  exact faithful_case hf hr hg hu hv
end
