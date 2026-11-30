-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.frameDet_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:21.652624+00:00
-- url     : https://prove2.me/submissions/62f6b81b-6008-4838-92ec-7ce451f288d1

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_IntM_exists_lift
import Theorems.hex_43.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_isUnit_sub_iff
import Theorems.hex_08.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_frameDet_map
import Theorems.hex_3f.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_quot_of_cong
import Theorems.hex_44.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Flat_det_fromCols_frame_change
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {Ω : Type} [Field Ω]
variable {p q : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
theorem _root_.solution {R : Subring Ω} {ϖ : Ω} (hϖ : ϖ ∈ R)
    {J J₂ : Matrix (Fin (p + q)) (Fin p) Ω} {S S₂ : Matrix (Fin q) (Fin (p + q)) Ω}
    {T T₂ : Matrix (Fin (p + q)) (Fin q) Ω} {M : Matrix (Fin p) (Fin p) Ω} {B : Matrix (Fin q) (Fin q) Ω}
    (hJ : IntM R J) (hS : IntM R S) (hT : IntM R T) (hJ₂ : IntM R J₂) (hS₂ : IntM R S₂) (hT₂ : IntM R T₂)
    (hM : IntM R M) (hB : IntM R B)
    (h0 : CongM R ϖ (S * J) 0) (h2 : CongM R ϖ (S * T) 1) (hu : UnitIn R (frameDet J T))
    (h2' : CongM R ϖ (S₂ * T₂) 1) (hJM : CongM R ϖ J₂ (J * M)) (hSB : CongM R ϖ S (B * S₂)) :
    ∃ c ∈ R, frameDet J₂ T₂ - frameDet J T * M.det * B.det = ϖ * c := by
  obtain ⟨J, rfl⟩ := hJ.exists_lift
  obtain ⟨S, rfl⟩ := hS.exists_lift
  obtain ⟨T, rfl⟩ := hT.exists_lift
  obtain ⟨J₂, rfl⟩ := hJ₂.exists_lift
  obtain ⟨S₂, rfl⟩ := hS₂.exists_lift
  obtain ⟨T₂, rfl⟩ := hT₂.exists_lift
  obtain ⟨M, rfl⟩ := hM.exists_lift
  obtain ⟨B, rfl⟩ := hB.exists_lift
  have e0 := quot_of_cong hϖ (M := S * J) (N := 0) Matrix.map_mul (Matrix.map_zero _ (map_zero _)) h0
  have e2 := quot_of_cong hϖ (M := S * T) (N := 1) Matrix.map_mul (Matrix.map_one _ (map_zero _) (map_one _)) h2
  have e2' := quot_of_cong hϖ (M := S₂ * T₂) (N := 1) Matrix.map_mul (Matrix.map_one _ (map_zero _) (map_one _)) h2'
  have e4 := quot_of_cong hϖ (M := J₂) (N := J * M) rfl Matrix.map_mul hJM
  have e5 := quot_of_cong hϖ (M := S) (N := B * S₂) rfl Matrix.map_mul hSB
  set φ := Ideal.Quotient.mk (Ideal.span {(⟨ϖ, hϖ⟩ : R)}) with hφ
  rw [Matrix.map_zero _ (map_zero _)] at e0
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at e2 e2'
  let e := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q))
  have key : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m (Fin (p + q)) R) (N : Matrix (Fin (p + q)) n R),
      (M.submatrix id e).map φ * (N.submatrix e id).map φ = (M * N).map φ := by
    intro m n _ _ _ M N
    rw [← Matrix.map_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hdet : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n R), (M.map φ).det = φ M.det :=
    fun M => (RingHom.map_det φ M).symm
  have e3 : ∀ (J : Matrix (Fin (p + q)) (Fin p) R) (T : Matrix (Fin (p + q)) (Fin q) R),
      (fromCols ((J.submatrix e id).map φ) ((T.submatrix e id).map φ)).det =
      φ (fromCols (J.submatrix e id) (T.submatrix e id)).det := by
    intro J T
    rw [← hdet]
    congr 1
    ext i (j | j) <;> simp
  have hu' : IsUnit (fromCols ((J.submatrix e id).map φ) ((T.submatrix e id).map φ)).det := by
    rw [e3]
    apply IsUnit.map φ
    rw [frameDet_map] at hu
    exact (isUnit_sub_iff (Subtype.coe_prop _)).2 hu
  have s1 : (J * M).submatrix e id = J.submatrix e id * M := by
    ext i j; simp [Matrix.mul_apply]
  have s2 : (B * S₂).submatrix id e = B * S₂.submatrix id e := by
    ext i j; simp [Matrix.mul_apply]
  have main := det_fromCols_frame_change _ p q ((J.submatrix e id).map φ) ((J₂.submatrix e id).map φ)
    ((S.submatrix id e).map φ) ((S₂.submatrix id e).map φ) ((T.submatrix e id).map φ)
    ((T₂.submatrix e id).map φ) (M.map φ) (B.map φ) (by rw [key, e0]) (by rw [key, e2]) hu'
    (by rw [key, e2'])
    (by
      change (J₂.map φ).submatrix e id = _
      rw [e4]
      change ((J * M).submatrix e id).map φ = _
      rw [s1, Matrix.map_mul])
    (by
      change (S.map φ).submatrix id e = _
      rw [e5]
      change ((B * S₂).submatrix id e).map φ = _
      rw [s2, Matrix.map_mul])
  rw [e3, e3, hdet, hdet, ← map_mul, ← map_mul, hφ, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at main
  obtain ⟨c, hc⟩ := main
  refine ⟨c, c.2, ?_⟩
  rw [frameDet_map, frameDet_map,
    show (M.map R.subtype).det = (M.det : R) from (RingHom.map_det R.subtype M).symm,
    show (B.map R.subtype).det = (B.det : R) from (RingHom.map_det R.subtype B).symm]
  have := congrArg Subtype.val hc
  push_cast at this
  rw [← this, mul_comm]
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
