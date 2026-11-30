-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit.gram_append_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:00:12.992798+00:00
-- url     : https://prove2.me/submissions/cf0bc2b3-f487-4613-b122-e3a9f12f3407

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_38.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomialStatement
import Definitions.hex_bd.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentSpanRelIndexCriterion
import Theorems.hex_8e.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_det_fromBlocks_factor
import Theorems.hex_89.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_add_right
import Theorems.hex_5a.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_smul_right
import Theorems.hex_0f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_add_left
import Theorems.hex_0b.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_smul_left
import Theorems.hex_54.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_sum_right
import Theorems.hex_98.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_sum_left
import Theorems.hex_c7.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_symm_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_6c.hex_20.Thm_LevelTowerAlt_ip_sum_left
import Theorems.hex_7e.hex_2e.Thm_LevelTowerAlt_ip_sum_right
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
theorem _root_.solution {r k : ℕ} (f : Fin r → Fin g → ℂ) (q p' : Fin k → Fin g → ℂ)
    (l : Matrix (Fin k) (Fin r) ℂ) (M : Matrix (Fin k) (Fin k) ℂ)
    (hq : ∀ c, q c = p' c + ∑ b, l c b • f b) (ho : ∀ c a, R.ip (f a) (p' c) = 0)
    (hM : ∀ c c', R.ip (p' c) (q c') = M c c') :
    (R.gram (Fin.append f q)).det = (R.gram f).det * M.det := by
  set A := R.gram f with hA
  set Y : Matrix (Fin k) (Fin r) ℂ := l.map (starRingEnd ℂ) with hY
  have e2 : ∀ a c, R.ip (f a) (q c) = (A * lᵀ) a c := by
    intro a c
    rw [hq c, ip_add_right, ho, zero_add, ip_sum_right, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ip_smul_right, mul_comm]
    rfl
  have e3 : ∀ c a, R.ip (q c) (f a) = (Y * A) c a := by
    intro c a
    rw [hq c, ip_add_left, ip_symm_zero R (ho c a), zero_add, ip_sum_left, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ip_smul_left]
    rfl
  have e4 : ∀ c c', R.ip (q c) (q c') = (Y * A * lᵀ + M) c c' := by
    intro c c'
    have h : R.ip (q c) (q c') = R.ip (p' c) (q c') + ∑ b, starRingEnd ℂ (l c b) * R.ip (f b) (q c') := by
      conv_lhs => rw [hq c]
      rw [ip_add_left, ip_sum_left]
      simp only [ip_smul_left]
    rw [h, hM, Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_apply, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [e2]
    rfl
  have hblock : (R.gram (Fin.append f q)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A (A * lᵀ) (Y * A) (Y * A * lᵀ + M) := by
    ext (a | a) (b | b)
    · simp [RiemLat.gram, hA]
    · simpa [RiemLat.gram] using e2 a b
    · simpa [RiemLat.gram] using e3 a b
    · simpa [RiemLat.gram] using e4 a b
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hblock, det_fromBlocks_factor]
end GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
