-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VolPinAsm.conjW_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:33:59.818237+00:00
-- url     : https://prove2.me/submissions/ad4f0fd7-2e74-4921-afc9-c06c3576e1a3

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_5a.hex_ac.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_ptMat_det
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
namespace Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section GlobalTheory
variable {K : Type*} [Zero K]
end GlobalTheory
section Rat
variable {D : D7}
private theorem isUpUni_inv_and_isUnit_det_of_isUpUni {n : ℕ} {K : Type*} [Field K] {N : Matrix (Fin n) (Fin n) K} (hN : IsUpUni N) :
    IsUpUni N⁻¹ ∧ IsUnit N.det := by
  have hbt : N.BlockTriangular id := by
    intro i j hij
    exact (hN i j).1 hij
  have hdet : N.det = 1 := by
    rw [Matrix.det_of_upperTriangular hbt]
    exact Finset.prod_eq_one fun i _ => (hN i i).2 rfl
  have hu : IsUnit N.det := by rw [hdet]; exact isUnit_one
  haveI : Invertible N := Matrix.invertibleOfIsUnitDet N hu
  have hbt' : N⁻¹.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hbt
  refine ⟨fun i j => ⟨fun hji => hbt' hji, fun hij => ?_⟩, hu⟩
  subst hij
  have h1 : (N⁻¹ * N) i i = 1 := by rw [Matrix.nonsing_inv_mul N hu, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · rwa [(hN i i).2 rfl, mul_one] at h1
  · intro c _ hc
    rcases lt_or_gt_of_ne hc with h | h
    · rw [hbt' h, zero_mul]
    · rw [(hN c i).1 h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h
end Rat
section FinTwoTypeFamily
variable {D : D7}
end FinTwoTypeFamily
section FrameC
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {m : ℕ}
end FrameC
section InSFrame
end InSFrame
section MatC
variable {n m : ℕ}
end MatC
section RealFrame
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end RealFrame
section KFM
variable {D : D7} {T' : D.host.E}
end KFM
section Alin
variable {D : D7} (w : Point D.host.E (D.R.rS + 1)) (rdc : ℂ)
end Alin
section Helpers
variable {D : D7}
end Helpers
section Final
end Final
end Formalism.L2.SG.Pf.VolPinAsm
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.VolPinAsm
theorem _root_.solution {w : Point D.host.E (D.R.rS + 1)} {β : GLR D} (hβ : β ∈ StSet (ptMat w)) :
    IsUpUni ((ptMat w)⁻¹ * (β : MatR D) * ptMat w) ∧
      (β : MatR D)⁻¹ * ptMat w * ((ptMat w)⁻¹ * (β : MatR D) * ptMat w) = ptMat w := by
  obtain ⟨-, b, hb, hbW⟩ := hβ
  have hWu : IsUnit (ptMat w).det := isUnit_iff_ne_zero.mpr (Formalism.L2.SG.Pf.StabilizerIndexVolumes.ptMat_det w)
  obtain ⟨hbi, hbu⟩ := isUpUni_inv_and_isUnit_det_of_isUpUni hb
  have hβu : IsUnit (β : MatR D).det := (Matrix.isUnit_iff_isUnit_det _).mp β.isUnit
  have h1 : (β : MatR D) * ptMat w = ptMat w * b⁻¹ := by
    conv_rhs => rw [← hbW]
    rw [mul_assoc ((β : MatR D) * ptMat w), Matrix.mul_nonsing_inv b hbu, mul_one]
  have key : (ptMat w)⁻¹ * (β : MatR D) * ptMat w = b⁻¹ := by
    rw [mul_assoc, h1, ← mul_assoc, Matrix.nonsing_inv_mul _ hWu, one_mul]
  refine ⟨by rw [key]; exact hbi, ?_⟩
  rw [key, mul_assoc, ← h1, ← mul_assoc, Matrix.nonsing_inv_mul _ hβu, one_mul]
end Formalism.L2.SG.Pf.VolPinAsm
