-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MahlerAdelic.log_module_tinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:06:07.21743+00:00
-- url     : https://prove2.me/submissions/3da19daa-de04-43bb-be2f-98b8cfbf23e6

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_03.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MahlerBoundOfDegree
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Definitions.hex_22.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeRationalSubspace
import Definitions.hex_1f.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBasisGeneral
import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Definitions.hex_72.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfSize
import Definitions.hex_84.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeFinitePlaces
import Definitions.hex_33.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsBasicFacts
import Definitions.hex_7e.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativityFinitePlaces
import Definitions.hex_8d.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeterminantMonotonicity
import Definitions.hex_42.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativityInfinitePlaces
import Definitions.hex_a2.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeBoundFinitePlaces
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeBoundInfinitePlaces
import Definitions.hex_a3.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicGLNormOneSplit
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_tinv_val
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GroundTheory.Automorphic GroundTheory.Global
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MahlerAdelic
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.MahlerAdelic
theorem _root_.solution (x : GA E n) :
    Real.log (IdeleGroup.ideleModule E (AdelicGLn.det E n (tinv (Ad E) n x))) =
      -Real.log (IdeleGroup.ideleModule E (AdelicGLn.det E n x)) := by
  have hd : AdelicGLn.det E n (tinv (Ad E) n x) = AdelicGLn.det E n x⁻¹ := Units.ext (by
    rw [AdelicGLn.coe_det, AdelicGLn.coe_det, tinv_val, Matrix.det_transpose])
  have hm : (IdeleGroup.ideleModule E (AdelicGLn.det E n (tinv (Ad E) n x)) : ℝ) *
      IdeleGroup.ideleModule E (AdelicGLn.det E n x) = 1 := by
    rw [hd, ← Positive.val_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    rfl
  have h1 := (IdeleGroup.ideleModule E (AdelicGLn.det E n (tinv (Ad E) n x))).2
  have h2 := (IdeleGroup.ideleModule E (AdelicGLn.det E n x)).2
  have := congrArg Real.log hm
  rw [Real.log_mul h1.ne' h2.ne', Real.log_one] at this
  linarith
end GlobalTheory.CompanionTheory.MahlerAdelic
