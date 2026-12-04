-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorNorm.torNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:17:47.054742+00:00
-- url     : https://prove2.me/submissions/21e8c4d3-df6c-4269-ba5a-d91930d88b90

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_6c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCVPosIdele
import Theorems.hex_bf.hex_5f.Thm_GlobalTheory_CompanionTheory_TorNorm_cW_posIdele
import Theorems.hex_a1.hex_c1.Thm_GlobalTheory_CompanionTheory_TorNorm_norm_cV_posIdele
import Theorems.hex_af.hex_e2.Thm_GlobalTheory_CompanionTheory_TorNorm_logAbs_of
import Theorems.hex_17.hex_ee.Thm_GlobalTheory_CompanionTheory_TorNorm_tor_neg
import Theorems.hex_63.hex_af.Thm_GlobalTheory_CompanionTheory_TorNorm_logSizeM_tor
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_CompanionTheory_TorNorm_logAbs_det_tor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
open GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorNorm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.TorNorm
theorem _root_.solution : LogAbsBasic → TorNorm := fun _ E _ _ _ =>
  ⟨fun t => logAbs_of _ t (fun v => norm_cV_posIdele v _ _) (fun w => by rw [cW_posIdele, norm_one]),
    fun n x => ⟨logAbs_det_tor x, by
      have h1 := logSizeM_tor (E := E) x
      have h2 := logSizeM_tor (E := E) (-x)
      rw [norm_neg] at h2
      rw [logSize, tor_neg]
      linarith⟩⟩
end GlobalTheory.CompanionTheory.TorNorm
