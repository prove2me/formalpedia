-- Prove2me | solution 1 for GlobalTheory.GLOneVol.det_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:49:00.326918+00:00
-- url     : https://prove2.me/submissions/af84409f-9e02-4172-a96a-765bde324c5d

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNeTopOfContinuousMulEquivSubgroup
import Definitions.hex_7d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyLatR
import Definitions.hex_b2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeKernelOfSplitCentralOneParamStatement
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeGLAdelicTensorRationalTimesExpIntStatement
import Definitions.hex_c2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogTensorIdeleAbsDetExpScalarCentreEqMulStatement
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneAdelicGLLocallyCompactDiscreteFiniteCovol
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.GLOneVol
open GlobalTheory GlobalTheory.GLOneVol
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.GLOneVol
theorem _root_.solution {k : ℕ} (γ : GL (Fin k) E) :
    Matrix.GeneralLinearGroup.det (bc (inclR (F := F) (AF F)) γ : GL (Fin k) (AF F ⊗[F] E)) =
      Units.map (inclR (F := F) (AF F)).toMonoidHom (Matrix.GeneralLinearGroup.det γ) :=
  Units.ext (RingHom.map_det _ _).symm
end GlobalTheory.GLOneVol
