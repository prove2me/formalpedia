-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VolPinAsm.volume_generic_odd_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:39:36.579558+00:00
-- url     : https://prove2.me/submissions/a4ffa55a-4946-4030-a3c0-91409a08787e

import Mathlib
import Definitions.hex_c0.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_Development
import Definitions.hex_fa.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexAStable
import Definitions.hex_49.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBStable
import Definitions.hex_c0.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBBounded
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_83.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_InvMulMemOfScaledEntriesCongr
import Definitions.hex_c0.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DeltaAE
import Definitions.hex_24.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfCong
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_58.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolPinAsm
import Definitions.hex_97.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolIdxFinP
import Theorems.hex_cb.hex_ca.Thm_Formalism_L2_SG_Pf_StabIntCong_aBddOf
import Theorems.hex_8e.hex_d5.Thm_Formalism_L2_SG_Pf_StabIntCong_aCong
import Theorems.hex_25.hex_bd.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_commens
import Theorems.hex_bf.hex_9b.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_deltaAE_holds
import Theorems.hex_78.hex_31.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_stClosed
import Theorems.hex_2e.hex_e6.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_b_bounded
import Theorems.hex_6c.hex_58.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_b_congruence
import Theorems.hex_da.hex_0a.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_b_stable
import Theorems.hex_6e.hex_b3.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_finite_of_hyps
import Theorems.hex_1c.hex_9f.Thm_Formalism_L2_SG_Pf_VolPinAsm_hyps_of
import Theorems.hex_78.hex_bf.Thm_Formalism_L2_SG_Pf_VolPinAsm_volume_generic_odd_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem volIdxFinP (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (hPH : PrimeHyp D u (Tu D u')) :
    Formalism.L2.SG.Pf.StabilizerIndexVolumes.VolumeIndexFiniteNonzero D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M := Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_finite_of_hyps D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M (hyps_of Y u u' hPH)
    Formalism.L2.SG.Pf.StabilizerIndexVolumes.commens Formalism.L2.SG.Pf.StabilizerIndexVolumes.stClosed (Formalism.L2.SG.Pf.StabilizerIndexVolumes.deltaAE_holds D _ _)
    (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_a_stable D u u' _ _ _ _) (Formalism.L2.SG.Pf.StabIntCong.aBddOf u u' _ _ _ _)
    (Formalism.L2.SG.Pf.StabIntCong.aCong u u' _ _ _ _) (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_stable D u u' _ _ _ _)
    (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_bounded D u u' _ _ _ _) (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_congruence D u u' _ _ _ _)
end Formalism.L2.SG.Pf.VolPinAsm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (hD : DictC) (hC : CovolOne3C) : Formalism.L2.SG.VolPin.VolumeOddGeneric := by
  refine volume_generic_odd_of hD hC (fun D X Y u u' hPH t w F' L U hrel hgen hNR hG => ?_)
    (fun D X Y u u' h => volIdxFinP D X Y u u' h)
  exact Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_stable D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M Formalism.L2.SG.Pf.StabilizerIndexVolumes.stClosed
    (hyps_of Y u u' hPH) Y.agree t.toTerm w F' L U hrel hgen hNR hG
