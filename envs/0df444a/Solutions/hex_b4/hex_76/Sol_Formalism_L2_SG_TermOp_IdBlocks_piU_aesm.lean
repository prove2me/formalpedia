-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.piU_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:55:01.128519+00:00
-- url     : https://prove2.me/submissions/76db8f8e-9d94-4dcf-9131-f577057438fa

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_2c.hex_46.Thm_Formalism_L2_SG_TermOp_IdBlocks_isClosed_Hinf
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : HidaSetting D}
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (u : D.what₂.Word) (x : X.Vpi u) : AEStronglyMeasurable (fun g => X.piU u g x) (X.muH u) := by
  have hc : ContinuousOn (fun g => X.piU u g x) ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) :=
    ((X.piU_rep u).2.2.2.2 x).mono (fun s hs => hinf_le_sinf X u s hs)
  have hm := hc.aestronglyMeasurable (μ := X.muH u) (isClosed_Hinf u).measurableSet
  have hae : ∀ᵐ g ∂(X.muH u), g ∈ ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) := by
    rw [ae_iff]; exact (X.muH_haar u).2.2.1
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at hm
end Formalism.L2.SG.TermOp.IdBlocks
