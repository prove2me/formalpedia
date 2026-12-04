-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KernelOfEmbedding.nlam_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:07:47.416849+00:00
-- url     : https://prove2.me/submissions/cf1045b3-f7aa-4fdb-b9ed-04120e39d12a

import Mathlib
import Definitions.hex_be.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ToTermAct
import Definitions.hex_aa.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_IotaKerCore
import Theorems.hex_07.hex_62.Thm_Formalism_L2_SG_Pf_FibreCounting_frame_eq
import Theorems.hex_74.hex_8d.Thm_Formalism_L2_SG_Pf_FibreCounting_lin_gmap
import Theorems.hex_05.hex_a5.Thm_Formalism_L2_SG_Pf_mem_NLam_map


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KernelOfEmbedding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.KernelOfEmbedding
theorem _root_.solution (s : TT Y u u') {m : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hm : m ∈ NLam s.lam s.frame) :
    s.lin⁻¹ * m * s.lin ∈ NLam s.lam' (lf D (X.Fu u')) := by
  have hm' : m ∈ NLam (Formalism.HermitianLatticesTheory.gmap s.lin s.lam')
      (Formalism.L2.SG.Saturated.mapL s.lin (Formalism.L2.SG.Pf.FibreCounting.lin_isom s) (lf D (X.Fu u'))) := by
    rw [Formalism.L2.SG.Pf.FibreCounting.lin_gmap s, ← Formalism.L2.SG.Pf.FibreCounting.frame_eq s]; exact hm
  exact (Formalism.L2.SG.Pf.mem_NLam_map _ (Formalism.L2.SG.Pf.FibreCounting.lin_isom s) s.lam' (lf D (X.Fu u')) m).1 hm'
end Formalism.L2.SG.Pf.KernelOfEmbedding
