-- Prove2me | solution 1 for GlobalTheory.Mem.Db.ev_recOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T11:18:44.694784+00:00
-- url     : https://prove2.me/submissions/8f34ecb0-c3de-4208-af1a-ebe7713998da

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_2d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLayerParametersAdmissible
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_50.hex_31.Thm_GlobalTheory_Mem_Full_dgam_pos_and_full
import Theorems.hex_26.hex_94.Thm_GlobalTheory_Mem_Top_LayOfCore_ev_imp
import Theorems.hex_ff.hex_12.Thm_GlobalTheory_Mem_Top_LayOfCore_isOver
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_Mem_Top_LayOfCore_untw
import Theorems.hex_63.hex_87.Thm_GlobalTheory_Mem_Top_TamePow_tame_of_pow
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Db
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
  GlobalTheory.Mem.Df NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {f : Fr B.toPre} {T : TwDat B}
variable {K : Ctx} {w : ColW B f T} {Z : w.Lt}
namespace GlobalTheory.Mem.Db
theorem _root_.solution : Ev fun K => ∀ (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt), CoreB K w Z →
    RecOK K.s K.C K.cD (w.D Z) :=
  LayOfCore.ev_imp TamePow.tame_of_pow fun _ hK _ _ _ w Z b =>
    ⟨b.z.s.del, b.z.etaF, fun v hv j h1 h2 => by
        have a := b.sd.row.untw v hv j h1 h2
        have c := b.sd.row.untw ((w.D Z).what₂.places.conj v) (b.muAt_eq _) j h1 h2
        unfold Rows.Data.Aj
        rw [hv, a.1, a.2, c.1]
        rfl,
      Set.finite_empty.subset fun v hv => (hv (b.muAt_eq v)).elim, (Full.dgam_pos_and_full _).1, (Full.dgam_pos_and_full _).2,
      hK (w.st Z) b.isOver b.z.n.chiT, b.col.mink, b.col.atT⟩
end GlobalTheory.Mem.Db
