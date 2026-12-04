-- Prove2me | solution 1 for Formalism.L2.Col.levU_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:14:20.762909+00:00
-- url     : https://prove2.me/submissions/01480558-ee9f-4946-afc3-e8a2ac8d8d56

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Theorems.hex_f1.hex_7e.Thm_Formalism_L2_Col_rlt_compact_of_le
import Theorems.hex_a0.hex_e3.Thm_Formalism_L2_Col_kOne_le_unipotentLevel
import Theorems.hex_51.hex_a9.Thm_Formalism_L2_Col_levU_le_UAd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Valued RestrictedProduct Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS oToS frGL intGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution : letI := Formalism.BasicNotions.tensTopL (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
    IsCompact (levU hc n ST SG H : Set (GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))) :=
  rlt_compact_of_le hc n ST SG _ (kOne_le_unipotentLevel hc n ST SG H) (levU_le_UAd hc n ST SG H)
    ((unipotentLevel_le_mirabolicLevel hc n ST SG H).trans (congruence_subgroup_le_stabilizer hc n ST))
end Formalism.L2.Col
