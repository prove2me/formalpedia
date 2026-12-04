-- Prove2me | solution 1 for Formalism.L2.Col.levRed_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:46.84346+00:00
-- url     : https://prove2.me/submissions/f802919b-30ac-4633-8e57-d1ab351c47d2

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_be.hex_5b.Thm_Formalism_L2_Col_rll_redAt_congr
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (x : levU hc n ST SG H)
    (h : ∀ v ∈ plUnder F SG, bc (prV (E := E) v) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1) :
    levRed hc n ST SG H x = 1 := by
  apply Subtype.ext
  funext w
  show redAt 1 w.1 ⟨x.1, congruence_subgroup_le_stabilizer hc n ST (unipotentLevel_le_mirabolicLevel hc n ST SG H x.2)⟩ = 1
  have hv : IsOver (Formalism.L2.DIV.underPl F w.1) w.1 := rfl
  rw [rll_redAt_congr n hv _ 1 (by rw [h _ ⟨w.1, w.2, hv⟩]; exact (map_one _).symm), map_one]
end Formalism.L2.Col
