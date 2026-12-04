-- Prove2me | solution 1 for Formalism.L2.Col.levTyp_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:29:43.358915+00:00
-- url     : https://prove2.me/submissions/74f8747c-1a93-4530-82e9-02289ba2105a

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_47.hex_0c.Thm_Formalism_L2_Col_levRed_eq_one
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
theorem _root_.solution {M : Type} [CommGroup M] (lam : H →* M) (x : levU hc n ST SG H)
    (h : ∀ v ∈ plUnder F SG, bc (prV (E := E) v) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1) :
    levTyp lam x = 1 := by
  show (lam (levRed hc n ST SG H x))⁻¹ = 1
  rw [levRed_eq_one hc n ST SG H x h, map_one, inv_one]
end Formalism.L2.Col
