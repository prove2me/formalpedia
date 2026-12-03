-- Prove2me | solution 1 for Formalism.L2.Col.rll_put_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:21:42.121437+00:00
-- url     : https://prove2.me/submissions/e0d46b20-6acd-4c64-985f-9790ad6f5f88

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_9e.hex_2c.Thm_Formalism_UG_P_afsplitC_prV_ne
import Theorems.hex_da.hex_63.Thm_Formalism_UG_P_afsplitU_coe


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
theorem _root_.solution (v w : HeightOneSpectrum (𝓞 F)) (h : w ≠ v) (g : GL (Fin n) (E ⊗[F] v.adicCompletion F)) :
    bc (prV (E := E) w) (rll_put n v g) = 1 := by
  apply Units.ext
  rw [afsplit_coe_bc_prV, rll_put, afsplitU_coe, afsplitC_prV_ne v w h, Units.val_one, Units.val_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)
end Formalism.L2.Col
