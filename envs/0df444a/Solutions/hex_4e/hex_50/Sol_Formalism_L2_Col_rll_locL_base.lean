-- Prove2me | solution 1 for Formalism.L2.Col.rll_locL_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:17:02.42423+00:00
-- url     : https://prove2.me/submissions/36e68a46-72c6-4891-986d-8db20c0f4cd1

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_2e.hex_14.Thm_Formalism_L2_Col_rll_mem_baseLb
import Theorems.hex_9c.hex_a4.Thm_Formalism_L2_Col_rll_exists_d
import Theorems.hex_1d.hex_e4.Thm_Formalism_L2_Col_rll_latS_mono
import Theorems.hex_e3.hex_51.Thm_Formalism_L2_Col_rll_locL_le_of_smul
import Theorems.hex_e3.hex_31.Thm_Formalism_L2_Col_rll_baseLb_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (hT : v ∉ plUnder F ST) :
    Formalism.L2.Herm.locL v (baseLb E n ST) = Formalism.L2.Herm.locL v (stdLat E n) := by
  refine le_antisymm (rll_latS_mono n v (rll_baseLb_le n ST)) ?_
  obtain ⟨d, hd, hdS⟩ := rll_exists_d ST v hT
  refine rll_locL_le_of_smul n v hd fun l hl => ?_
  choose r hr using (mem_stdLat l).1 hl
  refine (rll_mem_baseLb n ST _).2 ⟨fun i => algebraMap (𝓞 F) (𝓞 E) d * r i, fun i => ?_, fun P hP => ?_⟩
  · rw [Pi.smul_apply, Algebra.smul_def, map_mul, hr]
  · exact Ideal.mul_mem_right _ _ (hdS P hP)
end Formalism.L2.Col
