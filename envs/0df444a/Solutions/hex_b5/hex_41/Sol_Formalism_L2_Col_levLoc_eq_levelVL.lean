-- Prove2me | solution 1 for Formalism.L2.Col.levLoc_eq_levelVL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:14.272642+00:00
-- url     : https://prove2.me/submissions/2541af78-4f01-4a73-90c2-11456349fb8a

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_49.hex_0e.Thm_Formalism_L2_Col_mem_mirabolicLevel_iff_reduction
import Theorems.hex_8e.hex_17.Thm_Formalism_L2_Col_levLoc_le_levelVL
import Theorems.hex_a9.hex_f0.Thm_Formalism_L2_Col_rll_put_self
import Theorems.hex_dc.hex_f7.Thm_Formalism_L2_Col_rll_put_mem_UAd
import Theorems.hex_9a.hex_47.Thm_Formalism_L2_Col_rll_put_mem_St
import Theorems.hex_65.hex_dd.Thm_Formalism_L2_Col_rll_put_red
import Theorems.hex_4e.hex_50.Thm_Formalism_L2_Col_rll_locL_base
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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (hT : v ∉ plUnder F ST) (hG : v ∉ plUnder F SG) :
    levLoc hc n ST SG H v = levelVL hc.sig (1 : Matrix (Fin n) (Fin n) E) v (baseLb E n ST) := by
  refine le_antisymm (levLoc_le_levelVL hc n ST SG H v) fun g hg => ?_
  have hgU : g ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (v.adicCompletion F) := hg.1
  have hgS : g ∈ stabGL (Formalism.L2.Herm.locL v (stdLat E n)) := by
    rw [← rll_locL_base n ST v hT]; exact hg.2
  have hS := rll_put_mem_St n v hgS
  have hJ : rll_put n v g ∈ J0 hc n ST := by
    refine (mem_mirabolicLevel_iff_reduction hc n ST).2 ⟨rll_put_mem_UAd hc n v hgU, hS, fun P hP => ?_⟩
    rw [rll_put_red n v g hS P (fun h => hT ⟨P, hP, h⟩)]
    exact Subgroup.one_mem _
  refine ⟨rll_put n v g, (mem_levU hc n ST SG H).2 ⟨hJ, ?_⟩, rll_put_self n v g⟩
  have : redG hc n ST SG ⟨rll_put n v g, hJ⟩ = 1 := by
    funext w
    exact rll_put_red n v g (congruence_subgroup_le_stabilizer hc n ST hJ) w.1 (fun h => hG ⟨w.1, w.2, h⟩)
  rw [this]; exact Subgroup.one_mem _
end Formalism.L2.Col
