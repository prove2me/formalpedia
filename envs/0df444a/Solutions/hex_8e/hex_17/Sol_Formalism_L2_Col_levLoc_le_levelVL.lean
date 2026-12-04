-- Prove2me | solution 1 for Formalism.L2.Col.levLoc_le_levelVL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:49:33.317132+00:00
-- url     : https://prove2.me/submissions/a4ee326e-8b1d-427e-bc1f-ac25801136b1

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_ae.hex_4f.Thm_Formalism_L2_Col_levLoc_le
import Theorems.hex_90.hex_8c.Thm_Formalism_L2_Col_mirabolicLevel_le_stabilizer_base
import Theorems.hex_b9.hex_d9.Thm_Formalism_L2_DIV_lc_stab_loc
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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) :
    levLoc hc n ST SG H v ≤ levelVL hc.sig (1 : Matrix (Fin n) (Fin n) E) v (baseLb E n ST) := by
  intro g hg
  refine ⟨levLoc_le hc n ST SG H v hg, ?_⟩
  obtain ⟨x, hx, rfl⟩ := hg
  exact Formalism.L2.DIV.lc_stab_loc v _ x (mirabolicLevel_le_stabilizer_base hc n ST (unipotentLevel_le_mirabolicLevel hc n ST SG H hx))
end Formalism.L2.Col
