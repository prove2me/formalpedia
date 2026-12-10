-- Prove2me | solution 1 for GlobalTheory.TorRef.indepSpreadSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:18:09.431709+00:00
-- url     : https://prove2.me/submissions/73c37863-d67d-4a43-81a1-077ea79d23f0

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_41.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependenceFieldExtensionStatement
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependenceGenericOfSpecialStatement
import Definitions.hex_b1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependentSpreadHolds
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_TorRef_exists_valuationSubring_factor
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_97.hex_84.Thm_GlobalTheory_T_independence_field_extension
import Theorems.hex_83.hex_50.Thm_GlobalTheory_T_independence_generic_of_special
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LN GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : IndepSpreadSt := by
  intro E _ _ _ H R _ _ t N n b hres k _ φ
  obtain ⟨V, g, hg, hφ⟩ := exists_valuationSubring_factor R k φ
  have hF : Flat t.G.hom := by
    have := t.semi.smooth
    infer_instance
  have h1 := GlobalTheory.T.independence_field_extension R t.G t.PP.L N n b _ _ (residue R) (ResidueField.map g) t.PP.isLB hres
  rw [ResidueField.map_comp_residue] at h1
  have h2 := GlobalTheory.T.independence_generic_of_special R t.G t.PP.L N n b k V g hF t.PP.isLB h1
  rwa [hφ] at h2
end GlobalTheory.TorRef
