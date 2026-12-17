-- Prove2me | solution 1 for P2M_GlobalTheory_Mean4O_Cover_unitAt_of_unitAt___41311f8caf29
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:01:43.458273+00:00
-- url     : https://prove2.me/submissions/8d6c2074-e60b-4db7-affd-f706430b16c2

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNorms
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_d2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormShiftRationalMultipleLog
import Definitions.hex_c3.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsZeroOfInvOfNotRegularNormal
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEqStatement
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_cc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfCoverUnitAt
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_78.hex_88.Thm_GlobalTheory_AffineThickening_Lifts_preimage_basicOpen
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_74.hex_40.Thm_GlobalTheory_T_cover_function_field_map_eq
import Theorems.hex_78.hex_6c.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_fnOf
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cover
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.Mean4O.Cover
theorem _root_.solution (V : Cover Y) {z : V.G} {f : Y.Fn} (hr : RegAt (V.π z) f)
    (hu : UnitAt z (V.φ f)) : UnitAt (V.π z) f := by
  obtain ⟨hη, e⟩ := GlobalTheory.T.cover_function_field_map_eq V
  obtain ⟨U, hx, s, rfl⟩ := hr.exists_fnOf
  have hy : z ∈ V.π ⁻¹ᵁ U := hx
  rw [e, SmallSec.fnMap_fnOf V.π hη _ (gen_mem hy), unitAt_fnOf_iff hy, ← Scheme.preimage_basicOpen] at hu
  exact (unitAt_fnOf_iff hx _ s).2 hu
end GlobalTheory.Mean4O.Cover
