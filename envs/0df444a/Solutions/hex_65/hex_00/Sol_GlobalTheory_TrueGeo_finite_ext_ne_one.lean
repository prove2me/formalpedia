-- Prove2me | solution 1 for GlobalTheory.TrueGeo.finite_ext_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:50:02.507488+00:00
-- url     : https://prove2.me/submissions/a110ea02-b202-48b6-8c92-1ec9fd5eea9b

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WLeOneOfIsIntegral
import Theorems.hex_7e.hex_b0.Thm_GlobalTheory_TrueGeo_finite_ext_one_lt
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo
namespace GlobalTheory.TrueGeo
theorem _root_.solution (F : Type) [Field F] [NumberField F] (a : AlgebraicClosure F) (ha : a ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | ∃ e : Ext v, e.w a ≠ 1}.Finite := by
  refine ((finite_ext_one_lt F a).union (finite_ext_one_lt F a⁻¹)).subset ?_
  rintro v ⟨e, he⟩
  rcases lt_or_gt_of_ne he with h | h
  · refine Or.inr ⟨e, ?_⟩
    rw [map_inv₀]
    exact (one_lt_inv₀ (e.w.pos ha)).2 h
  · exact Or.inl ⟨e, h⟩
end GlobalTheory.TrueGeo
