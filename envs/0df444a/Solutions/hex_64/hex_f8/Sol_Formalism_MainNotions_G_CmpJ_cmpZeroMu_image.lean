-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.cmpZeroMu_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:30:55.242042+00:00
-- url     : https://prove2.me/submissions/32a36449-4fc5-4884-bad4-51a3adfb6f1c

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution : cmpZeroMu c Tw u μ w h '' (((Tw.fm u μ).lat 0).L : Set _) =
    c.cmp u w h '' (((D.fm u).lat 0).L : Set _) := by
  ext F
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(Tw.e0 u μ).symm y, ?_, rfl⟩
    rw [SetLike.mem_coe, Tw.twist_preserves_base_lattice u μ, LinearEquiv.apply_symm_apply]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Tw.e0 u μ x, (Tw.twist_preserves_base_lattice u μ x).1 hx, comparison_zero_weight_base c Tw u μ w h x⟩
end Formalism.MainNotions.G.CmpJ
