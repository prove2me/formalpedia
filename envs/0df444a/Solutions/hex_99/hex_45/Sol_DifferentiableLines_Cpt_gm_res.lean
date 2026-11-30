-- Prove2me | solution 1 for DifferentiableLines.Cpt.gm_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:24:02.185512+00:00
-- url     : https://prove2.me/submissions/6cffa8f6-c224-403e-86a2-c31dd64324a7

import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_CompactSpaceOfIsProper
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DifferentiableLines DifferentiableLines.Cpt
open AlgebraicGeometry CategoryTheory Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Points
variable {B : Type} (𝒰 : Ultrafilter B)
variable {X : Scheme.{0}} (e : B → (Sp ℂ ⟶ X))
namespace DifferentiableLines.Cpt
theorem _root_.solution {W W' : X.Opens} (i : W' ≤ W) (h : ∀ᶠ b in (𝒰 : Filter B), ⊤ ≤ e b ⁻¹ᵁ W') (f : Γ(X, W)) :
    gm 𝒰 e W' ((X.presheaf.map (homOfLE i).op).hom f) = gm 𝒰 e W f :=
  Germ.coe_eq.2 (h.mono fun _ hb => valR_res _ i hb f)
end DifferentiableLines.Cpt
