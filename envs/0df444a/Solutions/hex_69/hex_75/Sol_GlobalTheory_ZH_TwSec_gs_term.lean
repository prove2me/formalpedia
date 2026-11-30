-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.gs_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:06:57.821052+00:00
-- url     : https://prove2.me/submissions/d1486a9c-1a75-4724-a8f4-94287711aa07

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_8d.hex_64.Thm_GlobalTheory_ZH_TwSec_gs_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {k : Type} [Field k] (Φ : FibPre k) (d : ℕ) (α : Φ.E.X)
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution (l : Φ.N₀.ι) (w : Γ(Φ.E.B.left, Φ.N₀.U l)) (z : Φ.G.left) (hz : Φ.D.q.left z ∈ Φ.N₀.U l) :
    gs (𝟙 _) z ((Φ.H d).U l) (term Φ d α l w) =
      (Φ.D.q.left.stalkMap z).hom (gs (𝟙 _) (Φ.D.q.left z) _ w) * (mg Φ.D α z (Φ.ch l)).val :=
  (gs_mul (𝟙 _) z (Φ.D.q.left ⁻¹ᵁ Φ.N₀.U l) hz _ _).trans (congrArg₂ (· * ·)
    ((gs_pull (𝟙 _) Φ.D.q.left z _ hz w).trans (by rw [Category.id_comp, gs_stalkMap _ z _ hz]))
    (gs_mono Φ.D α z _ _ _ hz))
end GlobalTheory.ZH.TwSec
