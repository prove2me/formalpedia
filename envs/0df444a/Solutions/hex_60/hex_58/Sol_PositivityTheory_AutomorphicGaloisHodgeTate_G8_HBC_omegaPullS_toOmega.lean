-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC.omegaPullS_toOmega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:59:05.945137+00:00
-- url     : https://prove2.me/submissions/989a7431-585e-49c1-a6f6-86f28f161959

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_50.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_HodgeBC_map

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
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8 PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
variable {k k' : Type} [CommRing k] [CommRing k'] {φ : k →+* k'} {X X' : Scheme.{0}}
  {s : X ⟶ Sp k} {s' : X' ⟶ Sp k'} {g : X' ⟶ X}
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
theorem _root_.solution (hg : g ≫ s = s' ≫ spMap φ) (j : ℕ) (U : X.Opens) (x : OmU s U j) :
    (omegaPullS hg j).val.app (op U) ((toOmega s j).app (op U) x) =
      (toOmega s' j).app (op (g ⁻¹ᵁ U)) (formPullS hg U j x) := by
  have h := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv_unit
    (formsPre s j) ((Scheme.Modules.pushforward g).obj (Omega s' j)) (omegaPullS hg j)
  rw [omegaPullS, Equiv.apply_symm_apply] at h
  have h2 := congrArg (fun ψ ↦ (ψ.app (op U)).hom x) h
  exact h2.symm
end PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
