-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.omegaPull_toOmega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:43:36.65885+00:00
-- url     : https://prove2.me/submissions/34c3abfa-2d64-46a0-82f4-ab0424270ca9

import Mathlib
import Definitions.hex_66.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_HdimEqZeroOfSubsingleton
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X : Scheme.{0}}
variable {X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k} {f : X' ⟶ X}
namespace GlobalTheory.HodgeCoh
theorem _root_.solution (hf : f ≫ s = s') (j : ℕ) (U : X.Opens) (x : OmU s U j) :
    (omegaPull hf j).val.app (op U) ((toOmega s j).app (op U) x) =
      (toOmega s' j).app (op (f ⁻¹ᵁ U)) (formPull hf U j x) := by
  have h := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv_unit
    (formsPre s j) ((Scheme.Modules.pushforward f).obj (Omega s' j)) (omegaPull hf j)
  rw [omegaPull, Equiv.apply_symm_apply] at h
  have h2 := congrArg (fun φ ↦ (φ.app (op U)).hom x) h
  exact h2.symm
end GlobalTheory.HodgeCoh
