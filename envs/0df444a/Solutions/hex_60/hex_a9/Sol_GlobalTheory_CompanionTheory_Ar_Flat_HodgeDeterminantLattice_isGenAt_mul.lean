-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.isGenAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:35:15.924704+00:00
-- url     : https://prove2.me/submissions/38647a78-d977-47ca-868d-77d829821f86

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {F : Type} [AddCommGroup F] [Module Ω F] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
theorem _root_.solution {M L : Lat ξ Ω} {c : Ω} {p : Cpt ξ} {t s : Ω} (hM : M.IsGenAt p t) (hL : L.IsGenAt p (c * t))
    (hs : M.IsGenAt p s) : L.IsGenAt p (c * s) := by
  have hc := left_ne_zero_of_mul hL.1
  refine ⟨mul_ne_zero hc hs.1, ?_⟩
  ext y
  rw [hL.2, mem_span_iff hL.1, mem_span_iff (mul_ne_zero hc hs.1), ← div_div, ← div_div,
    ← mem_span_iff hM.1, ← mem_span_iff hs.1, hM.2.symm.trans hs.2]
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
