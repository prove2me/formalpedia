-- Prove2me | solution 2 for GlobalTheory.ExpUniqCh0.SqZeroFactor.isLocalHom_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T21:00:36.025009+00:00
-- url     : https://prove2.me/submissions/11a9b9a4-aa65-4513-ae44-07f8dea6d409

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_8e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSquareZeroLiftLocal
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpUniqCh0 GlobalTheory.ExpUniqCh0.SqZeroFactor
namespace GlobalTheory.ExpUniqCh0.SqZeroFactor
theorem _root_.solution {S R : Type} [Field S] [CommRing R] [Nontrivial R] (f : S →+* R) : IsLocalHom f := by
  constructor
  intro a ha
  by_cases h : a = 0
  · subst h
    rw [map_zero] at ha
    exact absurd ha not_isUnit_zero
  · exact Ne.isUnit h
end GlobalTheory.ExpUniqCh0.SqZeroFactor
