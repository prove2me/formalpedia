-- Prove2me | solution 2 for GlobalTheory.ConnCocycle.sndK_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:18.899858+00:00
-- url     : https://prove2.me/submissions/77e0a8a2-3572-479b-ae2c-d2c90aac250b

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormsMapOfDividedPowerDerivationStatement
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCocycleFormEqConnectionForm
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.ConnCocycle
attribute [local instance] GlobalTheory.Cris.opModule GlobalTheory.Cris.isCentralScalar_kaehler GlobalTheory.Cris.isScalarTower_kaehler
variable (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
theorem solution (c : (diagExt R B).C) : sndK R B c = Submodule.Quotient.mk (TrivSqZeroExt.snd c) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold sndK; try unfold Submodule.Quotient.mk; try unfold TrivSqZeroExt.snd; first | rfl | simp_all | ring | omega | grind | aesop)
