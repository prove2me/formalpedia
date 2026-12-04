-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.isRes_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:18:28.383487+00:00
-- url     : https://prove2.me/submissions/1094f6bf-2d89-402b-8659-41f653ea6057

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_a0.hex_60.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_one
import Theorems.hex_2c.hex_76.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism.REAL (GlRel qdet qminor Tm)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.BackProof
variable {M : Type} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}
namespace GlobalTheory.CompanionTheory.RgExhHecke.BackProof
theorem _root_.solution (e : ℤˣ) :
    IsRes S (((e : ℤ) : Module.End ℂ M)) (((e : ℤ) : Module.End ℂ S)) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa using isRes_one
  · simpa using isRes_one.neg
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
