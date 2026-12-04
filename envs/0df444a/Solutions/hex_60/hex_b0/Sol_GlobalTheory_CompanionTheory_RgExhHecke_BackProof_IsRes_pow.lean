-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.IsRes.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:09:16.567827+00:00
-- url     : https://prove2.me/submissions/b7d225fa-fd7f-4ab3-b4fa-b9f901746048

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_a0.hex_60.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_one
import Theorems.hex_cc.hex_cf.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_mul
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_CompanionTheory_RgExhHecke_CayleyOm_PolF_mul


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
namespace IsRes
theorem _root_.solution {T : Module.End ℂ M} {T' : Module.End ℂ S} (h : IsRes S T T') (k : ℕ) :
    IsRes S (T ^ k) (T' ^ k) := by
  induction k with
  | zero => simpa using isRes_one
  | succ k ih => simpa [pow_succ] using ih.mul h
end IsRes
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
