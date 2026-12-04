-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:08:32.494163+00:00
-- url     : https://prove2.me/submissions/ad6ac1a4-2c99-4f2a-aca4-061dd47033e4

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_2e.hex_4a.Thm_Formalism_REAL_qDetCentral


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
variable {n : ℕ} {X : GMod n} {χ : Fin n → ℂ} {s : Fin n}
namespace GlobalTheory.CompanionTheory.RgExhHecke.BackProof
theorem _root_.solution (X : GMod n) (N : Module.End ℂ X.V) (Y c : ℂ)
    (hN : N = qdet X.E Y - c • (1 : Module.End ℂ X.V)) (a b : Fin n) : Commute N (X.E a b) := by
  have h : Commute (qdet X.E Y) (X.E a b) := Formalism.REAL.qDetCentral _ n X.E X.gl Y a b
  rw [hN]
  exact h.sub_left ((Commute.one_left _).smul_left _)
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
