-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.qdet_on_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:41:26.101046+00:00
-- url     : https://prove2.me/submissions/55f8d114-85e8-42a3-b414-0b25d18aaf04

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_38.hex_18.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_qdet
import Theorems.hex_77.hex_fb.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_cn_def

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
theorem _root_.solution (hS : ScalChar (step X (χ s)) (χ + Pi.single s 1)) (Y : ℂ) (f : Fin n → X.V)
    (hf : f ∈ stepSub X (χ s)) :
    qdet (tensE X) (Y + cn n) f = capP (χ + Pi.single s 1) Y • f := by
  have r := isRes_qdet (S := stepSub X (χ s)) (tensE X) (step X (χ s)).E
    (fun a b _ => rfl) (Y + cn n) ⟨f, hf⟩
  have h := hS Y
  rw [← cn_def] at h
  let z : (step X (χ s)).V := ⟨f, hf⟩
  have h' : (qdet (step X (χ s)).E (Y + cn n)) z = capP (χ + Pi.single s 1) Y • z := by
    rw [h]
    rfl
  exact r.symm.trans (congrArg (fun z : stepSub X (χ s) => (z : Fin n → X.V)) h')
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
