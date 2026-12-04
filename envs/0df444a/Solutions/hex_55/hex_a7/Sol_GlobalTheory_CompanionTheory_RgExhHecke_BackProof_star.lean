-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:03:50.982382+00:00
-- url     : https://prove2.me/submissions/7dc6bb84-f41a-4bae-91d4-971971bd6bf5

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_47.hex_1a.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_qdet_on_step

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
theorem _root_.solution (hQ : QdetTens) (hS : ScalChar (step X (χ s)) (χ + Pi.single s 1)) (Y : ℂ) (f : Fin n → X.V)
    (hf : f ∈ stepSub X (χ s)) (i : Fin n) :
    capP (χ + Pi.single s 1) Y • ((Y + cn n) • f i + om X f i) =
      qdet X.E (Y + cn n) ((Y + cn n + 1) • f i + om X f i) := by
  have hom : om X f ∈ stepSub X (χ s) :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (om X)) _ hf
  have hmem : (Y + cn n) • f + om X f ∈ stepSub X (χ s) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hf) hom
  have h := congrFun (LinearMap.congr_fun (hQ n X (Y + cn n)) f) i
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply] at h
  rw [qdet_on_step hS Y _ hmem] at h
  simpa using h
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
