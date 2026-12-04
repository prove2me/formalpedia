-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.Dual.iso_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:24:26.70848+00:00
-- url     : https://prove2.me/submissions/182777a7-76bc-4cf7-b39a-3988d1b1f305

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_cc.hex_d6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantEquality
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_c0.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InfinitesimalCharacterStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_35.hex_51.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeDualityFacts
import Theorems.hex_07.hex_a3.Thm_GlobalTheory_CompanionTheory_RgExhHecke_Dual_stepSub_tw
import Theorems.hex_14.hex_41.Thm_GlobalTheory_CompanionTheory_RgExhHecke_Dual_tw_tens
import Theorems.hex_e6.hex_13.Thm_GlobalTheory_CompanionTheory_RgExhHecke_StepCharPf_Rs_ext
import Theorems.hex_ad.hex_1c.Thm_GlobalTheory_T_QuantumDeterminantEquality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.Dual
open _root_.CompanionTheory.RgExh _root_.CompanionTheory.RgExh.Hk Formalism.REAL ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
variable {n : ℕ}
set_option maxHeartbeats 200000
namespace GlobalTheory.CompanionTheory.RgExhHecke.Dual
theorem _root_.solution (X : GMod n) (z : ℂ) (hB : ∀ a b, ∀ x ∈ backSub X z, (tensD X).E a b x ∈ backSub X z) :
    Iso (tw (step (tw X) (-z))) (back X z hB) := by
  let S : Submodule ℂ (Fin n → X.V) := stepSub (tw X) (-z)
  let e : ↥S ≃ₗ[ℂ] ↥(backSub X z) := LinearEquiv.ofEq S (backSub X z) (stepSub_tw X z)
  have l0 : ∀ w : ↥S, Subtype.val (e w) = Subtype.val w := fun w => LinearEquiv.coe_ofEq_apply _ w
  refine ⟨e, ?_⟩
  intro a b x
  apply Subtype.ext
  let y : Fin n → X.V := Subtype.val (show ↥S from x)
  have l1 : Subtype.val (show ↥S from (tw (step (tw X) (-z))).E a b x) = -(tensE (tw X) b a y) := rfl
  have r1 : ∀ w : ↥(backSub X z), Subtype.val ((back X z hB).E a b w) =
      ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.tensVd X.E a b w.val := fun _ => rfl
  exact (l0 _).trans (l1.trans ((tw_tens X a b y).trans
    ((congrArg (ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.tensVd X.E a b) (l0 x).symm).trans (r1 (e x)).symm)))
end GlobalTheory.CompanionTheory.RgExhHecke.Dual
