-- Prove2me | solution 1 for GlobalTheory.GalTrace.hodgePull_hodgeTrace_hodgePull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:17:56.637631+00:00
-- url     : https://prove2.me/submissions/2b9b835e-09fa-4630-8b49-b6cee8bd3c51

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_98.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgeTraceHodgePull
import Theorems.hex_13.hex_49.Thm_GlobalTheory_GalTrace_omegaTrace_omegaPull
import Theorems.hex_be.hex_14.Thm_GlobalTheory_GalTrace_hodgePull_hodgeTrace
import Theorems.hex_71.hex_b7.Thm_GlobalTheory_GalTrace_appSec_secTrace
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
open Opposite TensorProduct Limits GlobalTheory.Points
noncomputable section
open GlobalTheory GlobalTheory.GalTrace
namespace GlobalTheory.GalTrace
theorem _root_.solution : ∀ (Z : Scheme.{0}) (s : Z ⟶ Sp ℂ) (d : ℕ) [SmoothOfRelativeDimension d s], IsProjOver s →
  ∀ (Y : Scheme.{0}) (s' : Y ⟶ Sp ℂ) (c1 c2 : Y ⟶ Z) (h1 : c1 ≫ s = s') (h2 : c2 ≫ s = s') [IsFinite c1] [Etale c1], IsFinite c2 → Etale c2 →
  ∀ (W : Scheme.{0}) (sW : W ⟶ Sp ℂ) (π : W ⟶ Z) (hπ : π ≫ s = sW) (w : W ⟶ Y), w ≫ c1 = π → Surjective w → Surjective π →
  ∀ (G : Type) [Group G] [Fintype G] (act : G → (W ⟶ W)), GlobalTheory.W1.IsGal π hπ G act →
  (∀ a b : CxPts sW (RingHom.id ℂ), a.1 ≫ w = b.1 ≫ w ↔ ∃ g : G, act g ≫ w = w ∧ b.1 = a.1 ≫ act g) →
  ∀ (R : Finset G), (∀ g : G, ∃! r, r ∈ R ∧ act g ≫ w = act r ≫ w) →
  ∀ (hc : ∀ r : G, (act r ≫ w ≫ c2) ≫ s = sW) (a b : ℕ) (x : hodgeH s a b),
  hodgePull hπ a b (hodgeTrace h1 a b (hodgePull h2 a b x)) = ∑ r ∈ R, hodgePull (hc r) a b x := by
  intro Z s d _ _ Y s' c1 c2 h1 h2 _ _ _ _ W sW π hπ w hw hws _ G _ _ act hG hst R hR hc a b x
  haveI : Smooth s := SmoothOfRelativeDimension.smooth d s
  have hσ : ∀ r, (act r ≫ w) ≫ c1 = π := fun r ↦ by rw [Category.assoc, hw, hG.act_comp]
  have hσs : ∀ r, (act r ≫ w) ≫ s' = sW := fun r ↦ by rw [← h1, ← Category.assoc, hσ, hπ]
  rw [hodgePull_hodgeTrace h1 hπ R hσ hσs a (omegaTrace_omegaPull h1 hπ R hσ hσs
    (appSec_secTrace h1 hπ hw hG hst hR hσ) a)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h : ((act r ≫ w) ≫ c2) ≫ s = sW := by rw [Category.assoc (act r), hc]
  have hcongr : ∀ {f f' : W ⟶ Z} (_ : f = f') (hf : f ≫ s = sW) (hf' : f' ≫ s = sW),
      hodgePull hf a b x = hodgePull hf' a b x := fun e _ _ ↦ by subst e; rfl
  exact (hodgePull_comp h2 (hσs r) h a b x).trans (hcongr (Category.assoc _ _ _) _ _)
end GlobalTheory.GalTrace
