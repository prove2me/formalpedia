-- Prove2me | solution 1 for GlobalTheory.Grow.RapidDec.of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:30:48.399445+00:00
-- url     : https://prove2.me/submissions/b05798f8-0678-4f2f-9ac0-a6d5ce3026d0

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
variable {X : Type} [NormedAddCommGroup X]
variable {V W}
variable (V)
variable {V}
namespace GlobalTheory.Grow
namespace RapidDec
theorem _root_.solution {Φ : GA D V → X} (hl : ∀ γ ∈ GQ V, ∀ g, Φ (γ * g) = Φ g) (hc : Continuous Φ) {S : Set (GA D V)}
    (hS : ∀ g, ∃ γ ∈ GQ V, γ * g ∈ S) (h : ∀ N : ℕ, ∃ C : ℝ, ∀ g ∈ S, ‖Φ g‖ * height V g ^ N ≤ C) : RapidDec V Φ := by
  refine ⟨hl, hc, fun N => (h N).imp fun C hC g => ?_⟩
  obtain ⟨γ, hγ, hg⟩ := hS g
  rw [← hl γ hγ g]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (quotHeight_pos V g).le (quotHeight_le V g hγ) N)
    (norm_nonneg _)).trans (hC _ hg)
end RapidDec
end GlobalTheory.Grow
