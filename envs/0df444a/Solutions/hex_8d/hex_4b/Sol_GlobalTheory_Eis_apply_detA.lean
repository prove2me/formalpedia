-- Prove2me | solution 1 for GlobalTheory.Eis.apply_detA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:11:19.367198+00:00
-- url     : https://prove2.me/submissions/af85c50b-b703-4639-a90d-e95950e19880

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Theorems.hex_a6.hex_8b.Thm_GlobalTheory_Doubling_aH_ioDiag
import Theorems.hex_c0.hex_ad.Thm_GlobalTheory_Doubling_exists_aH_eq_of_mem_ratPts
import Theorems.hex_e6.hex_2e.Thm_GlobalTheory_Doubling_gram_hdbl
import Theorems.hex_8c.hex_cc.Thm_GlobalTheory_Doubling_io_mem_GQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis
open scoped NNReal ENNReal ComplexConjugate
open Filter Topology Set MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
variable {V} {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle}
variable {m : Measure (GA D V)} {E E' : GA D (dblSp V) → ℂ} {f₁ f₂ f : GA D V → ℂ} {𝓕 : Set (GA D V)}
namespace GlobalTheory.Eis
theorem _root_.solution (hμ : IsHeckeChar D μ) {γ : GA D V} (hγ : γ ∈ GQ V) : μ (detA V γ) = 1 := by
  obtain ⟨x, hx⟩ := exists_aH_eq_of_mem_ratPts (ioDiag (gram_hdbl V) γ) (io_mem_GQ V hγ hγ)
  rw [← aH_ioDiag (gram_hdbl V), hx]
  exact hμ.2 x
end GlobalTheory.Eis
