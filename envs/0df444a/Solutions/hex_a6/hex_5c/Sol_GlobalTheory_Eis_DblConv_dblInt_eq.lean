-- Prove2me | solution 1 for GlobalTheory.Eis.DblConv.dblInt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:15:33.401319+00:00
-- url     : https://prove2.me/submissions/2753cffe-79b9-4743-8d6f-f2bcd19bd1c5

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Theorems.hex_7a.hex_74.Thm_GlobalTheory_Eis_dblIntegrandQ_mk
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
variable [SigmaFinite m]
variable [m.IsMulLeftInvariant]
namespace GlobalTheory.Eis
namespace DblConv
theorem _root_.solution (hc : DblConv V μ m E f₁ f₂) (h : IsFundamentalDomain (GQ V) 𝓕 m) :
    IntegrableOn (dblIntegrand V μ E f₁ f₂) (𝓕 ×ˢ 𝓕) (m.prod m) ∧
      dblInt V μ m E f₁ f₂ = ∫ g in 𝓕 ×ˢ 𝓕, dblIntegrand V μ E f₁ f₂ g ∂m.prod m := by
  have h1 := (measurePreserving_mk h).prod (measurePreserving_mk h)
  have e : dblIntegrandQ V μ E f₁ f₂ ∘ Prod.map (mk (GQ V)) (mk (GQ V)) = dblIntegrand V μ E f₁ f₂ :=
    funext fun g => dblIntegrandQ_mk hc.1 g.1 g.2
  rw [IntegrableOn, ← Measure.prod_restrict, ← e]
  refine ⟨h1.integrable_comp_of_integrable hc.2, ?_⟩
  have h2 := hc.2.1
  rw [dblInt, autMeasure, ← h1.map_eq] at *
  exact integral_map h1.measurable.aemeasurable h2
end DblConv
end GlobalTheory.Eis
