-- Prove2me | solution 1 for GlobalTheory.Eis.dblIntegrandQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:11:09.760667+00:00
-- url     : https://prove2.me/submissions/c88c022e-2001-4216-b005-5f7355e6cb33

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_aa.hex_1a.Thm_GlobalTheory_InfAdeleCM_mk_eq_iff
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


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
theorem _root_.solution (h : LeftInv ((GQ V).prod (GQ V)) (dblIntegrand V μ E f₁ f₂)) (g₁ g₂ : GA D V) :
    dblIntegrandQ V μ E f₁ f₂ (mk (GQ V) g₁, mk (GQ V) g₂) = dblIntegrand V μ E f₁ f₂ (g₁, g₂) := by
  obtain ⟨γ, e⟩ := mk_eq_iff.1 (Quotient.out_eq (mk (GQ V) g₁)).symm
  obtain ⟨δ, e'⟩ := mk_eq_iff.1 (Quotient.out_eq (mk (GQ V) g₂)).symm
  rw [← h (γ, δ) ⟨γ.2, δ.2⟩ (g₁, g₂), Prod.mk_mul_mk, e, e']
  rfl
end GlobalTheory.Eis
