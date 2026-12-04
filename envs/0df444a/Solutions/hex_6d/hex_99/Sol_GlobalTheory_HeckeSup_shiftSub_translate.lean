-- Prove2me | solution 1 for GlobalTheory.HeckeSup.shiftSub_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:06:18.160238+00:00
-- url     : https://prove2.me/submissions/fba1272f-ea0f-48eb-93b2-54442b02f703

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShiftSubTranslate
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSup
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Lev ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {Γ G : Type} [Group Γ] [Group G] (L : G → Γ → Prop) (u : Γ → ℂ)
variable {L u}
namespace GlobalTheory.HeckeSup
theorem _root_.solution (hmul : ∀ g g' k k', L g k → L g' k' → L (g * g') (k * k')) {c : ℂ} {z : G}
    (hz : z ∈ Subgroup.center G) {k₀ : Γ} (h₀ : L z k₀) {Φ : Γ → ℂ} (hΦ : Φ ∈ shiftSub L u c k₀) {g : G} {k : Γ}
    (hk : L g k) : (fun h => Φ (h * k)) ∈ shiftSub L u c k₀ := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := hΦ
  have key : ∀ g' k', L g' k' → ∀ h, u (h * k') * Φ (h * k' * k) = u h * Φ (h * k' * k) := fun g' k' hk' h => by
    rw [← a1 g k hk, mul_assoc, a1 _ _ (hmul _ _ _ _ hk' hk)]
  refine ⟨⟨key, fun g' k' k'' h1 h2 h => ?_⟩, fun h => ?_⟩
  · show Φ (h * k' * k) = Φ (h * k'' * k)
    rw [mul_assoc, mul_assoc, a2 _ _ _ (hmul _ _ _ _ h1 hk) (hmul _ _ _ _ h2 hk)]
  · show Φ (h * k) = c * u h * Φ (h * k₀ * k)
    have e : L (z * g) (k * k₀) := (Subgroup.mem_center_iff.1 hz g) ▸ hmul _ _ _ _ hk h₀
    rw [a3 (h * k), mul_assoc c, ← a1 z k₀ h₀, mul_assoc h, a1 _ _ e, a2 _ _ _ e (hmul _ _ _ _ h₀ hk), mul_assoc h, mul_assoc c]
end GlobalTheory.HeckeSup
