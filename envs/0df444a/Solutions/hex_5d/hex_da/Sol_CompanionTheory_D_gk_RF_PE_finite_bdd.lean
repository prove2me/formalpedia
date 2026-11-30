-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.PE.finite_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:21:46.893229+00:00
-- url     : https://prove2.me/submissions/049eb1bc-414f-42fe-93bb-f87dfdd29af0

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Theorems.hex_45.hex_e5.Thm_CompanionTheory_D_gk_RF_PE_emb_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF.PE
theorem _root_.solution (hs : ∀ v (a : I.E), I.φ v (star a) = star (I.φ v a)) (B : ℝ) :
    {x : I.E | IsIntegral ℤ x ∧ ∀ v, ‖I.φ v x‖ ≤ B}.Finite := by
  refine (Embeddings.finite_of_norm_le I.E ℂ B).subset fun x hx => ⟨hx.1, fun ψ => ?_⟩
  obtain ⟨⟨v, b⟩, rfl⟩ := (emb_bij I hs).2 ψ
  cases b
  · exact hx.2 v
  · show ‖conj (I.φ v x)‖ ≤ B
    rw [Complex.norm_conj]; exact hx.2 v
end CompanionTheory.D.gk.RF.PE
