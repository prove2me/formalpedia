-- Prove2me | solution 2 for GlobalTheory.T.finiteAdeleVector_annihilators_compact_open_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:07.898386+00:00
-- url     : https://prove2.me/submissions/d3bdee51-fd17-4f94-8bcb-eb14cc2d004b

import Mathlib
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_89.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasisStatement
import Theorems.hex_dd.hex_68.Thm_GlobalTheory_SWQ_finite_annihilators


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (ψ : AddChar (AF F) ℂ) (lam : InfinitePlace F → ℝ) (ν : Measure (AF F)) (a : Fin N → F), Ctx ψ lam ν a → (∀ L : AddSubgroup (Fin N → Af F), IsOpen (L : Set (Fin N → Af F)) → IsCompact {u : Fin N → Af F | ∀ y ∈ L, ψ (pairA F 0 (Bd (Af F) a u y)) = 1}) ∧ (∀ K : Set (Fin N → Af F), IsCompact K → {y : Fin N → Af F | ∀ u ∈ K, ψ (pairA F 0 (Bd (Af F) a u y)) = 1} ∈ 𝓝 0) ∧ ∀ U ∈ 𝓝 (0 : Fin N → Af F), ∃ L : AddSubgroup (Af F), IsOpen (L : Set (Af F)) ∧ IsCompact (L : Set (Af F)) ∧ ∀ u : Fin N → Af F, (∀ l, u l ∈ L) → u ∈ U := by
  first | exact @GlobalTheory.SWQ.finite_annihilators | exact GlobalTheory.SWQ.finite_annihilators | (intros; apply GlobalTheory.SWQ.finite_annihilators <;> assumption)
end _root_.GlobalTheory.T
