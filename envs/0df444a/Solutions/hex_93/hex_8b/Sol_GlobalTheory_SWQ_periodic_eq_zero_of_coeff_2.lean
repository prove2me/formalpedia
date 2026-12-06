-- Prove2me | solution 2 for GlobalTheory.SWQ.periodic_eq_zero_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:44:52.191485+00:00
-- url     : https://prove2.me/submissions/4b22c7f5-bd9c-488b-9b8a-9954c509ea61

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_ae.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacterStatement
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOneStatement
import Definitions.hex_22.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeff
import Theorems.hex_36.hex_3b.Thm_GlobalTheory_SWQ_FZero_eq_zero_of
import Theorems.hex_71.hex_51.Thm_GlobalTheory_T_numberField_self_annihilator_adeleCharacter
import Theorems.hex_54.hex_31.Thm_GlobalTheory_T_rationalVectors_adeles_fundamentalDomain_mass_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.SWQ
namespace GlobalTheory.SWQ
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (ψ : AddChar (AF F) ℂ)
    (lam : InfinitePlace F → ℝ) (ν : Measure (AF F)) (a : Fin N → F), Ctx ψ lam ν a →
    ∀ D : Set (Fin N → AF F), IsAddFundamentalDomain (AddSubgroup.closure (Set.range (rat : (Fin N → F) →
      (Fin N → AF F)))) D (muV N ν) → muV N ν D = 1 → ∀ P : (Fin N → AF F) → ℂ, Continuous P →
    (∀ ξ u, P (rat ξ + u) = P u) →
    (∀ ξ : Fin N → F, ∫ u in D, P u * ψ (-(Bd (AF F) a u (rat ξ))) ∂(muV N ν) = 0) → P = 0 := by
  intro F _ _ N ψ lam ν a hctx D hD hD1 P hPc hPp hcoef
  obtain ⟨hTR, hψ, -, hcov, ha⟩ := hctx
  obtain ⟨hμ, hL, -, ⟨K, hK, hKc⟩, -⟩ := GlobalTheory.T.rationalVectors_adeles_fundamentalDomain_mass_one F N ν hcov
  exact FZero.eq_zero_of ψ a hψ (GlobalTheory.T.numberField_self_annihilator_adeleCharacter F hTR ψ hψ).2 ha hL hK hKc (muV N ν) hμ D hD
    (by rw [hD1]; exact ENNReal.one_ne_top) P hPc hPp hcoef
end GlobalTheory.SWQ
