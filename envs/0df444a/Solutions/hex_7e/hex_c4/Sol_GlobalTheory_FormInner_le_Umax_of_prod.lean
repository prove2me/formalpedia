-- Prove2me | solution 1 for GlobalTheory.FormInner.le_Umax_of_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:02:06.487541+00:00
-- url     : https://prove2.me/submissions/ae73753c-80f8-4963-97e7-71601cb20308

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeAleph0SmoothIrreducibleUnitaryAdelic
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSplitPlaceEqFixedTypePrimePlace
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOrIsConjPlaceOfOverSplitPlace
import Definitions.hex_3d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitOfGPl
import Theorems.hex_b2.hex_7d.Thm_GlobalTheory_FormInner_mem_ALint_of_comp
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain GlobalTheory.HeightCounting
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FormInner
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
open GlobalTheory.InertUmax
namespace GlobalTheory.FormInner
theorem _root_.solution {J : Subgroup (GAf L n)} (hJ : NG.IsProdLevel J)
    (h : ∀ v, ∀ κ ∈ J, TrivOutside {v} κ → κ ∈ Umax L n) : J ≤ Umax L n := by
  intro κ hκ i j
  refine mem_ALint_of_comp _ fun w => ?_
  obtain ⟨κ', h1, h2, h3⟩ := hJ κ hκ w
  exact ⟨_, h w κ' h1 h2 i j, congrFun (congrFun h3 i) j⟩
end GlobalTheory.FormInner
