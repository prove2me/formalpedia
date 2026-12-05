-- Prove2me | solution 1 for GlobalTheory.SplitIdem.singleAt_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:45:30.668566+00:00
-- url     : https://prove2.me/submissions/f668578d-99f7-476a-a8e2-049cd897203a

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralIdempotentSplitPlaceCmFiniteAdeles
import Theorems.hex_30.hex_2f.Thm_GlobalTheory_SplitIdem_singleAt_ne
import Theorems.hex_16.hex_61.Thm_GlobalTheory_SplitIdem_singleAt_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitIdem
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
theorem solution (v : HeightOneSpectrum (𝓞 L⁺)) (t : v.adicCompletion L⁺) (ht : Valued.v t ≤ 1) :
    ∀ w, singleAt (L := L) v t w ∈ w.adicCompletionIntegers L⁺ := by
  intro w
  by_cases h : w = v
  · subst h
    rw [singleAt_self]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 ht
  · rw [singleAt_ne t h]
    exact zero_mem _
