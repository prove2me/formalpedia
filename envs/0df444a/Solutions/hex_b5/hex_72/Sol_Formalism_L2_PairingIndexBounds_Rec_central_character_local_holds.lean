-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.central_character_local_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:43:48.117184+00:00
-- url     : https://prove2.me/submissions/87e53b3f-91f4-496a-905a-82d928c12940

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_56.hex_57.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_CentralCharacterLocalHolds
import Theorems.hex_b7.hex_69.Thm_Formalism_L2_PairingIndexBounds_Rec_ccE_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution : CcLoc := by
  intro D cc hcc P
  classical
  have hI : ccE D cc ≠ ⊥ := ccE_ne_bot D cc hcc
  have hlt : ccE D cc * P.asIdeal < ccE D cc := by
    refine lt_of_le_of_ne Ideal.mul_le_left fun h => ?_
    have : ccE D cc * P.asIdeal = ccE D cc * ⊤ := by rw [h, Ideal.mul_top]
    exact P.isPrime.ne_top (mul_left_cancel₀ hI this)
  obtain ⟨γ, hγI, hγP⟩ := SetLike.exists_of_lt hlt
  have hγ0 : γ ≠ 0 := by rintro rfl; exact hγP (Submodule.zero_mem _)
  obtain ⟨J, hJ⟩ : ccE D cc ∣ Ideal.span {γ} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hγI)
  have hJP : ¬ J ≤ P.asIdeal := by
    intro hJ'
    apply hγP
    have : Ideal.span {γ} ≤ ccE D cc * P.asIdeal := by rw [hJ]; exact Ideal.mul_mono_right hJ'
    exact this (Ideal.mem_span_singleton_self γ)
  obtain ⟨t, htJ, htP⟩ := SetLike.not_le_iff_exists.1 hJP
  refine ⟨γ, hγ0, hγI, t, htP, fun c hc => ?_⟩
  have : t * c ∈ Ideal.span {γ} := by rw [hJ, mul_comm t c]; exact Ideal.mul_mem_mul hc htJ
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.1 this
  exact ⟨o, by rw [← ho, mul_comm]⟩
end Formalism.L2.PairingIndexBounds.Rec
