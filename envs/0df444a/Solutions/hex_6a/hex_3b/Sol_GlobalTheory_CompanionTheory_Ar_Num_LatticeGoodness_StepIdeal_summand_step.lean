-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal.summand_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:34:58.30856+00:00
-- url     : https://prove2.me/submissions/d4570315-24fc-4b68-af84-c825274e8eb2

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_a5.hex_de.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeSummandStatement
import Definitions.hex_cb.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeSummandCriterionStatement
import Definitions.hex_b8.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeFibreIdealLocallyFree
import Theorems.hex_a7.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_StepIdeal_mem_annSub_iff
import Theorems.hex_51.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_StepIdeal_mem_ker_stepCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal
theorem _root_.solution {n : ℕ} {L : AddSubgroup (Fin n → Ω)} (i : Fin n)
    (h : Summand L (annSub Ω n ((i : ℕ) + 1))) :
    Summand (L.comap (annSub Ω n i).subtype.toAddMonoidHom) (LinearMap.ker (stepCoord Ω i)) := by
  obtain ⟨ρ, h1, h2, h3⟩ := h
  have hle : ∀ v, ρ v ∈ annSub Ω n i := fun v =>
    mem_annSub_iff.2 fun j hj => mem_annSub_iff.1 (h1 v) j (Nat.lt_succ_of_lt hj)
  refine ⟨(ρ.comp (annSub Ω n i).subtype).codRestrict _ fun v => hle _, fun v => ?_, fun u hu => ?_,
    fun v hv => ?_⟩
  · rw [mem_ker_stepCoord]
    exact h1 _
  · apply Subtype.ext
    exact h2 _ ((mem_ker_stepCoord i u).1 hu)
  · exact h3 _ hv
end GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal
