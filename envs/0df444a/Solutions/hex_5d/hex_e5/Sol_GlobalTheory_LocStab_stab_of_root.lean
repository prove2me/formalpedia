-- Prove2me | solution 1 for GlobalTheory.LocStab.stab_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:17:31.662675+00:00
-- url     : https://prove2.me/submissions/65c36c05-d74a-4306-9c23-7d2a283e5930

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankLocalFieldEqCardDecompositionGroup
import Theorems.hex_d9.hex_81.Thm_GlobalTheory_LocStab_ringHom_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
open GlobalTheory GlobalTheory.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LocStab
theorem _root_.solution (c : E →+* PadicAlgCl l) {α : E}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (s : E ≃ₐ[ℚ] E)
    (v : HeightOneSpectrum (𝓞 E)) (hc : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1)
    (hroot : aeval (c (s α)) (minpoly ℚ_[l] (c α)) = 0) :
    s • v.asIdeal = v.asIdeal := by
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ_[l]) (L := PadicAlgCl l)
    (Algebra.IsAlgebraic.isAlgebraic (c α)) hroot
  have hcomp : ((σ : PadicAlgCl l →+* PadicAlgCl l).comp c) = c.comp (s : E →+* E) :=
    ringHom_ext hα _ _ hσ
  have hn : ∀ x : E, ‖c (s x)‖ = ‖c x‖ := fun x => by
    have h := DFunLike.congr_fun hcomp x
    change σ (c x) = c (s x) at h
    rw [← h]
    exact (spectralNorm_eq_of_equiv σ (c x)).symm
  have hmem : ∀ x : 𝓞 E, s • x ∈ v.asIdeal ↔ x ∈ v.asIdeal := fun x => by
    rw [hc, hc]
    exact iff_of_eq (congrArg (· < (1 : ℝ)) (hn x))
  ext y
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hmem (s⁻¹ • y), smul_inv_smul]
end GlobalTheory.LocStab
