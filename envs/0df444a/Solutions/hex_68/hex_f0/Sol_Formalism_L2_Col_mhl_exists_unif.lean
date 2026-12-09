-- Prove2me | solution 1 for Formalism.L2.Col.mhl_exists_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:05:09.723478+00:00
-- url     : https://prove2.me/submissions/98742a05-1525-4954-b081-314df88b2dd4

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution {Q P : Pl E} (hQP : Q ≠ P) :
    ∃ π : 𝓞 E, π ∈ Q.asIdeal ∧ π ∉ P.asIdeal ∧ π ≠ 0 ∧
      ∃ c : 𝓞 E, c ∉ Q.asIdeal ∧ ∀ p ∈ Q.asIdeal, ∃ t : 𝓞 E, c * p = π * t := by
  have h1 : ¬ Q.asIdeal ≤ Q.asIdeal ^ 2 := fun h =>
    (Ideal.pow_lt_self Q.asIdeal Q.ne_bot Q.isPrime.ne_top 2 le_rfl).not_ge h
  have h2 : ¬ Q.asIdeal ≤ P.asIdeal := fun h => hQP (HeightOneSpectrum.ext (Q.isMaximal.eq_of_le P.isPrime.ne_top h))
  obtain ⟨π, hπQ, hπ⟩ : ∃ π ∈ Q.asIdeal, π ∉ Q.asIdeal ^ 2 ∧ π ∉ P.asIdeal := by
    by_contra hcon
    push_neg at hcon
    have hsub : (Q.asIdeal : Set (𝓞 E)) ⊆ ((Q.asIdeal ^ 2 : Ideal (𝓞 E)) : Set (𝓞 E)) ∪ (P.asIdeal : Set (𝓞 E)) := by
      intro x hx
      by_cases h : x ∈ Q.asIdeal ^ 2
      · exact Or.inl h
      · exact Or.inr (hcon x hx h)
    rcases Ideal.subset_union.1 hsub with h | h
    · exact h1 h
    · exact h2 h
  have hπ0 : π ≠ 0 := fun h => hπ.1 (h ▸ Submodule.zero_mem _)
  have hle : Ideal.span {π} ≤ Q.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hπQ
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hle
  have hJQ : ¬ J ≤ Q.asIdeal := by
    intro h
    apply hπ.1
    have : Ideal.span {π} ≤ Q.asIdeal ^ 2 := by
      rw [hJ, pow_two]
      exact Ideal.mul_mono_right h
    exact this (Ideal.subset_span rfl)
  obtain ⟨c, hcJ, hcQ⟩ := Set.not_subset.1 hJQ
  refine ⟨π, hπQ, hπ.2, hπ0, c, hcQ, fun p hp => ?_⟩
  have hm : c * p ∈ Ideal.span {π} := by
    rw [hJ, mul_comm]
    exact Ideal.mul_mem_mul hcJ hp
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hm
  exact ⟨t, by rw [← ht, mul_comm]⟩
end Formalism.L2.Col
