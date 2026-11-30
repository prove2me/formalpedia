-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.exists_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:08:50.596268+00:00
-- url     : https://prove2.me/submissions/b4b6c173-9ad7-45ad-968b-7caa5a9f9144

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E4
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R)
variable [GradedAlgebra 𝒜]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution {𝔮 : Ideal R} (h : IsRel 𝒜 𝔮) {d : Deg k} (hd : 0 ≤ d) : ∃ σ ∈ 𝒜 d, σ ∉ 𝔮 := by
  have h1 : ∀ i, ∃ τ ∈ 𝒜 (e i), τ ∉ 𝔮 := by
    intro i
    by_contra hc
    push Not at hc
    apply h.rel
    calc Irr 𝒜 ≤ Ideal.span (𝒜 (e i) : Set R) :=
          Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))
      _ ≤ 𝔮 := Ideal.span_le.mpr hc
  choose τ hτ hτn using h1
  refine ⟨∏ i, τ i ^ (d i).toNat, ?_, ?_⟩
  · have h2 := SetLike.prod_mem_graded 𝒜 (fun i => (d i).toNat • e i) (fun i => τ i ^ (d i).toNat)
      (F := Finset.univ) (fun i _ => SetLike.pow_mem_graded _ (hτ i))
    have h3 : ∑ i, (d i).toNat • (e i : Deg k) = d := by
      ext j
      simp [e, Finset.sum_apply, Pi.single_apply]
      exact hd j
    rwa [h3] at h2
  · intro hc
    obtain ⟨i, _, hi⟩ := (h.prime.prod_mem_iff).mp hc
    exact hτn i (h.prime.mem_of_pow_mem _ hi)
end Formalism.MainNotions.V.Pf.V2.Calc.E4
