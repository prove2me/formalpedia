-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.sum_single_none
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:38:32.827467+00:00
-- url     : https://prove2.me/submissions/4b0a3996-354a-4a7f-b18e-c512c815a17b

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_c1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsMultiHomogIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
namespace GlobalTheory.CompanionTheory.Ar.Tw
theorem _root_.solution {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)] (j : Fin 2) (o : Option K) :
    ∑ i, (Finsupp.single (⟨none, j⟩ : Σ o, Tb ι o) 2) ⟨o, i⟩ = o.elim 2 (fun _ => 0) := by
  classical
  cases o with
  | none =>
    simp only [Option.elim_none]
    refine (Fintype.sum_equiv (show Tb ι none ≃ Fin 2 from Equiv.refl _) _
      (fun i : Fin 2 => (Finsupp.single (⟨none, j⟩ : Σ o, Tb ι o) 2) ⟨none, i⟩) (fun _ => rfl)).trans ?_
    rw [Fin.sum_univ_two]
    fin_cases j <;> simp [Finsupp.single_apply] <;>
      (intro h
       have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
       have h3 := congrArg (fun t : Fin 2 => (t : ℕ)) h2
       exact absurd h3 (by decide))
  | some k =>
    simp only [Option.elim_some]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finsupp.single_apply, if_neg]
    intro h
    have h0 := congrArg (fun z : (o : Option K) × Tb ι o => z.1) h
    simp at h0
end GlobalTheory.CompanionTheory.Ar.Tw
