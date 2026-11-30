-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:35:19.525917+00:00
-- url     : https://prove2.me/submissions/cf80142d-a0d1-43b8-9cb4-846e3fced13d

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_30.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FilteredExactSequenceProjectorBundlesStatement
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleBasisLatticeBundleFreeStatement
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
import Definitions.hex_34.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealDescendingOneDimQuotientStatement
import Definitions.hex_53.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExist
import Theorems.hex_e5.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_step
import Theorems.hex_3b.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_frobT_iterate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
variable {K : Type} [Field K] {C : ACurve K} {p : ℕ} [Fact p.Prime] [CharP K p] {O : Type}
  [CommRing O] [StarRing O] {d : ℕ} (D : ConjData C p O d) (k : Type) [Field k] [Algebra k K]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
theorem _root_.solution [Finite k] [CharP k p] (hk : ∀ i (c : k), C.v i (algebraMap k K c) ≤ 1)
    (x : TensorProduct ℤ k O) (hx : IsIdempotentElem x) :
    subDeg C D.H (LinearMap.range (act k D.ρH x)) = 0 := by
  haveI := Fintype.ofFinite k
  obtain ⟨n, hp, hc⟩ := FiniteField.card k p
  have hn : ∀ c : k, c ^ p ^ (n : ℕ) = c := fun c => by rw [← hc]; exact FiniteField.pow_card c
  have key : ∀ j : ℕ, IsIdempotentElem ((frobT k O p)^[j] x) ∧
      subDeg C D.H (LinearMap.range (act k D.ρH ((frobT k O p)^[j] x))) =
        (p : ℤ) ^ j * subDeg C D.H (LinearMap.range (act k D.ρH x)) := by
    intro j
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · unfold IsIdempotentElem; rw [← map_mul, ih.1.eq]
      · rw [step D k hk _ ih.1, ih.2, pow_succ]; ring
  have h := (key n).2
  rw [frobT_iterate k (n : ℕ) hn x] at h
  have h1 : (1 : ℤ) < (p : ℤ) ^ (n : ℕ) :=
    one_lt_pow₀ (by exact_mod_cast hp.one_lt) n.ne_zero
  by_contra h0
  have : (p : ℤ) ^ (n : ℕ) = 1 := by
    have := mul_right_cancel₀ h0 (show (p : ℤ) ^ (n : ℕ) * _ = 1 * _ by rw [one_mul]; exact h.symm)
    exact this
  omega
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
