-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.deg_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:23:00.520744+00:00
-- url     : https://prove2.me/submissions/e6f1f466-c3bd-422f-9ae3-5ec8e8076d3f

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
import Theorems.hex_c9.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_subDeg_bot
import Theorems.hex_98.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_idealV_bot
import Theorems.hex_6a.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_idealV_span
import Theorems.hex_6e.hex_74.Thm_GlobalTheory_T_algebra_action_bundle_filtration_step
import Theorems.hex_ce.hex_48.Thm_GlobalTheory_T_ideal_descending_one_dim_quotient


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
variable {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
theorem _root_.solution (L : C.I → AddSubgroup V) (k A : Type) [Field k] [Algebra k K] [CommRing A]
    [Algebra k A] [Finite A] (τ : A →+* Module.End K V) (r : ℕ) (χ : A →ₐ[k] k) (e : A)
    (hL : IsBun C L) (hτ : ∀ a, IsHom C L L (τ a))
    (hτk : ∀ (c : k) (x : V), τ (algebraMap k A c) x = algebraMap k K c • x)
    (hk : ∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) (hfree : ∀ i, FreeAt C k τ L r i)
    (he : IsIdempotentElem e) (h1 : χ e = 1)
    (hnil : ∀ t ∈ RingHom.ker χ, IsNilpotent (e * t)) :
    ∃ n : ℕ, 0 < n ∧ subDeg C L (LinearMap.range (τ e)) =
      n * deg C (quot C L (idealV τ (RingHom.ker χ))) := by
  haveI : Finite (Ideal A) :=
    Finite.of_injective (fun J : Ideal A => (J : Set A)) SetLike.coe_injective
  have claim : ∀ J : Ideal A, J ≤ Ideal.span {e} → ∃ n : ℕ,
      subDeg C L (idealV τ J) = n * deg C (quot C L (idealV τ (RingHom.ker χ))) ∧
        (J ≠ ⊥ → 0 < n) := by
    intro J
    induction J using WellFoundedLT.induction with
    | ind J ih =>
      intro hJ
      by_cases h0 : J = ⊥
      · subst h0
        exact ⟨0, by rw [idealV_bot, subDeg_bot]; simp, fun h => absurd rfl h⟩
      · obtain ⟨J₁, t, l, hlt, ht, hJt, hm, hl0, hl1⟩ :=
          GlobalTheory.T.ideal_descending_one_dim_quotient k A χ e J he h1 hnil hJ h0
        obtain ⟨n, hn, -⟩ := ih J₁ hlt (hlt.le.trans hJ)
        refine ⟨n + 1, ?_, fun _ => Nat.succ_pos n⟩
        rw [GlobalTheory.T.algebra_action_bundle_filtration_step K C V L k A τ r χ J₁ J t l hL hτ hτk hk hfree hlt.le ht hJt hm hl0 hl1, hn]
        push_cast; ring
  have he0 : Ideal.span {e} ≠ ⊥ := by
    intro h
    have : e = 0 := Ideal.span_singleton_eq_bot.1 h
    rw [this, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨n, hn, hpos⟩ := claim _ le_rfl
  exact ⟨n, hpos he0, by rw [← idealV_span, hn]⟩
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
