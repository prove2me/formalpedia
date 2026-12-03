-- Prove2me | solution 1 for Formalism.HC.D7.norm_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:24:23.558415+00:00
-- url     : https://prove2.me/submissions/8a07c961-e4b8-461b-b10a-80943852b195

import Definitions.hex_55.hex_05.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ArtinMapSecondEqJacobiSym
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Definitions.hex_7f.hex_71.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_EqOfPowEqOne
import Theorems.hex_e7.hex_eb.Thm_Formalism_HC_D7_iod_fix
import Theorems.hex_5b.hex_14.Thm_Formalism_HC_D7_conj_mul_self
import Theorems.hex_1b.hex_2b.Thm_Formalism_FrobeniusOrbits_HostHyp_toHypOdd
import Theorems.hex_3f.hex_9d.Thm_Formalism_FrobeniusOrbits_Misc2_galE_one
import Theorems.hex_29.hex_3a.Thm_Formalism_FrobeniusOrbits_exists_galE_eq
import Theorems.hex_22.hex_02.Thm_Formalism_FrobeniusOrbits_galE_conjE
import Theorems.hex_a7.hex_2d.Thm_Formalism_FrobeniusOrbits_galE_injective
import Theorems.hex_6a.hex_84.Thm_Formalism_FrobeniusOrbits_galE_one
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_25.hex_1f.Thm_Formalism_HC_HostAx_exists_galE_eq
import Theorems.hex_85.hex_04.Thm_Formalism_HC_HostAx_galE_conjE
import Theorems.hex_15.hex_ec.Thm_Formalism_HC_HostAx_galE_injective
import Theorems.hex_72.hex_cf.Thm_Formalism_HC_HostAx_galE_mul
import Theorems.hex_6d.hex_3b.Thm_Formalism_HC_HostAx_galE_one
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_8b.hex_dd.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_fixK
import Theorems.hex_69.hex_3c.Thm_Formalism_TwoAdicCyclotomicDecomposition_HypQD_toHypOdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Ideal
open scoped Pointwise
noncomputable section
open Formalism Formalism.HC Formalism.HC.D7
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
variable {e q d : ℕ} (hH : HostHyp q d) {L : Type} [Field L] [NumberField L] {ζ a b : L}
  (h : IsLayer (e + 2) q d ζ a b)
include hH h
namespace Formalism.HC.D7
theorem _root_.solution (x : hostE ζ a b) (hx : ∃ m : ℕ, 0 < m ∧ x ^ m = 1) : Algebra.norm (KinE ζ a b) x = 1 := by
  classical
  have hqd := hH.toHypOdd
  have := hostE_isGalois hqd h
  have : IsGalois (KinE ζ a b) (hostE ζ a b) := IsGalois.tower_top_of_isGalois ℚ _ _
  obtain ⟨ι, hι⟩ := exists_galE_eq hqd h (((1, -1), 1) : FrobeniusOrbits.GG e)
  set s₀ := conjE hqd h * ι with hs₀
  have hg : galE e ζ a b s₀ = sg e := by
    rw [hs₀, galE_mul hqd h, galE_conjE, hι]
    exact Prod.ext (show c0 * ((1, -1) : G0) = (-1, 1) by decide) (mul_one _)
  have hΨ : galE e ζ a b s₀ ∈ Psi e := by rw [hg]; rfl
  let s : hostE ζ a b ≃ₐ[KinE ζ a b] hostE ζ a b :=
    AlgEquiv.ofRingEquiv (f := s₀.toRingEquiv) (fun y => Formalism.HermitianLattices.FiltrationBoundaryCriterion.PfN.fixK s₀ hΨ y)
  have hs : ∀ y, s y = s₀ y := fun _ => rfl
  have hsx : x * s x = 1 := by
    rw [hs, hs₀, AlgEquiv.mul_apply, iod_fix hH h ι hι x hx]
    exact conj_mul_self hH h x hx
  have hss0 : s₀ * s₀ = 1 := by
    apply galE_injective (e := e) hqd h
    rw [galE_mul hqd h, hg, galE_one hqd h]
    exact Prod.ext (show ((-1, 1) : G0) * (-1, 1) = 1 by decide) (mul_one _)
  have hss : s * s = 1 := AlgEquiv.ext fun y => DFunLike.congr_fun hss0 y
  have hs1 : s ≠ 1 := by
    intro h1
    have h2 : s₀ = 1 := AlgEquiv.ext fun y => DFunLike.congr_fun h1 y
    rw [h2, galE_one hqd h] at hg
    exact absurd (congrArg (fun g : FrobeniusOrbits.GG e => g.1) hg) (show ¬ (1 : G0) = (-1, 1) by decide)
  apply (algebraMap (KinE ζ a b) (hostE ζ a b)).injective
  rw [Algebra.norm_eq_prod_automorphisms, map_one]
  refine Finset.prod_involution (fun σ _ => σ * s) (fun σ _ => ?_) (fun σ _ _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun σ _ => ?_)
  · rw [AlgEquiv.mul_apply, ← map_mul, hsx, map_one]
  · exact fun h1 => hs1 (mul_eq_left.mp h1)
  · rw [mul_assoc, hss, mul_one]
end Formalism.HC.D7
