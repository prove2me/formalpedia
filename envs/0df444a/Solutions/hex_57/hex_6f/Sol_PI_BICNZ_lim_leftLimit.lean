-- Prove2me | solution 1 for PI.BICNZ.lim_leftLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:50:48.981203+00:00
-- url     : https://prove2.me/submissions/1b63f071-af3c-4537-a140-47e5f27be282

import Definitions.hex_0a.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_MeasurableTripleProduct
import Definitions.hex_82.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_LimRightLimit
import Theorems.hex_5c.hex_c4.Thm_PI_BICNZ_lim_chi_zero
import Theorems.hex_ed.hex_ba.Thm_PI_BICNZ_lim_chi_hcs
import Theorems.hex_a6.hex_55.Thm_PI_BICNZ_lim_left_pt
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_9c.hex_50.Thm_Formalism_FourierDecayAlt_P_conjugation_invariance_every_setting
import Theorems.hex_ef.hex_fc.Thm_Formalism_FourierDecayAlt_P_dilation_jacobian_every_setting
import Theorems.hex_fe.hex_1a.Thm_Formalism_FourierDecayAlt_P_dilation_unipotent_measure
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_2b.hex_97.Thm_PI_BICNZ_lim_conj_transfer
import Theorems.hex_eb.hex_5a.Thm_PI_BICNZ_lim_dil_fubini
import Theorems.hex_e2.hex_12.Thm_PI_BICNZ_lim_sf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
variable {k r : ℕ}
namespace PI.BICNZ
theorem _root_.solution : LeftLimit := by
  intro k r Wp Wq _ _ _ _ _ _ D ε lm H _ _ _ σ hHC hDS v ξ hv hI
  haveI := lim_sf D.haarW
  haveI := lim_sf D.haarN
  set f : Mt k r × Mt k r → ℂ := fun p => star ⟪ξ, Formalism.FourierDecayAlt.ThreeDimData.beInt D.z cStd D.π σ v v p ξ⟫_ℂ with hf
  let L : (Wp →L[ℂ] Wp) →L[ℂ] ℂ := (innerSL ℂ ξ).comp (ContinuousLinearMap.apply ℂ Wp ξ)
  have hLi : Integrable (fun p => L (Formalism.FourierDecayAlt.ThreeDimData.beInt D.z cStd D.π σ v v p)) (D.μW.prod D.μN) :=
    L.integrable_comp hI
  have hfi : Integrable f (D.μW.prod D.μN) :=
    (Complex.conjCLE.toContinuousLinearMap).integrable_comp hLi
  have hfint : ∫ p, f p ∂(D.μW.prod D.μN) =
      star ⟪ξ, Formalism.FourierDecayAlt.ThreeDimData.be D.z cStd D.π σ D.μW D.μN v v ξ⟫_ℂ := by
    have h1 : ∫ p, f p ∂(D.μW.prod D.μN) =
        (starRingEnd ℂ) (∫ p, L (Formalism.FourierDecayAlt.ThreeDimData.beInt D.z cStd D.π σ v v p) ∂(D.μW.prod D.μN)) :=
      integral_conj
    rw [h1, L.integral_comp_comm hI]
    rfl
  have hCI := Formalism.FourierDecayAlt.P.conjugation_invariance_every_setting k r Wp Wq D
  have hC : ∀ h : Mt k r, Matrix.of h ∈ UWset k r D.z → D.μN.map (conjM (Matrix.of h)⁻¹) = D.μN :=
    fun h hh => hCI _ (Or.inl (Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hh))
  have q1 : ∀ᵐ x ∂(D.μW.prod D.μN), Matrix.of x.1 ∈ UWset k r D.z :=
    Measure.quasiMeasurePreserving_fst.ae (ae_iff.2 D.haarW.conc)
  have q2 : ∀ᵐ x ∂(D.μW.prod D.μN), Matrix.of x.2 ∈ Nset k r :=
    Measure.quasiMeasurePreserving_snd.ae (ae_iff.2 D.haarN.conc)
  have hfg : ∀ᵐ x ∂(D.μW.prod D.μN), f (x.1, conjM (Matrix.of x.1)⁻¹ x.2) =
      Lf D σ v ξ x * Complex.exp (Complex.I * ((lam k r D.z (Matrix.of x.2) : ℝ) : ℂ)) := by
    filter_upwards [q1, q2] with x hh hm
    exact lim_left_pt D σ v ξ x hh hm
  obtain ⟨hLi2, hLint⟩ := lim_conj_transfer D.μW D.μN (UWset k r D.z) (ae_iff.2 D.haarW.conc) hC f _ hfi hfg
  have hJ := Formalism.FourierDecayAlt.P.dilation_jacobian_every_setting k r Wp Wq D
  have hΛ : ∀ t : ℝ, 0 < t → ∀ n ∈ {n : Mt k r | Matrix.of n ∈ Nset k r},
      (fun n : Mt k r => lam k r D.z (Matrix.of n)) (conjM (aDil k r t) n) =
        t * (fun n : Mt k r => lam k r D.z (Matrix.of n)) n :=
    fun t ht n hn => (Formalism.FourierDecayAlt.P.dilation_unipotent_measure k r D.z t ht.ne' D.z_mem (Matrix.of n) hn).2.2
  have key := lim_dil_fubini D.μW D.μN hJ D.χ D.χ_smooth.continuous (lim_chi_hcs D) (fun t ht => lim_chi_zero D ht)
    D.χ_int {n : Mt k r | Matrix.of n ∈ Nset k r} (ae_iff.2 D.haarN.conc)
    (fun n : Mt k r => lam k r D.z (Matrix.of n)) hΛ (Lf D σ v ξ) hLi2
  rw [← hfint, ← hLint]
  exact key
end PI.BICNZ
