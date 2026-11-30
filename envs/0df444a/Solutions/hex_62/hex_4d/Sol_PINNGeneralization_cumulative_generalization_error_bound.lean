-- Prove2me | solution 1 for PINNGeneralization.cumulative_generalization_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:09:12.055289+00:00
-- url     : https://prove2.me/submissions/351e5969-68b9-475b-a490-63bd8a4e9b0c

import Mathlib
import Definitions.hex_ea.hex_fb.Def_PINNGeneralization_Basic

open MeasureTheory

namespace PINNGeneralization

theorem _root_.solution {n m N : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (P : AbstractPDE n m X) (hP : P.Hyp) (hdom : P.dom = unitCube n) (hp : P.p = 1)
    (hN : 0 < N) (u : X) (hu : P.IsSolution u)
    (ustar : (Fin N → Pt n) → X) (hustar : ∀ S, ustar S ∈ P.Xs)
    (Cpde : ℝ) (hC : 0 < Cpde)
    (hstab : ∀ S, ‖u - ustar S‖ ≤ Cpde * lpNorm P.dom P.p (P.D u - P.D (ustar S)))
    (hmeas : AEStronglyMeasurable (fun S => ‖u - ustar S‖) (trainLaw n N))
    (hRint : Integrable (fun q : (Fin N → Pt n) × Pt n => ‖P.residual (ustar q.1) q.2‖)
      ((trainLaw n N).prod (volume.restrict (unitCube n))))
    (hRtr : ∀ j, Integrable (fun S => ‖P.residual (ustar S) (S j)‖) (trainLaw n N))
    (hRsq : MemLp (fun z => ∫ S, ‖P.residual (ustar S) z‖ ∂trainLaw n N) 2
      (volume.restrict (unitCube n)))
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (zval : Fin N → Ω → Pt n) (hzm : ∀ j, Measurable (zval j))
    (hind : ProbabilityTheory.iIndepFun zval Pr)
    (hlaw : ∀ j, Pr.map (zval j) = volume.restrict (unitCube n)) :
    cumGenError u ustar ≤
      Cpde * (cumTrainError (fun S => P.residual (ustar S)) +
        validationGap Pr (fun S => P.residual (ustar S)) zval +
        residualStd (fun S => P.residual (ustar S)) / Real.sqrt N) := by
  classical
  let μ : Measure (Pt n) := volume.restrict (unitCube n)
  let τ := trainLaw n N
  let R := fun S => P.residual (ustar S)
  let g := fun z => ∫ S, ‖R S z‖ ∂τ
  let V := fun ω => cumValError R (fun j => zval j ω)
  let A := cumTrainError R
  letI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (volume.restrict (unitCube n))
    rw [← hlaw ⟨0,hN⟩]
    exact Measure.isProbabilityMeasure_map (hzm _).aemeasurable
  letI : IsProbabilityMeasure τ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ)
    infer_instance
  have hg : Integrable g μ := hRint.integral_prod_right
  have hmp (j) : MeasurePreserving (zval j) Pr μ := ⟨hzm j, hlaw j⟩
  have hcomp (j) : Integrable (fun ω => g (zval j ω)) Pr :=
    (hmp j).integrable_comp_of_integrable hg
  have heq : V =ᵐ[Pr] fun ω => (1 / (N : ℝ)) * ∑ j, g (zval j ω) := by
    have hs (j) : ∀ᵐ ω ∂Pr, Integrable (fun S => ‖R S (zval j ω)‖) τ :=
      (hmp j).quasiMeasurePreserving.tendsto_ae hRint.prod_left_ae
    filter_upwards [ae_all_iff.mpr hs] with ω hω
    exact congrArg _ (integral_finsetSum Finset.univ (fun j _ => hω j))
  have hV : Integrable V Pr :=
    ((integrable_finsetSum Finset.univ (fun j _ => hcomp j)).const_mul _).congr heq.symm
  have hev : (∫ ω, V ω ∂Pr) = ∫ z, g z ∂μ := by
    rw [integral_congr_ae heq, integral_const_mul, integral_finsetSum _ (fun j _ => hcomp j)]
    have hi (j) : (∫ ω, g (zval j ω) ∂Pr) = ∫ z, g z ∂μ := by
      rw [← (hmp j).map_eq]
      exact (integral_map (hzm j).aemeasurable ((hmp j).map_eq.symm ▸ hg.aestronglyMeasurable)).symm
    simp_rw [hi]
    simp [nsmul_eq_mul, ne_of_gt hN]
  have hgap : (∫ z, g z ∂μ) ≤ A + validationGap Pr R zval := by
    have hi : Integrable (fun ω => V ω - A) Pr := hV.sub (integrable_const A)
    have h := integral_mono hi hi.abs (fun ω => le_abs_self _)
    rw [integral_sub hV (integrable_const A), integral_const, probReal_univ, one_smul, hev] at h
    simpa only [validationGap, abs_sub_comm (cumTrainError R), A, V] using (sub_le_iff_le_add'.mp h)
  have hs (S) : ‖u - ustar S‖ ≤ Cpde * ∫ z, ‖R S z‖ ∂μ := by
    have hm := hP.2.2.2.1 (R S) (P.Ys.sub_mem (hP.2.2.2.2.2.1 _ (hustar S)) hP.2.2.2.2.2.2.1)
    have he : P.D u - P.D (ustar S) =ᵐ[volume.restrict P.dom] -(R S) := by
      filter_upwards [hu.2] with z hz
      simp [R, AbstractPDE.residual, hz]
    have h := hstab S
    rw [lpNorm, hp, ENNReal.ofReal_one, eLpNorm_congr_ae he, eLpNorm_neg, eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm hm.1, hdom] at h
    exact h
  have hb : Integrable (fun S => Cpde * ∫ z, ‖R S z‖ ∂μ) τ := hRint.integral_prod_left.const_mul _
  have hi := integral_mono (hb.mono' hmeas (Filter.Eventually.of_forall (fun S => by simpa using hs S))) hb hs
  rw [integral_const_mul, integral_integral_swap (f := fun S z => ‖R S z‖) hRint] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (hgap.trans (le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) hC.le)

end PINNGeneralization
