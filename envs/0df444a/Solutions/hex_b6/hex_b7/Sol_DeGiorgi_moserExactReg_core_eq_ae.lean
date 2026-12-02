-- Prove2me | solution 1 for DeGiorgi.moserExactReg_core_eq_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:48:22.205155+00:00
-- url     : https://prove2.me/submissions/b883c947-b847-4d87-9827-c1321691abcc

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_d9.hex_f9.Thm_DeGiorgi_moserExactRegTestCutoffWitness_grad
import Theorems.hex_1e.hex_a5.Thm_DeGiorgi_moserExactRegTestPow_zero
import Theorems.hex_25.hex_c3.Thm_DeGiorgi_moserFderivVec_apply
import Theorems.hex_38.hex_1b.Thm_DeGiorgi_moserPosPartWitness_restrict_grad_eq_on_pos
import Theorems.hex_60.hex_07.Thm_DeGiorgi_moserPosPartWitness_restrict_grad_zero_on_nonpos
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E}
    (Aρ : NormalizedEllipticCoeff d Ω)
    {u η : E → ℝ} {p Cη ε N : ℝ}
    [DecidablePred fun x => x ∈ tsupport η]
    (hΩ : IsOpen Ω)
    (hsub : Ω ⊆ Metric.ball (0 : E) 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη) :
    let huρ : MemW1pWitness 2 u Ω := hu1.restrict hΩ hsub
    let hwPosBig : MemW1pWitness 2 (fun x => max (u x) 0) (Metric.ball (0 : E) 1) :=
      moserPosPartWitnessUnitBall (d := d) (u := u) hu1
    let hwPos : MemW1pWitness 2 (fun x => max (u x) 0) Ω :=
      hwPosBig.restrict hΩ hsub
    let hwφBig : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) (Metric.ball (0 : E) 1) :=
      moserExactRegTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
        (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound
    let hwφ : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) Ω :=
      hwφBig.restrict hΩ hsub
    let ψ : E → ℝ := fun x => moserExactRegTestPow ε N p (max (u x) 0)
    let ψd : E → ℝ := fun x =>
      if x ∈ tsupport η then
        deriv (moserExactRegTestPow ε N p) (max (u x) 0)
      else 1
    let Equad : E → ℝ := bilinFormIntegrandOfCoeff Aρ.1 hwPos hwPos
    let leftTerm : E → ℝ := fun x => η x ^ 2 * ψd x * Equad x
    let crossInner : E → ℝ := fun x =>
      (2 * η x * ψ x) *
        inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x)) (moserFderivVec η x)
    let coreIntegrand : E → ℝ := fun x => leftTerm x + crossInner x
    coreIntegrand =ᵐ[volume.restrict Ω] bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ := by
  classical
  let huρ : MemW1pWitness 2 u Ω := hu1.restrict hΩ hsub
  let hwPosBig : MemW1pWitness 2 (fun x => max (u x) 0) (Metric.ball (0 : E) 1) :=
    moserPosPartWitnessUnitBall (d := d) (u := u) hu1
  let hwPos : MemW1pWitness 2 (fun x => max (u x) 0) Ω :=
    hwPosBig.restrict hΩ hsub
  let hwφBig : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) (Metric.ball (0 : E) 1) :=
    moserExactRegTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
      (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound
  let hwφ : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) Ω :=
    hwφBig.restrict hΩ hsub
  let ψ : E → ℝ := fun x => moserExactRegTestPow ε N p (max (u x) 0)
  let ψd : E → ℝ := fun x =>
    if x ∈ tsupport η then
      deriv (moserExactRegTestPow ε N p) (max (u x) 0)
    else 1
  let Equad : E → ℝ := bilinFormIntegrandOfCoeff Aρ.1 hwPos hwPos
  let leftTerm : E → ℝ := fun x => η x ^ 2 * ψd x * Equad x
  let crossInner : E → ℝ := fun x =>
    (2 * η x * ψ x) *
      inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x)) (moserFderivVec η x)
  let coreIntegrand : E → ℝ := fun x => leftTerm x + crossInner x
  change coreIntegrand =ᵐ[volume.restrict Ω] bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ
  have hsuper_ρ_raw :=
    moserPosPartWitness_restrict_grad_eq_on_pos
      (d := d) (Ω := Ω) (u := u) hΩ hsub hu1
  have hsublevel_ρ_raw :=
    moserPosPartWitness_restrict_grad_zero_on_nonpos
      (d := d) (Ω := Ω) (u := u) hΩ hsub hu1
  have hpos_cases_ρ := hsuper_ρ_raw.and hsublevel_ρ_raw
  refine hpos_cases_ρ.mono ?_
  intro x hx
  rcases hx with ⟨hsuperx, hsublevelx⟩
  by_cases hx : x ∈ tsupport η
  · by_cases hux : 0 < u x
    · have hgrad_eq : huρ.weakGrad x = hwPos.weakGrad x := by
        change
          (hu1.restrict hΩ hsub).weakGrad x =
            ((moserPosPartWitnessUnitBall (d := d) (u := u) hu1).restrict hΩ hsub).weakGrad x
        exact (hsuperx hux).symm
      have hψd_eq : ψd x = deriv (moserExactRegTestPow ε N p) (max (u x) 0) := by
        simp [ψd, hx]
      have hφformula :
          hwφ.weakGrad x =
            (2 * η x * ψ x) • moserFderivVec η x +
              (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) • hwPos.weakGrad x := by
        apply PiLp.ext
        intro i
        change hwφBig.weakGrad x i =
          (2 * η x * ψ x) * moserFderivVec η x i +
            (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) *
              hwPosBig.weakGrad x i
        simpa [ψ, moserFderivVec_apply, hwφBig, hwPosBig, mul_assoc, mul_left_comm, mul_comm] using
          (moserExactRegTestCutoffWitness_grad (d := d) (u := u) (η := η) (ε := ε) (N := N)
            (p := p) (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound x i)
      symm
      calc
        bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ x
            = inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x))
                ((2 * η x * ψ x) • moserFderivVec η x +
                  (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) •
                    hwPos.weakGrad x) := by
                rw [bilinFormIntegrandOfCoeff, hgrad_eq, hφformula]
        _ = (2 * η x * ψ x) *
              inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x)) (moserFderivVec η x) +
            (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) *
              inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x)) (hwPos.weakGrad x) := by
                rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = crossInner x + leftTerm x := by
              dsimp [crossInner, leftTerm, Equad, bilinFormIntegrandOfCoeff]
              rw [hψd_eq]
        _ = coreIntegrand x := by
              dsimp [coreIntegrand]
              ring
    · have hunonpos : u x ≤ 0 := not_lt.mp hux
      have hgrad_zero : hwPos.weakGrad x = 0 := by
        change
          ((moserPosPartWitnessUnitBall (d := d) (u := u) hu1).restrict hΩ hsub).weakGrad x = 0
        exact hsublevelx hunonpos
      have hψ_zero : ψ x = 0 := by
        simp [ψ, max_eq_right hunonpos, moserExactRegTestPow_zero (ε := ε) (N := N) (p := p) hε hN]
      have hEquad_zero : Equad x = 0 := by
        simp [Equad, bilinFormIntegrandOfCoeff, hgrad_zero]
      have hφgrad_zero : hwφ.weakGrad x = 0 := by
        have hφformula :
            hwφ.weakGrad x =
              (2 * η x * ψ x) • moserFderivVec η x +
                (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) • hwPos.weakGrad x := by
          apply PiLp.ext
          intro i
          change hwφBig.weakGrad x i =
            (2 * η x * ψ x) * moserFderivVec η x i +
              (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) *
                hwPosBig.weakGrad x i
          simpa [ψ, moserFderivVec_apply, hwφBig, hwPosBig, mul_assoc, mul_left_comm, mul_comm] using
            (moserExactRegTestCutoffWitness_grad (d := d) (u := u) (η := η) (ε := ε) (N := N)
              (p := p) (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound x i)
        rw [hφformula, hgrad_zero, hψ_zero]
        simp
      symm
      calc
        bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ x = 0 := by
          rw [bilinFormIntegrandOfCoeff, hφgrad_zero]
          simp
        _ = coreIntegrand x := by
          dsimp [coreIntegrand, leftTerm, crossInner]
          rw [hEquad_zero, hψ_zero]
          simp
  · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hφgrad_zero : hwφ.weakGrad x = 0 := by
      apply PiLp.ext
      intro i
      have hformula :
          hwφ.weakGrad x i =
            2 * η x * (fderiv ℝ η x) (EuclideanSpace.single i 1) *
              moserExactRegTestPow ε N p (max (u x) 0) +
            η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0) *
              hwPosBig.weakGrad x i := by
        exact moserExactRegTestCutoffWitness_grad (d := d) (u := u) (η := η) (ε := ε) (N := N)
          (p := p) (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound x i
      rw [hformula]
      have hfdi_zero :
          (fderiv ℝ η x) (EuclideanSpace.single i 1) = 0 := by
        exact fderiv_apply_zero_outside_of_tsupport_subset
          (Ω := tsupport η) (hf := hη) (hsub := subset_rfl) hx i
      simp [hηx, hfdi_zero]
    symm
    calc
      bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ x = 0 := by
        rw [bilinFormIntegrandOfCoeff, hφgrad_zero]
        simp
      _ = coreIntegrand x := by
        dsimp [coreIntegrand, leftTerm, crossInner]
        rw [hηx]
        ring
end DeGiorgi
