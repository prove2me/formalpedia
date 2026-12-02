-- Prove2me | solution 1 for DeGiorgi.isWeakSolution_subDatum_of_dirichletProblem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:03:53.400493+00:00
-- url     : https://prove2.me/submissions/cb7131b6-b3b4-4fa5-bb66-5f773d734749

import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_0c.hex_f4.Thm_DeGiorgi_bilinFormOfCoeff_add_left
import Theorems.hex_40.hex_79.Thm_DeGiorgi_bilinFormOfCoeff_eq_left
import Theorems.hex_c8.hex_bd.Thm_DeGiorgi_bilinFormOfCoeff_smul_left
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_3d.hex_3d.Thm_DeGiorgi_weakProblemRHSOfFieldAndDatum_eq_of_memH01
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω)
    {u₀ : E → ℝ} (hu₀ : MemW1p 2 u₀ Ω)
    {F : E → E} {u : E → ℝ}
    (hu : IsDirichletWeakSolutionOfDivergenceData A u₀ F u) :
    IsWeakSolution (d := d)
      ⟨Ω, hΩ, hΩ_bdd, A,
        weakProblemRHSOfFieldAndDatum (A := A) (Ω := Ω) F
          (DeGiorgi.MemW1p.someWitness hu₀)⟩
      (fun x => u x - u₀ x) := by
  let hu₀w : MemW1pWitness 2 u₀ Ω := DeGiorgi.MemW1p.someWitness hu₀
  let huu : MemW1pWitness 2 u Ω := DeGiorgi.MemW1p.someWitness hu.left
  let hsub_add : MemW1pWitness 2 (fun x => u x + (-1) * u₀ x) Ω :=
    huu.add (hu₀w.smul (-1))
  let hsub : MemW1pWitness 2 (fun x => u x - u₀ x) Ω := {
    memLp := by
      simpa [sub_eq_add_neg, Pi.smul_apply] using hsub_add.memLp
    weakGrad := hsub_add.weakGrad
    weakGrad_component_memLp := by
      intro i
      simpa [sub_eq_add_neg, Pi.smul_apply] using hsub_add.weakGrad_component_memLp i
    isWeakGrad := by
      intro i
      simpa [sub_eq_add_neg, Pi.smul_apply] using hsub_add.isWeakGrad i }
  refine ⟨hu.2.1, ?_⟩
  intro hw' v hv0 hv
  calc
    bilinFormOfCoeff A hw' hv = bilinFormOfCoeff A hsub hv := by
      exact bilinFormOfCoeff_eq_left hΩ A hw' hsub hv
    _ = bilinFormOfCoeff A hsub_add hv := by
          rfl
    _ = bilinFormOfCoeff A huu hv + bilinFormOfCoeff A (hu₀w.smul (-1)) hv := by
          simpa [hsub_add] using bilinFormOfCoeff_add_left A huu (hu₀w.smul (-1)) hv
    _ = bilinFormOfCoeff A huu hv + (-1) * bilinFormOfCoeff A hu₀w hv := by
          rw [bilinFormOfCoeff_smul_left (-1) A hu₀w hv]
    _ = divergenceRHSOfField F hv + (-1) * bilinFormOfCoeff A hu₀w hv := by
          rw [hu.2.2 huu v hv0 hv]
    _ = divergenceRHSOfField F hv - bilinFormOfCoeff A hu₀w hv := by
          ring
    _ = weakProblemRHSOfFieldAndDatum (A := A) (Ω := Ω) F hu₀w v := by
          symm
          exact weakProblemRHSOfFieldAndDatum_eq_of_memH01 hΩ A hu₀w hv0 hv
end DeGiorgi
