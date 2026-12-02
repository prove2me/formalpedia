-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.Y.smooth_leviNonneg_frameWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:36:37.799047+00:00
-- url     : https://prove2.me/submissions/7a4ff6d5-55fe-46dd-b410-aea632d0b28c

import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_BStepA
import Definitions.hex_d2.hex_fd.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_TsupportDbSubset
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_67.hex_00.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_BStepB
import Theorems.hex_d2.hex_60.Thm_ReciprocityTheory_L2DbarEstimates_Y_bsB_lambda
import Theorems.hex_42.hex_17.Thm_ReciprocityTheory_L2DbarEstimates_Y_bsB_psi_smoothAt
import Theorems.hex_63.hex_be.Thm_ReciprocityTheory_L2DbarEstimates_Y_bsB_psi_levi
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_60.hex_f8.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_ckR
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_ea.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Y_leviNonneg_flat
import Theorems.hex_0f.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_Y_smoothR_flat
import Theorems.hex_24.hex_65.Thm_ReciprocityTheory_L2DbarEstimates_levi_add
import Theorems.hex_73.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_levi_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal
noncomputable section
universe u
variable {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]
  (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ}
  {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ}
variable {mu0 : La} {σ : ι → Y → ℂ}
namespace ReciprocityTheory.L2DbarEstimates.Y
theorem _root_.solution (hD : A.D0 L w w0 s) (hF : A.Flat w0 s De) (hLSE : LSEAll.{u} n)
    (hσ : A.IsFrameOn mu0 (A.Mset w0 s De) σ) (hpos : A.Pos (mu0 - A.kap) (fun _ => 0)) :
    SmoothR n (flatStein A hD hF).z (fun x : A.Mset w0 s De => bsPh0 A w w0 s mu0 σ x) ∧
    LeviNonneg n (flatStein A hD hF).z (fun x : A.Mset w0 s De => bsPh0 A w w0 s mu0 σ x) := by
  obtain ⟨hΛs, hΛl⟩ := bsB_lambda A hD hF hLSE
  have hΨs : SmoothR n (flatStein A hD hF).z (fun x : A.Mset w0 s De => bsPsi A w0 s mu0 σ x) :=
    smoothR_flat A hD hF _ fun x hx =>
      ⟨A.pick x, A.mem_pick x, bsB_psi_smoothAt A hD hF hσ hx (A.mem_pick x)⟩
  have hΨl : LeviNonneg n (flatStein A hD hF).z
      (fun x : A.Mset w0 s De => bsPsi A w0 s mu0 σ x) :=
    leviNonneg_flat A hD hF _ fun x hx =>
      ⟨A.pick x, A.mem_pick x, bsB_psi_smoothAt A hD hF hσ hx (A.mem_pick x),
        bsB_psi_levi A hD hF hσ hpos hx (A.mem_pick x)⟩
  have hcs : SmoothR n (flatStein A hD hF).z (fun _ : A.Mset w0 s De => (1 / 2 : ℝ)) :=
    ReciprocityTheory.L2DbarEstimates.Smooth.const n _ ((1 / 2 : ℝ) : ℂ)
  have hHs := SmoothR.mul n _ _ _ hcs hΛs
  refine ⟨SmoothR.add n _ _ _ hΨs hHs, fun x ξ => ?_⟩
  have e := levi_add n (flatStein A hD hF).z _ _ (SmoothR.ckR n _ 2 _ hΨs)
    (SmoothR.ckR n _ 2 _ hHs) x ξ
  have e2 := levi_const_mul n (flatStein A hD hF).z (1 / 2) _ (SmoothR.ckR n _ 2 _ hΛs) x ξ
  unfold bsPh0
  rw [e, Complex.add_re, e2, Complex.re_ofReal_mul]
  have h1 := hΨl x ξ
  have h2 := hΛl x ξ
  positivity
end ReciprocityTheory.L2DbarEstimates.Y
