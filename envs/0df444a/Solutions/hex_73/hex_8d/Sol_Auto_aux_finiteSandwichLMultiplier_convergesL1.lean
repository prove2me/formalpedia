-- Prove2me | solution 1 for Auto.aux_finiteSandwichLMultiplier_convergesL1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:37:03.857486+00:00
-- url     : https://prove2.me/submissions/d5d67780-35ac-48f4-9a49-74bab75f87e9

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_17.hex_24.Thm_Auto_aux_sandwichLMultiplierPartial_tendsto
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous
public import Theorems.hex_64.hex_2e.Thm_Auto_aux_mKernelMultiplierIndexPartialSum_memW0
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_53.hex_3e.Thm_Auto_lMultiplier_memDoubleSequence
public import Theorems.hex_20.hex_f8.Thm_Auto_sandwichKernel_memKernelSequence


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (J : ℕ) :
    Tendsto (fun N : ℕ => eLpNorm
      (mKernelMultiplierIndexPartialSum γ
        (fun ι y => ∑ j ∈ Finset.range J,
          sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y) N -
        (fun y => ∑ j ∈ Finset.range J,
          sandwichKernel γ (hMultiplier γ) i (j : ℤ) y)) 1 volume)
      atTop (nhds 0) := by
  classical
  have hsum : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range J,
      eLpNorm (sandwichMultiplierIndexPartialSum γ (lMultiplier γ) i (j : ℤ) N -
        sandwichKernel γ (hMultiplier γ) i (j : ℤ)) 1 volume) atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.range J)
      (fun j _ => aux_sandwichLMultiplierPartial_tendsto γ i (j : ℤ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0)) hsum
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [] with N
    have hdiff :
        mKernelMultiplierIndexPartialSum γ
          (fun ι y => ∑ j ∈ Finset.range J,
            sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y) N -
          (fun y => ∑ j ∈ Finset.range J,
            sandwichKernel γ (hMultiplier γ) i (j : ℤ) y) =
          (fun y => ∑ j ∈ Finset.range J,
            (sandwichMultiplierIndexPartialSum γ (lMultiplier γ) i (j : ℤ) N y -
              sandwichKernel γ (hMultiplier γ) i (j : ℤ) y)) := by
      funext y
      simp only [mKernelMultiplierIndexPartialSum, sandwichMultiplierIndexPartialSum,
        Finset.sum_apply, Pi.sub_apply]
      have hterm (c : ℤ × ℤ) :
          (if h : c ∈ multiplierIndexSet γ then fun y =>
              ∑ j ∈ Finset.range J,
                sandwichKernel γ (lMultiplier γ ⟨c, h⟩) i (j : ℤ) y
            else 0) y =
            ∑ j ∈ Finset.range J,
              (if h : c ∈ multiplierIndexSet γ then
                sandwichKernel γ (lMultiplier γ ⟨c, h⟩) i (j : ℤ) else 0) y := by
          split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.sum_sub_distrib]
    let E : ℕ → MKernel γ.k := fun j =>
      sandwichMultiplierIndexPartialSum γ (lMultiplier γ) i (j : ℤ) N -
        sandwichKernel γ (hMultiplier γ) i (j : ℤ)
    have hEfun :
        (fun y => ∑ j ∈ Finset.range J,
          (sandwichMultiplierIndexPartialSum γ (lMultiplier γ) i (j : ℤ) N y -
            sandwichKernel γ (hMultiplier γ) i (j : ℤ) y)) =
          ∑ j ∈ Finset.range J, E j := by
      funext y
      simp [E]
    rw [hdiff, hEfun]
    change eLpNorm (∑ j ∈ Finset.range J, E j) 1 volume ≤
      ∑ j ∈ Finset.range J, eLpNorm (E j) 1 volume
    refine eLpNorm_sum_le (f := E) ?_ (by norm_num)
    intro j hj
    have hpartial : MemW0
        (sandwichMultiplierIndexPartialSum γ (lMultiplier γ) i (j : ℤ) N) := by
      change MemW0 (mKernelMultiplierIndexPartialSum γ
        (fun ι => sandwichKernel γ (lMultiplier γ ι) i (j : ℤ)) N)
      exact aux_mKernelMultiplierIndexPartialSum_memW0 γ
        (fun ι => sandwichKernel γ (lMultiplier γ ι) i (j : ℤ))
        (fun ι => sandwichKernel_memKernelSequence γ (lMultiplier γ ι)
          (lMultiplier_memDoubleSequence γ ι) i (j : ℤ)) N
    exact (aux_memW0_sub hpartial
      (sandwichKernel_memKernelSequence γ (hMultiplier γ)
        (hMultiplier_memDoubleSequence γ) i (j : ℤ))).aux_continuous.aestronglyMeasurable
end Auto
