-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_le_of_tendsto_eLpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:21.577144+00:00
-- url     : https://prove2.me/submissions/9de704e2-4f3c-42d1-9010-21820121ba68

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_9c.hex_d0.Thm_Auto_aux_le_iSup_of_tendsto_error
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_51.hex_2e.Thm_Auto_aux_prismForm_sub
public import Theorems.hex_28.hex_18.Thm_Auto_mToK_eLpNorm_one_le
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0
public import Theorems.hex_bb.hex_fa.Thm_Auto_prismBLInequality


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (M : KernelSequence k) (P : ℕ → KernelSequence k) (A : ℝ≥0∞)
    (hM : MemKernelSequence k M) (hP : ∀ N, MemKernelSequence k (P N))
    (hbound : ∀ N, kernelSequenceSeminorm n k hk hkn (P N) ≤ A)
    (hconv : ∀ J : {J : ℕ // 0 < J}, Tendsto (fun N => eLpNorm
      (fun y => (∑ j ∈ Finset.range J.1, P N (j : ℤ) y) -
        ∑ j ∈ Finset.range J.1, M (j : ℤ) y) 1 volume) atTop (nhds 0)) :
    kernelSequenceSeminorm n k hk hkn M ≤ A := by
  classical
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  let c : ℝ := min 1
    (Real.rpow (J.1 : ℝ) (-1 + 2 ^ ((k : ℤ) - (n : ℤ) + 1)))
  have hc : 0 ≤ c := by
    dsimp [c]
    exact le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hc_one : c ≤ 1 := by
    dsimp [c]
    exact min_le_left _ _
  apply aux_le_iSup_of_tendsto_error (hconv J)
  intro N
  let MP : MKernel k := fun y => ∑ j ∈ Finset.range J.1, P N (j : ℤ) y
  let MM : MKernel k := fun y => ∑ j ∈ Finset.range J.1, M (j : ℤ) y
  have hMP : MemW0 MP := by
    dsimp [MP]
    apply aux_memW0_finset_sum
    intro j hj
    exact hP N (j : ℤ)
  have hMM : MemW0 MM := by
    dsimp [MM]
    apply aux_memW0_finset_sum
    intro j hj
    exact hM (j : ℤ)
  have hsub : prismForm n k hk hkn MP (fun a => F.1 a) -
      prismForm n k hk hkn MM (fun a => F.1 a) =
      prismForm n k hk hkn (fun y => MP y - MM y) (fun a => F.1 a) := by
    exact aux_prismForm_sub hk hkn MP MM hMP hMM F.1
  have herror : ‖prismForm n k hk hkn (fun y => MP y - MM y)
      (fun a => F.1 a)‖ₑ ≤ eLpNorm (fun y => MP y - MM y) 1 volume := by
    change ‖prismBrascampLiebForm n k hk hkn
        (mToK k hk (fun y => MP y - MM y)) (fun a x => F.1 a x)‖ₑ ≤ _
    exact (prismBLInequality n k hk hkn
      (mToK k hk (fun y => MP y - MM y))
      (mToK_memW0 n k hk hkn (fun y => MP y - MM y) (aux_memW0_sub hMP hMM))
      F.1 F.2).trans
      (mToK_eLpNorm_one_le n k hk hkn (fun y => MP y - MM y)
        (aux_memW0_sub hMP hMM))
  have hmain : ENNReal.ofReal (c * |prismForm n k hk hkn MP
      (fun a => F.1 a)|) ≤ A := by
    change ENNReal.ofReal (min 1
      (Real.rpow (J.1 : ℝ) (-1 + 2 ^ ((k : ℤ) - (n : ℤ) + 1))) *
      |prismForm n k hk hkn
        (fun y => ∑ j ∈ Finset.range J.1, P N (j : ℤ) y)
        (fun a => F.1 a)|) ≤ A
    let Q : {J : ℕ // 0 < J} → ℝ≥0∞ := fun J =>
      ⨆ F : NormalizedFunctionTuple n,
        ENNReal.ofReal (min 1
          (Real.rpow (J.1 : ℝ) (-1 + 2 ^ ((k : ℤ) - (n : ℤ) + 1))) *
          |prismForm n k hk hkn
            (fun y => ∑ j ∈ Finset.range J.1, P N (j : ℤ) y)
            (fun a => F.1 a)|)
    calc
      _ ≤ Q J := by
        dsimp [Q]
        exact le_iSup (fun F : NormalizedFunctionTuple n =>
          ENNReal.ofReal (min 1
            (Real.rpow (J.1 : ℝ) (-1 + 2 ^ ((k : ℤ) - (n : ℤ) + 1))) *
            |prismForm n k hk hkn
              (fun y => ∑ j ∈ Finset.range J.1, P N (j : ℤ) y)
              (fun a => F.1 a)|)) F
      _ ≤ ⨆ J, Q J := le_iSup Q J
      _ = kernelSequenceSeminorm n k hk hkn (P N) := by rfl
      _ ≤ A := hbound N
  have herror' : ENNReal.ofReal (c * |prismForm n k hk hkn
      (fun y => MP y - MM y) (fun a => F.1 a)|) ≤
      eLpNorm (fun y => MP y - MM y) 1 volume := by
    calc
      ENNReal.ofReal (c * |prismForm n k hk hkn
          (fun y => MP y - MM y) (fun a => F.1 a)|) ≤
          ENNReal.ofReal |prismForm n k hk hkn
            (fun y => MP y - MM y) (fun a => F.1 a)| := by
              apply ENNReal.ofReal_le_ofReal
              have hmul : |prismForm n k hk hkn
                  (fun y => MP y - MM y) (fun a => F.1 a)| * c ≤
                  |prismForm n k hk hkn
                    (fun y => MP y - MM y) (fun a => F.1 a)| :=
                mul_le_of_le_one_right (abs_nonneg _) hc_one
              simpa [mul_comm] using hmul
      _ = ‖prismForm n k hk hkn (fun y => MP y - MM y)
          (fun a => F.1 a)‖ₑ := by rw [Real.enorm_eq_ofReal_abs]
      _ ≤ _ := herror
  change ENNReal.ofReal (c * |prismForm n k hk hkn MM (fun a => F.1 a)|) ≤ _
  calc
    ENNReal.ofReal (c * |prismForm n k hk hkn MM (fun a => F.1 a)|) =
        ENNReal.ofReal (c * |prismForm n k hk hkn MP (fun a => F.1 a) -
          prismForm n k hk hkn (fun y => MP y - MM y) (fun a => F.1 a)|) := by
          congr 3
          linarith [hsub]
    _ ≤ ENNReal.ofReal (c *
        (|prismForm n k hk hkn MP (fun a => F.1 a)| +
          |prismForm n k hk hkn (fun y => MP y - MM y) (fun a => F.1 a)|)) := by
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_left _ hc
          simpa using (abs_sub_le
            (prismForm n k hk hkn MP (fun a => F.1 a)) 0
            (prismForm n k hk hkn (fun y => MP y - MM y) (fun a => F.1 a)))
    _ = ENNReal.ofReal (c * |prismForm n k hk hkn MP (fun a => F.1 a)|) +
        ENNReal.ofReal (c * |prismForm n k hk hkn
          (fun y => MP y - MM y) (fun a => F.1 a)|) := by
          rw [mul_add]
          exact ENNReal.ofReal_add (mul_nonneg hc (abs_nonneg _))
            (mul_nonneg hc (abs_nonneg _))
    _ ≤ A + eLpNorm (fun y => MP y - MM y) 1 volume := add_le_add hmain herror'
end Auto
