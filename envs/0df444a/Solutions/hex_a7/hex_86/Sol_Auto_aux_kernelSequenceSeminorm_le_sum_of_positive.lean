-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_le_sum_of_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:34:24.922135+00:00
-- url     : https://prove2.me/submissions/5c2b99c5-3a88-434f-9a84-412ff742832d

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_4c.hex_09.Thm_Auto_aux_prismForm_finset_sum
public import Theorems.hex_99.hex_af.Thm_Auto_positiveTerms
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
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (X : DoubleSequence γ.k) (hX : MemDoubleSequence γ.k X)
    (hfactor : ∀ i j, ∃ f : ℝ → ℝ, MemW0 f ∧
      ∀ u v, X i j (u, v) = f u * f v) (i : Fin γ.k) :
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n (sandwichKernel γ X i) ≤
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (fun j y => ∑ q, sandwichKernel γ X q j y) := by
  classical
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  apply le_iSup_of_le J
  apply le_iSup_of_le F
  let w : ℝ := min 1
    (Real.rpow (J.1 : ℝ) (-1 + (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 1)))
  let p : Fin γ.k → ℤ → ℝ := fun q j =>
    prismForm n γ.k γ.one_le_k γ.k_le_n (sandwichKernel γ X q j) (fun a => F.1 a)
  have hmem (q : Fin γ.k) : MemKernelSequence γ.k (sandwichKernel γ X q) :=
    sandwichKernel_memKernelSequence γ X hX q
  have hlin_i :
      prismForm n γ.k γ.one_le_k γ.k_le_n
          (fun y => ∑ j ∈ Finset.range J.1, sandwichKernel γ X i (j : ℤ) y)
          (fun a => F.1 a) =
        ∑ j ∈ Finset.range J.1, p i (j : ℤ) := by
    simpa [p] using
      (aux_prismForm_finset_sum γ.one_le_k γ.k_le_n (Finset.range J.1)
        (fun j : ℕ => sandwichKernel γ X i (j : ℤ))
        (by
          intro j hj
          exact hmem i (j : ℤ)) F.1)
  have hmem_sum_j (j : ℕ) : MemW0 (fun y => ∑ q, sandwichKernel γ X q (j : ℤ) y) := by
    apply aux_memW0_finset_sum Finset.univ
    intro q hq
    exact hmem q (j : ℤ)
  have hlin_sum :
      prismForm n γ.k γ.one_le_k γ.k_le_n
          (fun y => ∑ j ∈ Finset.range J.1,
            (∑ q, sandwichKernel γ X q (j : ℤ) y))
          (fun a => F.1 a) =
        ∑ j ∈ Finset.range J.1, ∑ q, p q (j : ℤ) := by
    calc
      prismForm n γ.k γ.one_le_k γ.k_le_n
          (fun y => ∑ j ∈ Finset.range J.1,
            (∑ q, sandwichKernel γ X q (j : ℤ) y))
          (fun a => F.1 a) =
          ∑ j ∈ Finset.range J.1,
            prismForm n γ.k γ.one_le_k γ.k_le_n
              (fun y => ∑ q, sandwichKernel γ X q (j : ℤ) y)
              (fun a => F.1 a) := by
            simpa using
              (aux_prismForm_finset_sum γ.one_le_k γ.k_le_n (Finset.range J.1)
                (fun j : ℕ => fun y => ∑ q, sandwichKernel γ X q (j : ℤ) y)
                (by
                  intro j hj
                  exact hmem_sum_j j) F.1)
      _ = ∑ j ∈ Finset.range J.1, ∑ q,
          prismForm n γ.k γ.one_le_k γ.k_le_n
            (sandwichKernel γ X q (j : ℤ)) (fun a => F.1 a) := by
            apply Finset.sum_congr rfl
            intro j hj
            simpa using
              (aux_prismForm_finset_sum γ.one_le_k γ.k_le_n Finset.univ
                (fun q : Fin γ.k => sandwichKernel γ X q (j : ℤ))
                (by
                  intro q hq
                  exact hmem q (j : ℤ)) F.1)
      _ = ∑ j ∈ Finset.range J.1, ∑ q, p q (j : ℤ) := by
            rfl
  have hnonneg (q : Fin γ.k) (j : ℤ) : 0 ≤ p q j := by
    dsimp [p]
    exact positiveTerms γ X hX hfactor q j F.1 F.2
  have hpi_nonneg : 0 ≤ ∑ j ∈ Finset.range J.1, p i (j : ℤ) := by
    apply Finset.sum_nonneg
    intro j hj
    exact hnonneg i (j : ℤ)
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range J.1, ∑ q, p q (j : ℤ) := by
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro q hq
    exact hnonneg q (j : ℤ)
  have hpi_le_sum :
      (∑ j ∈ Finset.range J.1, p i (j : ℤ)) ≤
        ∑ j ∈ Finset.range J.1, ∑ q, p q (j : ℤ) := by
    apply Finset.sum_le_sum
    intro j hj
    exact Finset.single_le_sum (s := Finset.univ)
      (fun q _ => hnonneg q (j : ℤ)) (Finset.mem_univ i)
  change ENNReal.ofReal (w *
      |prismForm n γ.k γ.one_le_k γ.k_le_n
        (fun y => ∑ j ∈ Finset.range J.1, sandwichKernel γ X i (j : ℤ) y)
        (fun a => F.1 a)|) ≤
    ENNReal.ofReal (w *
      |prismForm n γ.k γ.one_le_k γ.k_le_n
        (fun y => ∑ j ∈ Finset.range J.1,
          (∑ q, sandwichKernel γ X q (j : ℤ) y))
        (fun a => F.1 a)|)
  rw [hlin_i, hlin_sum]
  have hw : 0 ≤ w := by
    dsimp [w]
    exact le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [abs_of_nonneg hpi_nonneg, abs_of_nonneg hsum_nonneg]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpi_le_sum hw)
end Auto
