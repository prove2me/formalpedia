-- Prove2me | solution 1 for Auto.inductPositiveTermsReductionNonWhitneySkip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:02:30.388432+00:00
-- url     : https://prove2.me/submissions/2b9067ac-e10f-4179-b20e-5a8d55e5e154

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_3a.hex_3d.Thm_Auto_inductPositiveTermsReductionNonWhitney
public import Theorems.hex_ae.hex_2f.Thm_Auto_aux_kernelSequenceSeminorm_odd_subsequence_le
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_99.hex_af.Thm_Auto_positiveTerms
public import Theorems.hex_20.hex_f8.Thm_Auto_sandwichKernel_memKernelSequence


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_nonWhitneySkipSequence phi0 phi1 a) ≤
        ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) := by
  classical
  let gamma : GeometricParameters n :=
    { k := 1
      one_le_k := by omega
      k_le_n := by omega
      orientation := fun _ => 0
      scales := fun _ _ => a
      scales_spaced := by
        intro i r
        exact ha
      finite_distance := by
        intro i
        have hself : SequenceDistance a a = 0 := by
          apply le_antisymm
          · exact aux_sequenceDistance_le_of_within (a := a) (b := a) (k := 0) (by
              intro j
              constructor <;> simp)
          · exact bot_le
        rw [hself]
        exact WithTop.coe_lt_top _ }
  let i : Fin gamma.k := ⟨0, by dsimp [gamma]; omega⟩
  let X : DoubleSequence gamma.k := fun _ j =>
    tensorSquare (fun x => aux_windowRescale phi0 (a (j - 1)) x -
      aux_windowRescale phi1 (a j) x)
  have hX : MemDoubleSequence gamma.k X := by
    intro q j
    dsimp [X]
    exact aux_memW0_tensorSquare _ (aux_memW0_sub
      (aux_windowRescale_memW0 phi0 (ha _).1)
      (aux_windowRescale_memW0 phi1 (ha _).1))
  have hfactor : ∀ q j, ∃ f : ℝ → ℝ, MemW0 f ∧
      ∀ u v, X q j (u, v) = f u * f v := by
    intro q j
    refine ⟨fun x => aux_windowRescale phi0 (a (j - 1)) x -
        aux_windowRescale phi1 (a j) x, ?_, ?_⟩
    · exact aux_memW0_sub
        (aux_windowRescale_memW0 phi0 (ha _).1)
        (aux_windowRescale_memW0 phi1 (ha _).1)
    · intro u v
      rfl
  have hsandwich (j : ℤ) :
      sandwichKernel gamma X i j = aux_nonWhitneySequence phi0 phi1 a j := by
    have hright : Finset.univ.filter (fun q : Fin gamma.k => i < q) = ∅ := by
      ext q
      simp [gamma, i]
    funext y
    unfold sandwichKernel
    rw [hright]
    simp [gamma, X, i, aux_nonWhitneySequence, aux_nonWhitneyKernel,
      aux_liftPlaneKernel]
  have hskip (j : ℤ) :
      aux_nonWhitneySkipSequence phi0 phi1 a j =
        sandwichKernel gamma X i (2 * j + 1) := by
    rw [hsandwich]
    funext y
    simp [aux_nonWhitneySkipSequence, aux_nonWhitneySequence,
      aux_nonWhitneyKernel, aux_liftPlaneKernel]
  have hmem (j : ℤ) : MemW0 (sandwichKernel gamma X i j) :=
    sandwichKernel_memKernelSequence gamma X hX i j
  have hpos (j : ℤ) (F : NormalizedFunctionTuple n) :
      0 ≤ prismForm n gamma.k gamma.one_le_k gamma.k_le_n
        (sandwichKernel gamma X i j) (fun q => F.1 q) :=
    positiveTerms gamma X hX hfactor i j F.1 F.2
  let M : KernelSequence 1 := fun j => sandwichKernel gamma X i j
  have hM : MemKernelSequence 1 M := by
    intro j
    dsimp [M]
    simpa [gamma] using hmem j
  have hposM (j : ℤ) (F : NormalizedFunctionTuple n) :
      0 ≤ prismForm n 1 (by omega) (by omega) (M j) (fun q => F.1 q) := by
    dsimp [M]
    simpa [gamma] using hpos j F
  have hM_eq : M = aux_nonWhitneySequence phi0 phi1 a := by
    funext j
    exact hsandwich j
  have hbound : kernelSequenceSeminorm n 1 (by omega) (by omega) M ≤
      ENNReal.ofReal C_inductPositiveTermsReductionNonWhitney := by
    rw [hM_eq]
    exact inductPositiveTermsReductionNonWhitney hn a ha phi0 phi1 hpair
  have hmain := aux_kernelSequenceSeminorm_odd_subsequence_le hn M hM hposM
    C_inductPositiveTermsReductionNonWhitney hbound
  have hskip_eq : aux_nonWhitneySkipSequence phi0 phi1 a =
      fun j => M (2 * j + 1) := by
    funext j
    dsimp [M]
    exact hskip j
  rw [hskip_eq]
  simpa [C_inductPositiveTermsReductionNonWhitneySkip] using hmain
end Auto
