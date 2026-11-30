-- Prove2me | solution 1 for Auto.aux_mainAuxTwo_chain_to_dyadicChain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:06:11.348911+00:00
-- url     : https://prove2.me/submissions/f714917e-c307-437b-a0eb-51f905ff937f

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (J : ℕ) (hJ : 0 < J)
    (ks : {u : Fin J → ℤ // StrictMono u}) :
    ∃ q : aux_dyadicChain J, ∀ j : Fin J, q.1 j.castSucc = ks.1 j := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  let qfun : Fin (K + 1 + 1) → ℤ :=
    Fin.lastCases (ks.1 (Fin.last K) + 1) ks.1
  have hqfun : StrictMono qfun := by
    intro i j hij
    by_cases hj : j = Fin.last (K + 1)
    · subst j
      have hilast : i < Fin.last (K + 1) := by simpa using hij
      let i' : Fin (K + 1) := ⟨i.1, by omega⟩
      have hi : i = i'.castSucc := by rfl
      rw [hi]
      simp only [qfun, Fin.lastCases_castSucc, Fin.lastCases_last]
      have hle : ks.1 i' ≤ ks.1 (Fin.last K) := ks.2.monotone (Fin.le_last i')
      omega
    · have hjlast : j < Fin.last (K + 1) := Fin.lt_last_iff_ne_last.mpr hj
      let i' : Fin (K + 1) := ⟨i.1, by omega⟩
      let j' : Fin (K + 1) := ⟨j.1, by omega⟩
      have hi : i = i'.castSucc := by rfl
      have hj' : j = j'.castSucc := by rfl
      rw [hi, hj']
      simp only [qfun, Fin.lastCases_castSucc]
      apply ks.2
      simpa [i', j'] using hij
  refine ⟨⟨qfun, hqfun⟩, ?_⟩
  intro j
  simp only [qfun, Fin.lastCases_castSucc]
end Auto
