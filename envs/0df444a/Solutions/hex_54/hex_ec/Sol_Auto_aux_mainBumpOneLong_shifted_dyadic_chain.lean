-- Prove2me | solution 1 for Auto.aux_mainBumpOneLong_shifted_dyadic_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:17.87513+00:00
-- url     : https://prove2.me/submissions/35b264f9-2f44-45ad-9dd1-a615f6f3895e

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
theorem _root_.solution {J : ℕ}
    (k : aux_dyadicChain J) :
    ∃ q : aux_dyadicChain J, ∀ j : Fin J, q.1 j.castSucc = k.1 j.succ := by
  let qfun : Fin (J + 1) → ℤ :=
    Fin.lastCases (k.1 (Fin.last J) + 1) (fun j : Fin J ↦ k.1 j.succ)
  have hqfun : StrictMono qfun := by
    intro i j hij
    by_cases hj : j = Fin.last J
    · subst j
      change i.1 < J at hij
      let i' : Fin J := ⟨i.1, by omega⟩
      have hi : i = i'.castSucc := by rfl
      rw [hi]
      simp only [qfun, Fin.lastCases_castSucc, Fin.lastCases_last]
      have hle : k.1 i'.succ ≤ k.1 (Fin.last J) :=
        k.2.monotone (Fin.le_last i'.succ)
      omega
    · have hjlt : j < Fin.last J := Fin.lt_last_iff_ne_last.mpr hj
      change i.1 < j.1 at hij
      change j.1 < J at hjlt
      let i' : Fin J := ⟨i.1, by omega⟩
      let j' : Fin J := ⟨j.1, by omega⟩
      have hi : i = i'.castSucc := by rfl
      have hj' : j = j'.castSucc := by rfl
      rw [hi, hj']
      simp only [qfun, Fin.lastCases_castSucc]
      apply k.2
      exact Fin.succ_lt_succ_iff.mpr (by simpa [i', j'] using hij)
  refine ⟨⟨qfun, hqfun⟩, ?_⟩
  intro j
  simp [qfun]
end Auto
