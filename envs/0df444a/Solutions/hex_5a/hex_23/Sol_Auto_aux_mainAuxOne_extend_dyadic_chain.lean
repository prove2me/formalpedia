-- Prove2me | solution 1 for Auto.aux_mainAuxOne_extend_dyadic_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:27:12.673302+00:00
-- url     : https://prove2.me/submissions/02020ec0-480e-4c4c-94bb-f79457799c35

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_f7.hex_ce.Thm_Auto_extensionOfSequences


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (J : ℕ) (hJ : 0 < J)
    (k : aux_dyadicChain J) :
    ∃ a : ℤ → ℝ, SpacedSequence a ∧
      ∀ j : Fin J, a (j : ℤ) = (2 : ℝ) ^ (k.1 j.castSucc) := by
  let b : ℤ → ℝ := fun z => if hz : 0 ≤ z ∧ z < (J : ℤ) then
    (2 : ℝ) ^ (k.1 (⟨z.toNat, by omega⟩ : Fin J).castSucc) else 1
  obtain ⟨a, ha, hrestrict, hlarge, hsmall⟩ :=
    (extensionOfSequences J hJ b (by
      intro z hz0 hzJ
      rw [show b z = (2 : ℝ) ^
          (k.1 (⟨z.toNat, by omega⟩ : Fin J).castSucc) by
        simp [b, hz0, hzJ]]
      exact zpow_pos (by norm_num) _)
      (by
        intro z hz0 hznext
        have hzJ : z < (J : ℤ) := by omega
        have hznextJ : z + 1 < (J : ℤ) := hznext
        let j : Fin J := ⟨z.toNat, by omega⟩
        have hsucc :
            (⟨(z + 1).toNat, by omega⟩ : Fin J).castSucc = j.succ := by
          apply Fin.ext
          dsimp [j]
          omega
        have hfin : j.castSucc < j.succ := Fin.castSucc_lt_succ
        have hstrict : k.1 j.castSucc < k.1 j.succ := k.2 hfin
        have hexp : k.1 j.castSucc + 1 ≤ k.1 j.succ :=
          Int.add_one_le_iff.mpr hstrict
        have hbz : b z = (2 : ℝ) ^ (k.1 j.castSucc) := by
          dsimp [b]
          rw [dif_pos ⟨hz0, hzJ⟩]
          congr 3
        have hbnext : b (z + 1) = (2 : ℝ) ^ (k.1 j.succ) := by
          dsimp [b]
          rw [dif_pos ⟨by omega, hznextJ⟩]
          simpa using congrArg (fun q : Fin (J + 1) =>
            (2 : ℝ) ^ (k.1 q)) hsucc
        rw [hbz, hbnext]
        calc
          2 * (2 : ℝ) ^ (k.1 j.castSucc) =
              (2 : ℝ) ^ (k.1 j.castSucc + 1) := by
                rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                norm_num
                ring
          _ ≤ (2 : ℝ) ^ (k.1 j.succ) := by
                exact (zpow_le_zpow_iff_right₀ (by norm_num : 1 < (2 : ℝ))).mpr hexp)).exists
  refine ⟨a, ha, ?_⟩
  intro j
  rw [hrestrict (j : ℤ) (by omega) (by omega)]
  dsimp [b]
  rw [dif_pos ⟨by omega, by omega⟩]
  congr 3
end Auto
