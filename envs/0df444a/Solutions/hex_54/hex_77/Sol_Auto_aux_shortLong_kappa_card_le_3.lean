-- Prove2me | solution 3 for Auto.aux_shortLong_kappa_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:23:55.701765+00:00
-- url     : https://prove2.me/submissions/d371f9fd-a868-442a-8e77-f6752cdc2972

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_6a.hex_38.Thm_Auto_aux_shortLong_dyadic_index_unique

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {J : ℕ}
    (t : Fin (J + 1) → ℝ) (_htpos : ∀ j, 0 < t j)
    (kappa : Finset ℤ)
    (hkappa : ∀ k, k ∈ kappa ↔ ∃ j,
      (2 : ℝ) ^ k ≤ t j ∧ t j < (2 : ℝ) ^ (k + 1)) :
    kappa.card ≤ J + 1 := by
  classical
  choose q hq using fun k : kappa => (hkappa k).mp k.property
  have hqin : Function.Injective q := by
    intro k l hkl
    apply Subtype.ext
    apply aux_shortLong_dyadic_index_unique (x := t (q k)) (k := (k : ℤ)) (l := (l : ℤ))
    · exact hq k
    · simpa [hkl] using hq l
  simpa using Fintype.card_le_of_injective q hqin
end Auto
