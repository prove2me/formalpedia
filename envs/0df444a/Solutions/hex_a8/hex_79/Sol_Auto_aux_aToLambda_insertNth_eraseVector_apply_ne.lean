-- Prove2me | solution 1 for Auto.aux_aToLambda.insertNth_eraseVector_apply_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:14:07.780905+00:00
-- url     : https://prove2.me/submissions/63082d33-71e0-4815-8c7a-6d067fdb441f

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (d : ℕ) (i q : Fin (d + 1))
    (r : ℝ) (x : RealVector (d + 1)) (hqi : q ≠ i) :
    (i.insertNth r (eraseVector i x) : RealVector (d + 1)) q = x q := by
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hqi
  subst q
  simp [eraseVector]
end Auto.aux_aToLambda
