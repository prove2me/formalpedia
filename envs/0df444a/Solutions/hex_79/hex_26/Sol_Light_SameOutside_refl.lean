-- Prove2me | solution 1 for Light.SameOutside.refl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:33:58.025206+00:00
-- url     : https://prove2.me/submissions/32e84956-813b-43e2-b749-2f7a8f6017a6

module
public import Definitions.hex_d2.hex_9b.Def_Submission_ThreeSumApsp_Lang_Logic
public import Definitions.hex_62.hex_2a.Def_Submission_ThreeSumApsp_Lang_Regions
public import Definitions.hex_e0.hex_26.Def_Submission_ThreeSumApsp_Util_Index
public import Definitions.hex_a0.hex_04.Def_Submission_ThreeSumApsp_Util_List
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.SuccPred
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Tactic.Positivity
public import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
public import Theorems.hex_bb.hex_fa.Thm_Light_SameOn_refl


set_option autoImplicit false
public section
open Light
open ThreeSumApsp
variable {μ μ' μ'' : ℕ → ℤ} {a b n : ℕ} {l l₁ l₂ : List ℤ} {x : ℤ}
namespace Light
namespace SameOutside
theorem _root_.solution : SameOutside μ μ a n := SameOn.refl
end SameOutside
end Light
