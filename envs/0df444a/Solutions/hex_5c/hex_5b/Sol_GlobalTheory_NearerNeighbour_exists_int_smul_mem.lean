-- Prove2me | solution 1 for GlobalTheory.NearerNeighbour.exists_int_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:18:01.747759+00:00
-- url     : https://prove2.me/submissions/9553519f-57d5-46ed-87a0-fa46f380a496

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_43.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntSmulIntegral
import Definitions.hex_3a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardParitySignLengthOfEq
import Theorems.hex_dd.hex_c0.Thm_GlobalTheory_IntegerScalarIntegral_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.NearerNeighbour
namespace GlobalTheory.NearerNeighbour
theorem _root_.solution {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (L : Submodule (𝓞 K) V)
    (hL : Submodule.span K (L : Set V) = ⊤) (y : V) : ∃ m : ℤ, m ≠ 0 ∧ m • y ∈ L := by
  first
  | exact @_root_.GlobalTheory.IntegerScalarIntegral.main
  | exact _root_.GlobalTheory.IntegerScalarIntegral.main
  | (apply _root_.GlobalTheory.IntegerScalarIntegral.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.IntegerScalarIntegral.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.IntegerScalarIntegral.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.IntegerScalarIntegral.main ..)
end GlobalTheory.NearerNeighbour
