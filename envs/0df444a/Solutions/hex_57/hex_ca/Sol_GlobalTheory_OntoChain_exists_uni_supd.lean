-- Prove2me | solution 1 for GlobalTheory.OntoChain.exists_uni_supd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:35:21.974365+00:00
-- url     : https://prove2.me/submissions/d852b761-b543-4e84-a305-8a89c052039c

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
variable {k : Type} [Field k] {r n : ℕ}
namespace GlobalTheory.OntoChain
theorem _root_.solution (hn : 0 < n) (a : k) :
    ∃ u : GL (Fin (n + 1)) k, IsUniU (u : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ∧
      supd (u : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = a := by
  let i0 : Fin n := ⟨0, hn⟩
  have hne : i0.castSucc ≠ i0.succ := (Fin.castSucc_lt_succ (i := i0)).ne
  have hdet : (Matrix.transvection i0.castSucc i0.succ a).det ≠ 0 := by
    rw [Matrix.det_transvection_of_ne _ _ hne]; exact one_ne_zero
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
  · show Matrix.transvection i0.castSucc i0.succ a i i = 1
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_of_ne, add_zero]
    rintro ⟨h1, h2⟩
    exact hne (h1.trans h2.symm)
  · show Matrix.transvection i0.castSucc i0.succ a i j = 0
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hij.ne', Matrix.single_apply_of_ne, add_zero]
    rintro ⟨rfl, rfl⟩
    exact absurd hij (Fin.castSucc_lt_succ (i := i0)).not_gt
  · show ∑ i : Fin n, Matrix.transvection i0.castSucc i0.succ a i.castSucc i.succ = a
    rw [Finset.sum_eq_single i0]
    · rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.single_apply_same, zero_add]
    · intro i _ hi
      rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne (Fin.castSucc_lt_succ (i := i)).ne,
        Matrix.single_apply_of_ne, add_zero]
      rintro ⟨h1, -⟩
      exact hi (Fin.castSucc_injective _ h1).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
end GlobalTheory.OntoChain
