-- Prove2me | solution 1 for PeterfalviProblem.map_primeLine_conj_sigmaSL2_le_normalizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:54:02.613629+00:00
-- url     : https://prove2.me/submissions/210489bc-3fe7-4233-96aa-f47bb5012df6

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_a1.hex_53.Thm_PeterfalviProblem_SL2_elemY_inv_conj_upper_one
import Theorems.hex_e4.hex_78.Thm_PeterfalviProblem_sigmaSL2_inl
import Theorems.hex_e0.hex_ce.Thm_PeterfalviProblem_mem_primeLine_two
import Theorems.hex_3b.hex_92.Thm_PeterfalviProblem_elemW_mem_normalizer_complement
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply


attribute [local simp] PeterfalviProblem.sigmaSL2_inl

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
namespace PeterfalviProblem
theorem _root_.solution (q : ℕ) (hq : q ≠ 0) :
    (primeLine 2 q).map
        ((MulAut.conj (SL2.elemY (F := GaloisField 2 q))⁻¹).toMonoidHom.comp (sigmaSL2 q hq)) ≤
      Subgroup.normalizer
        (((normOneFrobeniusComplement 2 q).map (sigmaSL2 q hq) :
            Subgroup (SpecialLinearGroup (Fin 2) (GaloisField 2 q))) :
          Set (SpecialLinearGroup (Fin 2) (GaloisField 2 q))) := by
  rintro x ⟨g, hg, rfl⟩
  rcases mem_primeLine_two q hg with rfl | rfl
  · rw [map_one]
    exact Subgroup.one_mem _
  · rw [MonoidHom.comp_apply, primeLineGenerator, sigmaSL2_inl, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv, SL2.elemY_inv_conj_upper_one]
    exact elemW_mem_normalizer_complement q hq
end PeterfalviProblem
