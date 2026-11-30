-- Prove2me | solution 1 for LateralTheory.E.BaseIntPf.BaseInt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:25.281067+00:00
-- url     : https://prove2.me/submissions/593a5b3d-8784-40b8-843b-27470c8d7dfd

import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_77.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_BaseIntPf
import Theorems.hex_99.hex_d4.Thm_LateralTheory_E_BaseIntPf_reduced_of_flat_preimm
import Theorems.hex_6b.hex_f3.Thm_LateralTheory_E_BaseIntPf_gen_spec
import Theorems.hex_72.hex_42.Thm_GlobalTheory_GenericExt_flat_fromSpecStalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology
open LateralTheory LateralTheory.E LateralTheory.E.BaseIntPf
namespace LateralTheory.E.BaseIntPf
theorem _root_.solution : LateralTheory.E.BaseAICPf.BaseInt := by
  intro Z S c _ _ _ hZ hS x
  have := hZ.1; have := hS.1
  have : Flat (S.fromSpecStalk x) := GlobalTheory.GenericExt.flat_fromSpecStalk S x
  have : IsReduced (Limits.pullback c (S.fromSpecStalk x) : Scheme.{0}) := reduced_of_flat_preimm (pullback.fst c (S.fromSpecStalk x))
  have hT : IsIrreducible (Set.range (pullback.fst c (S.fromSpecStalk x)).base) := by
    have hη : genericPoint Z ∈ Set.range (pullback.fst c (S.fromSpecStalk x)).base := by
      rw [Scheme.Pullback.range_fst, Scheme.range_fromSpecStalk]
      exact gen_spec c x
    rw [← isIrreducible_iff_closure]
    have : closure (Set.range (pullback.fst c (S.fromSpecStalk x)).base) = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← (genericPoint_spec Z).def]
      exact closure_mono (Set.singleton_subset_iff.mpr hη)
    rw [this]; exact IrreducibleSpace.isIrreducible_univ Z
  have : IrreducibleSpace (Set.range (pullback.fst c (S.fromSpecStalk x)).base) := Subtype.irreducibleSpace hT
  have : IrreducibleSpace (Limits.pullback c (S.fromSpecStalk x) : Scheme.{0}) :=
    ((pullback.fst c (S.fromSpecStalk x)).isEmbedding.toHomeomorph).irreducibleSpace_iff.mpr inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _
end LateralTheory.E.BaseIntPf
