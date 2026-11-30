-- Prove2me | solution 1 for PositivityTheory.HtPt.Rh.ev_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:10:31.183295+00:00
-- url     : https://prove2.me/submissions/5a12cef4-dea6-422d-aa9a-4da7e08232d2

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_5a.hex_4a.Def_ReciprocityTheory_DualLattices_MemSupOfRestrictToSubgroupMemSq
import Definitions.hex_59.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfProdEq
import Definitions.hex_1b.hex_2d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TensorSpanLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh
open scoped TensorProduct Kronecker
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {Q : Type} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
namespace PositivityTheory.HtPt.Rh
theorem _root_.solution (hinj : Function.Injective (algebraMap R C)) (A : HopfOrder (C := C) R Q) :
    Function.Injective (ev A) := by
  obtain ⟨β, hβ, hA⟩ := A.lat
  let w : Q → subalg A := fun j => ⟨fun x => β x j, by
    change _ ∈ A.carrier
    rw [hA]
    exact Submodule.subset_span ⟨j, rfl⟩⟩
  have hw : Submodule.span R (Set.range w) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := (subalg A).val.toLinearMap) Subtype.val_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top]
    refine Eq.trans hA.symm ?_
    ext f
    exact ⟨fun hf => ⟨⟨f, hf⟩, rfl⟩, by rintro ⟨g, rfl⟩; exact g.2⟩
  have hsp : Submodule.span R (Set.range fun p : Q × Q => w p.1 ⊗ₜ[R] w p.2) = ⊤ := by
    rw [eq_top_iff]
    intro t ht
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | tmul a b =>
      have ha : a ∈ Submodule.span R (Set.range w) := hw ▸ Submodule.mem_top
      have hb : b ∈ Submodule.span R (Set.range w) := hw ▸ Submodule.mem_top
      obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 ha
      obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hb
      rw [TensorProduct.sum_tmul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩))
  refine LinearMap.injective_of_linearIndependent (f := (ev A).toLinearMap) hsp ?_
  have hu : IsUnit (β ⊗ₖ β) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
    exact (hβ.pow _).mul (hβ.pow _)
  have hli := Matrix.linearIndependent_cols_iff_isUnit.2 hu
  have : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).2 hinj
  exact hli.restrict_scalars' R
end PositivityTheory.HtPt.Rh
