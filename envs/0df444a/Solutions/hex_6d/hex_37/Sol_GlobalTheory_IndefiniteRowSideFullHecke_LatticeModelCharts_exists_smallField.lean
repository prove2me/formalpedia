-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts.exists_smallField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:59:07.730219+00:00
-- url     : https://prove2.me/submissions/9c173049-7a22-491c-a585-a422aa281b04

import Mathlib
import Definitions.hex_d5.hex_cf.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_AbelianAt
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_4e.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LatticeModelCharts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.DIV.Cons NumberField
open scoped PowerSeries Cardinal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts
namespace GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts
theorem _root_.solution {p : ℕ} (F : CF p) (h : #F.C ≤ 𝔠) :
    ∃ (F' : SmallField p) (e : F'.toCF.C ≃+* F.C), ∀ x, ‖e x‖ = ‖x‖ := by
  obtain ⟨ι⟩ : Nonempty (F.C ↪ ℝ) := by
    rw [← Cardinal.le_def, Cardinal.mk_real]; exact h
  let ι' : F.C → Code := fun x => ⟨ι x⟩
  have hι : Function.Injective ι' := fun x y hxy => ι.injective (congrArg Code.val hxy)
  let S : Set Code := Set.range ι'
  let e₀ : S ≃ F.C := (Equiv.ofInjective ι' hι).symm
  letI : Field S := e₀.field
  let e : S ≃+* F.C := e₀.ringEquiv
  letI nf : NormedField S := NormedField.induced S F.C (e : S →+* F.C) e.injective
  have hn : ∀ x : S, ‖x‖ = ‖e x‖ := fun _ => rfl
  letI nt : NontriviallyNormedField S :=
    { nf with
      non_trivial := by
        obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := F.C)
        exact ⟨e.symm x, by rw [hn, e.apply_symm_apply]; exact hx⟩ }
  have hiso : Isometry e := AddMonoidHomClass.isometry_of_norm e fun x => (hn x).symm
  haveI : IsUltrametricDist S :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
      rw [hn, hn, hn, map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  haveI : IsAlgClosed S := IsAlgClosed.of_ringEquiv F.C S e.symm
  haveI : CompleteSpace S := (IsometryEquiv.mk e.toEquiv hiso).completeSpace
  haveI : CharZero S := (e : S →+* F.C).charZero
  exact ⟨{ S := S, norm_p := by rw [hn, map_natCast, F.norm_p] }, e, fun x => (hn x).symm⟩
end GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts
