-- Prove2me | solution 1 for PositivityTheory.HtPt.Rh.aflat_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:37:13.909296+00:00
-- url     : https://prove2.me/submissions/3f0dec06-2db7-49a4-96d3-96d773ce5a9c

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_6d.hex_71.Def_ReciprocityTheory_DualLattices_ExistsSmulMemOfMemSpan
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Theorems.hex_4c.hex_16.Thm_PositivityTheory_HtPt_Rh_mem_pInt
import Theorems.hex_a1.hex_a4.Thm_PositivityTheory_HtPt_Rh_afLat_eq
import Theorems.hex_2c.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_GR_comap_fg_of_valuationRing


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
namespace PositivityTheory.HtPt.Rh
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (AA : HopfOrder (C := C) R (ι → ZMod p)), (afLat p AA.carrier).FG := by
  intro p _ C _ _ _ v R _ _ hv hp ι _ _ AA
  haveI : IsDomain R := Function.Injective.isDomain (algebraMap R C) hv.hom_inj
  haveI : ValuationRing R :=
    { cond' := fun a b => by
        rcases le_total (v (algebraMap R C a)) (v (algebraMap R C b)) with h | h
        · obtain ⟨c, hc⟩ := hv.dvd_of_le h
          exact ⟨c, Or.inr hc.symm⟩
        · obtain ⟨c, hc⟩ := hv.dvd_of_le h
          exact ⟨c, Or.inl hc.symm⟩ }
  rw [afLat_eq, Submodule.comap_comp]
  apply comap_fg_of_valuationRing
  have hinj : Function.Injective (toC C R (ι → ZMod p)) := by
    intro f g h
    funext x
    exact hv.hom_inj (congrFun h x)
  apply Submodule.fg_of_fg_map_injective (toC C R (ι → ZMod p)) hinj
  have hle : AA.carrier ⊔ pFun R p (ι → ZMod p) ≤ LinearMap.range (toC C R (ι → ZMod p)) := by
    apply sup_le
    · intro f hf
      have hi := AA.le_int hf
      choose r hr using hi
      exact ⟨r, funext fun x => hr x⟩
    · intro f hf
      rw [pFun, Submodule.mem_pi] at hf
      choose r hr using fun x => mem_pInt.mp (hf x (Set.mem_univ x))
      refine ⟨fun x => r x * p, funext fun x => ?_⟩
      rw [hr x]
      simp [toC]
  rw [Submodule.map_comap_eq, inf_eq_right.mpr hle]
  apply Submodule.FG.sup
  · obtain ⟨B, _, hB⟩ := AA.lat
    rw [hB]
    exact Submodule.fg_span (Set.finite_range _)
  · have hP : pFun R p (ι → ZMod p) = Submodule.map ((p : R) • toC C R (ι → ZMod p)) ⊤ := by
      ext f
      simp only [Submodule.mem_map, Submodule.mem_top, true_and]
      rw [pFun, Submodule.mem_pi]
      constructor
      · intro hf
        choose r hr using fun x => mem_pInt.mp (hf x (Set.mem_univ x))
        refine ⟨r, funext fun x => ?_⟩
        rw [hr x]
        simp [toC, Algebra.smul_def, mul_comm]
      · rintro ⟨r, rfl⟩ x _
        rw [mem_pInt]
        exact ⟨r x, by simp [toC, Algebra.smul_def, mul_comm]⟩
    rw [hP]
    exact Submodule.FG.map _ Module.Finite.fg_top
end PositivityTheory.HtPt.Rh
