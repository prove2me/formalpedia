-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.exists_hasLen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:13:47.202024+00:00
-- url     : https://prove2.me/submissions/3d2e562d-85ff-4681-b2f3-ec5701bdce6f

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Theorems.hex_7f.hex_e6.Thm_PositivityTheory_HtPt_Rc_free_of_fg
import Theorems.hex_f5.hex_64.Thm_PositivityTheory_HtPt_Rc_fg_inf_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution (hv : v.Integers R) {Y : Type} (A B : Submodule R (Y → C)) (hA : A.FG)
    (hB : B.FG) : ∃ x, HasLen v R (A ⧸ B.comap A.subtype) x := by
  classical
  haveI := hv.hom_inj.isDomain
  haveI : Module.Finite R A := Module.Finite.iff_fg.mpr hA
  haveI : Module.Free R A := free_of_fg hv A hA
  set K : Submodule R A := B.comap A.subtype with hK
  have hKfg : K.FG := by
    apply Submodule.fg_of_fg_map_injective A.subtype A.injective_subtype
    rw [hK, Submodule.map_comap_subtype]
    have h5 := fg_inf_comap hv A hA LinearMap.id B hB
    simpa using h5
  let b := Module.finBasis R A
  let e := b.equivFun
  obtain ⟨s, hs⟩ := hKfg.map (e : A →ₗ[R] (Fin (Module.finrank R A) → R))
  obtain ⟨c, ⟨f⟩⟩ := Smith.smith_gen hv (Module.finrank R A)
    (fun i : s => (i : Fin (Module.finrank R A) → R))
  refine ⟨_, Module.finrank R A, c, ⟨?_⟩, rfl⟩
  have hr : Set.range (fun i : s => (i : Fin (Module.finrank R A) → R)) = ↑s := by
    first
    | (ext; simp)
    | ext
    | simp
  have hs' : Submodule.span R (Set.range (fun i : s => (i : Fin (Module.finrank R A) → R))) =
      K.map (e : A →ₗ[R] (Fin (Module.finrank R A) → R)) := by
    rw [hr, hs]
  exact (Submodule.Quotient.equiv K _ e (by rw [hs'] <;> rfl)).trans f
end PositivityTheory.HtPt.Rc
