-- Prove2me | solution 1 for GlobalTheory.LocM.StepFrame.uniq_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:44:32.724647+00:00
-- url     : https://prove2.me/submissions/cbfbc215-0387-48be-b54b-18b3d487a092

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFramesStatement
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.LocM.MapComp GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepFrame
theorem _root_.solution {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {n : ℕ} (v : Fin n → N) :
    (∀ z : N, ∃! a : Fin n → R, z = ∑ i, a i • v i) ↔ LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      obtain ⟨a, _, ha⟩ := h 0
      have h1 := ha g hg.symm
      have h2 := ha 0 (by simp)
      rw [h1.trans h2.symm]; rfl
    · rw [eq_top_iff]; intro w _
      obtain ⟨a, ha, _⟩ := h w
      rw [ha]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · rintro ⟨hli, hsp⟩ w
    have hw : w ∈ Submodule.span R (Set.range v) := hsp ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hw
    refine ⟨a, ha.symm, fun b hb => ?_⟩
    have := Fintype.linearIndependent_iff.1 hli (b - a)
      (by simp [sub_smul, Finset.sum_sub_distrib, ha, ← hb])
    funext i
    have := this i
    rw [Pi.sub_apply, sub_eq_zero] at this
    exact this
