-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointResPf.pick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:01:01.897851+00:00
-- url     : https://prove2.me/submissions/72816efe-b9fc-4251-9162-694ad5d088e7

import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
namespace LateralTheory.E.LeafCoordsPointResPf
theorem _root_.solution {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (d : ℕ)
    (g : ι → V) (i0 : ι) (hs : Submodule.span K (Set.range g) = ⊤)
    (hd : Module.finrank K V ≤ d) : ∃ f : Fin d → ι, Submodule.span K (Set.range (g ∘ f)) = ⊤ := by
  classical
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent K (Set.range g)
  rw [hs] at hsp
  let bb : Module.Basis b K V := Module.Basis.mk hli (by rw [Subtype.range_coe]; exact hsp.ge)
  have : Finite b := Module.Finite.finite_basis bb
  have : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b ≤ d := (Module.finrank_eq_card_basis bb).symm ▸ hd
  let e := Fintype.equivFin b
  have hpre : ∀ v : b, ∃ i, g i = v := fun v => hb v.2
  let f : Fin d → ι := fun j => if h : j.val < Fintype.card b then Classical.choose (hpre (e.symm ⟨j, h⟩)) else i0
  refine ⟨f, eq_top_iff.mpr ?_⟩
  rw [← hsp]
  apply Submodule.span_le.mpr
  intro v hv
  apply Submodule.subset_span
  refine ⟨⟨(e ⟨v, hv⟩).val, lt_of_lt_of_le (e ⟨v, hv⟩).2 hcard⟩, ?_⟩
  simp only [Function.comp_apply, f, (e ⟨v, hv⟩).2, dite_true]
  rw [Classical.choose_spec (hpre _)]
  simp
end LateralTheory.E.LeafCoordsPointResPf
