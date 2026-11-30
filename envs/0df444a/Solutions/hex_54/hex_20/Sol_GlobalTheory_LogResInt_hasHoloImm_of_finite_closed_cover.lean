-- Prove2me | solution 1 for GlobalTheory.LogResInt.hasHoloImm_of_finite_closed_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:09:39.933703+00:00
-- url     : https://prove2.me/submissions/f9d1da0a-bd68-47d1-94c3-01ff955d518e

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_6d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHoloImmOfFiniteClosedCover
import Theorems.hex_d5.hex_08.Thm_GlobalTheory_LogResInt_HasHoloImm_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogResInt
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
noncomputable section
namespace GlobalTheory.LogResInt
theorem _root_.solution {d : ℕ} {X : Type} [TopologicalSpace X]
    {A : FinHolAtlas d X} {F : Set (Set X)} (hF : F.Finite)
    (hcl : ∀ C ∈ F, IsClosed C) {R : Set X} {k : ℕ} (h : HasHoloImm A (⋃₀ F ∩ R) k) :
    ∃ C ∈ F, HasHoloImm A (C ∩ R) k := by
  obtain ⟨U, g, j, hU, ⟨z0, hz0⟩, hmaps, han, hinj⟩ := h
  have hgc : ∀ z ∈ U, ContinuousAt g z := by
    intro z hz
    have h0 : ContinuousAt (A.chart j ∘ g) z := (han z hz).continuousAt
    have h1 : ContinuousAt ((A.chart j).symm ∘ (A.chart j ∘ g)) z :=
      ContinuousAt.comp (g := (A.chart j).symm) (f := A.chart j ∘ g)
        ((A.chart j).continuousAt_symm ((A.chart j).map_source (hmaps hz).2)) h0
    refine h1.congr ?_
    filter_upwards [hU.mem_nhds hz] with w hw
    simp [(A.chart j).left_inv (hmaps hw).2]
  haveI : Countable F := hF.countable.to_subtype
  let f : Option F → Set (Fin k → ℂ) := fun i => match i with
    | none => Uᶜ
    | some C => closure (U ∩ g ⁻¹' (C : Set X))
  have hfc : ∀ i, IsClosed (f i) := by
    intro i; cases i with
    | none => exact hU.isClosed_compl
    | some C => exact isClosed_closure
  have hfu : ⋃ i, f i = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    by_cases hp : p ∈ U
    · obtain ⟨C, hC, hpC⟩ := (hmaps hp).1.1
      exact Set.mem_iUnion.2 ⟨some ⟨C, hC⟩, subset_closure ⟨hp, hpC⟩⟩
    · exact Set.mem_iUnion.2 ⟨none, hp⟩
  have hd := dense_iUnion_interior_of_closed hfc hfu
  obtain ⟨p, hpU, hp⟩ := hd.inter_open_nonempty U hU ⟨z0, hz0⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
  cases i with
  | none => exact absurd hpU (interior_subset hi)
  | some C =>
    refine ⟨C, C.2, U ∩ interior (f (some C)), g, j, hU.inter isOpen_interior, ⟨p, hpU, hi⟩,
      fun z hz => ⟨⟨?_, (hmaps hz.1).1.2⟩, (hmaps hz.1).2⟩,
      han.mono Set.inter_subset_left, fun z hz => hinj z hz.1⟩
    have hz' : z ∈ closure (U ∩ g ⁻¹' (C : Set X)) := interior_subset hz.2
    have := mem_closure_image (hgc z hz.1) hz'
    have hsub : g '' (U ∩ g ⁻¹' (C : Set X)) ⊆ (C : Set X) := by
      rintro _ ⟨y, hy, rfl⟩; exact hy.2
    exact (hcl C C.2).closure_subset_iff.2 hsub this
end GlobalTheory.LogResInt
