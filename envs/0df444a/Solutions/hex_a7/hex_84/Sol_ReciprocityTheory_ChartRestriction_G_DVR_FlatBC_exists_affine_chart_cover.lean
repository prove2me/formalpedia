-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.FlatBC.exists_affine_chart_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:06:08.304513+00:00
-- url     : https://prove2.me/submissions/02b03b9e-286c-4650-96d4-480c6b0438f4

import Mathlib
import Definitions.hex_c4.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBTransport
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec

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
open TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
open AlgebraicGeometry CategoryTheory TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi
namespace ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
theorem _root_.solution {X : Scheme.{0}} [CompactSpace X] (L : LB X) (hL : L.IsLB) :
    ∃ (n : ℕ) (V : Fin n → X.Opens) (c : Fin n → L.ι), (∀ k, IsAffineOpen (V k)) ∧ (∀ k, V k ≤ L.U (c k)) ∧
      ⨆ k, V k = ⊤ := by
  classical
  have hx : ∀ x : X, ∃ (c : L.ι) (V : X.Opens), IsAffineOpen V ∧ V ≤ L.U c ∧ x ∈ V := by
    intro x
    have : x ∈ (⨆ i, L.U i : X.Opens) := by rw [hL.cover]; trivial
    obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.1 this
    obtain ⟨V, hV, hxV, hVc⟩ := (Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens) hc
    exact ⟨c, V, hV, hVc, hxV⟩
  choose c V hVa hVc hxV using hx
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X)) (fun x => (V x).isOpen)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩)
  refine ⟨t.card, fun k => V (t.equivFin.symm k), fun k => c (t.equivFin.symm k), fun k => hVa _, fun k => hVc _, ?_⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨t.equivFin ⟨x, hx⟩, by simpa using hy⟩
end ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
