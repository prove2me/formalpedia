-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.cover_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:39:55.61661+00:00
-- url     : https://prove2.me/submissions/cc48da29-0a4f-4895-9e2c-17a34c095862

import Mathlib
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (T : LocLat G Qp LL O) (s : Finset (LatticeCohomology T.L))
    (hs : Submodule.span O (↑s : Set (LatticeCohomology T.L)) = latticeFiniteCohomology PD T.L) :
    ∃ g : (↥s → O) →ₗ[O] ↥(latticeFiniteCocycles PD T.L),
      ∀ z : ↥(latticeFiniteCocycles PD T.L), ∃ x : ↥s → O, (z : G → T.V) - (g x : G → T.V) ∈ latticeCoboundaries T.L := by
  classical
  have hmem : ∀ σ ∈ s, σ ∈ latticeFiniteCohomology PD T.L := fun σ hσ => hs ▸ Submodule.subset_span hσ
  have hle : latticeFiniteCocycles PD T.L ≤ latticeCocycles T.L := inf_le_left
  let incl := Submodule.inclusion hle
  let cls : ↥(latticeFiniteCocycles PD T.L) →ₗ[O] LatticeCohomology T.L := ((latticeCoboundaries T.L).comap (latticeCocycles T.L).subtype).mkQ.comp incl
  have hrep : ∀ σ : ↥s, ∃ w : ↥(latticeFiniteCocycles PD T.L), cls w = σ := by
    intro σ
    obtain ⟨y, hy, hyσ⟩ := Submodule.mem_map.1 (hmem σ σ.2)
    exact ⟨⟨y, hy⟩, by rw [← hyσ]; rfl⟩
  choose rep hrep using hrep
  refine ⟨Fintype.linearCombination O rep, fun z => ?_⟩
  have hz : cls z ∈ Submodule.span O (↑s : Set (LatticeCohomology T.L)) := by
    rw [hs]
    exact Submodule.mem_map.2 ⟨incl z, z.2, rfl⟩
  rw [Submodule.mem_span_finset'] at hz
  obtain ⟨c, hc⟩ := hz
  refine ⟨c, ?_⟩
  have hcls : cls (Fintype.linearCombination O rep c) = cls z := by
    rw [Fintype.linearCombination_apply, map_sum, ← hc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, hrep]
  have h0 : cls (z - Fintype.linearCombination O rep c) = 0 := by rw [map_sub, hcls, sub_self]
  have h1 : incl (z - Fintype.linearCombination O rep c) ∈ (latticeCoboundaries T.L).comap (latticeCocycles T.L).subtype :=
    (Submodule.Quotient.mk_eq_zero _).1 h0
  exact h1
end Formalism.MainNotions.RamifiedCoefficientChains
