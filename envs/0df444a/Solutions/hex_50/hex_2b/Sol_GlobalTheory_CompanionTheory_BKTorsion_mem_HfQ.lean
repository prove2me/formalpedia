-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BKTorsion.mem_HfQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:42:49.742635+00:00
-- url     : https://prove2.me/submissions/66f8eeb2-e9d6-4e2b-9069-dc7036468e28

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_5b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAll
import Definitions.hex_78.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoCokernelOfDualityEuler

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
namespace GlobalTheory.CompanionTheory.BKTorsion
theorem _root_.solution (L : Lattice (O := O) A.ρ) (I : Submodule O ↥L.T) (hI : StableSub L I)
    (c : G → ↥L.T ⧸ I) :
    c ∈ HfQ PD L I hI ↔ ∃ d : ↥(latticeCocycles L), (d : G → A.V) ∈ latticeFiniteCocycles PD L ∧ c = redT L I d := by
  constructor
  · intro hc
    obtain ⟨_, ⟨d, hd, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have ht : cob A.ρ (t : A.V) ∈ latticeCocycles L :=
      ⟨coboundary_mem_cocycles A _, fun g _ => L.T.sub_mem (L.stable g _ t.2) t.2⟩
    refine ⟨d + ⟨_, ht⟩, (latticeFiniteCocycles PD L).add_mem hd ⟨ht, coboundary_mem_finite_cocycles PD A _⟩, ?_⟩
    rw [map_add]
    rfl
  · rintro ⟨d, hd, rfl⟩
    exact Submodule.mem_sup_left ⟨d, hd, rfl⟩
end GlobalTheory.CompanionTheory.BKTorsion
