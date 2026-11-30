-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.liftb_res_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:20:14.297135+00:00
-- url     : https://prove2.me/submissions/7c3e1d73-054f-41f6-a66d-e424761e3206

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (H : Subgroup G) (hH : H = ⊤) (T : LocLat G Qp LL O) :
    Function.Surjective (Formalism.MainNotions.DeltaInvariantLattices.res H T) := by
  intro κ
  induction κ using Submodule.Quotient.induction_on with
  | H c =>
    have hm : ∀ g : G, g ∈ H := fun g => hH ▸ Subgroup.mem_top g
    obtain ⟨⟨hcont, hcoc⟩, hT⟩ := c.2
    have hc' : (fun g : G => (c : ↥H → T.V) ⟨g, hm g⟩) ∈ latticeCocycles T.L := by
      refine ⟨⟨hcont.comp (continuous_id.subtype_mk hm), fun g h => ?_⟩, fun g _ => hT _ (Set.mem_univ _)⟩
      exact hcoc ⟨g, hm g⟩ ⟨h, hm h⟩
    refine ⟨Submodule.Quotient.mk ⟨_, hc'⟩, ?_⟩
    rfl
end Formalism.MainNotions.LiftingTheory
