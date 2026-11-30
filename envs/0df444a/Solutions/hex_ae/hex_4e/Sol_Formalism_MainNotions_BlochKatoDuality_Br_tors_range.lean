-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.tors_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:46:42.53972+00:00
-- url     : https://prove2.me/submissions/7ded8ccf-e5fc-4722-91bc-2e6f7fc2fd77

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_e4.hex_de.Thm_Formalism_MainNotions_BlochKatoDuality_Br_exists_quot_embed
import Theorems.hex_bc.hex_83.Thm_Formalism_MainNotions_BlochKatoDuality_Br_connectingMap_alt
import Theorems.hex_53.hex_f1.Thm_Formalism_MainNotions_BlochKatoDuality_Br_torsion_le_connecting_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution {A : GRep G Qp LL O} (LA : Lattice (O := O) A.ρ) :
    ∃ (N : Submodule O (Fin (finrank O ↥LA.T) → KO O)) (δ : ↥N →ₗ[O] ↥(latticeFiniteCohomology PD LA)),
      Submodule.torsion O ↥(latticeFiniteCohomology PD LA) ≤ LinearMap.range δ := by
  obtain ⟨E, hE⟩ := exists_quot_embed (LL := LL) LA.T LA.fg LA.span
  have hs : Function.Surjective (E.submoduleMap (coboundaryPreimage LA)) :=
    LinearMap.submoduleMap_surjective E (coboundaryPreimage LA)
  have hk : LinearMap.ker (E.submoduleMap (coboundaryPreimage LA)) ≤ LinearMap.ker (connectingMap PD LA) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    apply connectingMap_alt
    rw [← hE, LinearMap.mem_ker]
    exact congrArg Subtype.val hv
  refine ⟨(coboundaryPreimage LA).map E, (Submodule.liftQ _ (connectingMap PD LA) hk) ∘ₗ
    ((E.submoduleMap (coboundaryPreimage LA)).quotKerEquivOfSurjective hs).symm.toLinearMap, ?_⟩
  intro x hx
  obtain ⟨v, rfl⟩ := torsion_le_connecting_range PD LA hx
  refine ⟨E.submoduleMap (coboundaryPreimage LA) v, ?_⟩
  have : ((E.submoduleMap (coboundaryPreimage LA)).quotKerEquivOfSurjective hs).symm
      (E.submoduleMap (coboundaryPreimage LA) v) = Submodule.Quotient.mk v := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, this]
  rfl
end Formalism.MainNotions.BlochKatoDuality.Br
