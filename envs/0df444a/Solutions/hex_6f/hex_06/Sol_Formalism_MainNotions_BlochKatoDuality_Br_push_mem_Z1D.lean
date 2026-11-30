-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.push_mem_Z1D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:17.141045+00:00
-- url     : https://prove2.me/submissions/9fc9b244-452a-459f-a758-90f720ab5d9b

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_19.hex_ce.Thm_Formalism_MainNotions_BlochKatoDuality_Br_exists_lin_lift
import Theorems.hex_2a.hex_e8.Thm_Formalism_MainNotions_BlochKatoDuality_Br_lat_open
import Theorems.hex_5d.hex_ed.Thm_Formalism_MainNotions_BlochKatoDuality_Br_locConst_mk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (hopen : IsOpen (Set.range (algebraMap O LL))) {X U : GRep G Qp LL O}
    (LY : Lattice (O := O) X.ρ) (LT : Lattice (O := O) U.ρ) (φ : ↥LY.T →ₗ[O] (U.V ⧸ LT.T))
    (hφ : IsGMapD LY LT φ) (y : ↥(latticeCocycles LY)) : pushD LY LT φ y ∈ divisibleCocycles LT := by
  have : IsTopologicalAddGroup U.V := IsModuleTopology.topologicalAddGroup LL U.V
  obtain ⟨ψ, hψ⟩ := exists_lin_lift LY.T LY.fg LY.span LT.T φ
  refine ⟨?_, fun g h => ?_⟩
  · have hc : Continuous fun g => ψ ((y : G → X.V) g) :=
      (IsModuleTopology.continuous_of_linearMap ψ).comp y.2.1.1
    have h := locConst_mk LT.T (lat_open hopen LT.T LT.fg LT.span) _ hc
    have he : pushD LY LT φ y = fun g => (Submodule.Quotient.mk (ψ ((y : G → X.V) g)) : U.V ⧸ LT.T) := by
      funext g
      exact hψ (evT LY g y)
    rw [he]
    exact h
  · have he : evT LY (g * h) y = evT LY g y + actT LY g (evT LY h y) :=
      Subtype.ext (y.2.1.2 g h)
    show φ (evT LY (g * h) y) = φ (evT LY g y) + actD LT g (φ (evT LY h y))
    rw [he, map_add, hφ]
    rfl
end Formalism.MainNotions.BlochKatoDuality.Br
