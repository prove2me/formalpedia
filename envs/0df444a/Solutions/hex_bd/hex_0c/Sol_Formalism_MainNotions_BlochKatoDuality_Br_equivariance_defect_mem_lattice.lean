-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.equivariance_defect_mem_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:11.928608+00:00
-- url     : https://prove2.me/submissions/f35b71e4-864e-40cf-97ff-ad736364f771

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD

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
theorem _root_.solution {X U : GRep G Qp LL O} (LY : Lattice (O := O) X.ρ) (LT : Lattice (O := O) U.ρ)
    (φ : ↥LY.T →ₗ[O] (U.V ⧸ LT.T)) (hφ : IsGMapD LY LT φ) (ψ : X.V →ₗ[LL] U.V)
    (hψ : ∀ y : ↥LY.T, φ y = Submodule.Quotient.mk (ψ y)) (g : G) (y : X.V) (hy : y ∈ LY.T) :
    U.ρ g (ψ y) - ψ (X.ρ g y) ∈ LT.T := by
  have h1 := hφ g ⟨y, hy⟩
  rw [hψ, hψ] at h1
  have h2 : repD LT g (Submodule.Quotient.mk (ψ y)) = Submodule.Quotient.mk (U.ρ g (ψ y)) := rfl
  rw [h2] at h1
  exact (Submodule.Quotient.eq LT.T).mp h1.symm
end Formalism.MainNotions.BlochKatoDuality.Br
