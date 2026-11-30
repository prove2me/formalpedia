-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.cup_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:09.775162+00:00
-- url     : https://prove2.me/submissions/7db5376c-1de0-4408-b40a-860a3b4cb518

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
theorem _root_.solution {A A' : GRep G Qp LL O} {LA : Lattice (O := O) A.ρ}
    {LA' : Lattice (O := O) A'.ρ} {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL)
    (d : G → A.V) (c : G → A'.V ⧸ LA'.T) (g h : G) (hdg : d g ∈ LA.T) (v : A'.V)
    (hv : Submodule.Quotient.mk v = c h) :
    (Submodule.Quotient.mk (cupLD LA' P d c (g, h)) : LL ⧸ L1.T) =
      Submodule.Quotient.mk (P (d g) (A'.ρ g v)) := by
  rw [Submodule.Quotient.eq]
  show P (d g) (A'.ρ g (liftD LA' (c h))) - P (d g) (A'.ρ g v) ∈ L1.T
  have hl : liftD LA' (c h) - v ∈ LA'.T :=
    (Submodule.Quotient.eq LA'.T).mp
      ((Submodule.Quotient.mk_surjective LA'.T (c h)).choose_spec.trans hv.symm)
  have hm : A'.ρ g (liftD LA' (c h) - v) ∈ LA'.T := LA'.stable g _ hl
  obtain ⟨a, ha⟩ := (hd.2 _).mp hm (d g) hdg
  rw [← map_sub (P (d g)), ← map_sub (A'.ρ g), ha, hL1]
  exact ⟨a, rfl⟩
end Formalism.MainNotions.BlochKatoDuality.Br
