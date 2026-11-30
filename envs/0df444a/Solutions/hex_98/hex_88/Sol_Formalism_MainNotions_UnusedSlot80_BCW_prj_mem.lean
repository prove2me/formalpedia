-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCW.prj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:25:20.039487+00:00
-- url     : https://prove2.me/submissions/43acdbee-95a4-4fc2-bdf6-cf5c0041e6a5

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
import Theorems.hex_89.hex_ba.Thm_Formalism_MainNotions_UnusedSlot80_BCW_prj_bT
import Theorems.hex_6f.hex_d5.Thm_Formalism_MainNotions_UnusedSlot80_BCW_mP_eq
import Theorems.hex_6e.hex_5f.Thm_Formalism_MainNotions_UnusedSlot80_BCW_prj_coc
import Theorems.hex_bd.hex_70.Thm_Formalism_MainNotions_UnusedSlot80_BCW_cont_prj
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
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' O O' : Type} [Field LL] [Field LL']
    [Algebra Qp LL] [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
    [TopologicalSpace LL] [TopologicalSpace LL'] [IsTopologicalRing LL'] [CommRing O] [IsDomain O]
    [Algebra O LL] [IsFractionRing O LL] [CommRing O'] [Algebra O' LL'] [Algebra O O'] [Algebra O LL']
    [IsScalarTower O O' LL'] [IsScalarTower O LL LL']
variable (hc : Continuous (algebraMap LL LL')) (hO' : Function.Injective (algebraMap O' LL'))
variable {ι : Type} [Fintype ι] (bO : Module.Basis ι O O') (bL : Module.Basis ι LL LL')
    (hb : ∀ i, bL i = algebraMap O' LL' (bO i)) (hlin : ∀ φ : LL' →ₗ[LL] LL, Continuous φ)
include hb hlin
namespace Formalism.MainNotions.UnusedSlot80.BCW
theorem _root_.solution (T : LocLat G Qp LL O) (k : ι) (d : G → (bLoc (O' := O') hc hO' T).V)
    (h : d ∈ latticeFiniteCocycles PD (bLoc (O' := O') hc hO' T).L) :
    (fun g => prj (bL.coord k) T.V (d g)) ∈ latticeFiniteCocycles PD T.L := by
  obtain ⟨⟨⟨hcont, hcoc⟩, hT⟩, _, x, hx⟩ := h
  have hC : Continuous (fun g => prj (bL.coord k) T.V (d g)) :=
    (cont_prj hc hO' hlin T (bL.coord k)).comp hcont
  have hK : ∀ g h, prj (bL.coord k) T.V (d (g * h)) =
      prj (bL.coord k) T.V (d g) + T.ρ g (prj (bL.coord k) T.V (d h)) := by
    intro g h
    exact (congrArg (prj (bL.coord k) T.V) (hcoc g h)).trans (prj_coc _ T.ρ g (d g) (d h))
  exact ⟨⟨⟨hC, hK⟩, fun g _ => prj_bT bO bL hb k T.L.T (d g) (hT g (Set.mem_univ g))⟩, ⟨hC, hK⟩,
    mP (B := B) (bL.coord k) x, fun g => mP_eq PD (bL.coord k) T.ρ g (d g) x (hx g)⟩
end Formalism.MainNotions.UnusedSlot80.BCW
