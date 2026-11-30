-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCW.jp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:33:10.860341+00:00
-- url     : https://prove2.me/submissions/cafbb3d7-0404-4089-b43b-85590c796498

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
import Theorems.hex_d4.hex_8a.Thm_Formalism_MainNotions_UnusedSlot80_BCW_mJ_eq
import Theorems.hex_b7.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_BCW_cont_j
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
namespace Formalism.MainNotions.UnusedSlot80.BCW
theorem _root_.solution (T : LocLat G Qp LL O) (c : G → T.V) (h : c ∈ latticeFiniteCocycles PD T.L) :
    jp (O' := O') hc hO' T c ∈ latticeFiniteCocycles PD (bLoc (O' := O') hc hO' T).L := by
  obtain ⟨⟨⟨hcont, hcoc⟩, hT⟩, _, x, hx⟩ := h
  have hC : Continuous (jp (O' := O') hc hO' T c) := (cont_j hc hO' T).comp hcont
  have hK : ∀ g h, jp (O' := O') hc hO' T c (g * h) =
      jp (O' := O') hc hO' T c g + (bLoc (O' := O') hc hO' T).ρ g (jp (O' := O') hc hO' T c h) := by
    intro g h
    show (1 : LL') ⊗ₜ[LL] c (g * h) = (1 : LL') ⊗ₜ[LL] c g + bρ LL' T.ρ g ((1 : LL') ⊗ₜ[LL] c h)
    rw [hcoc, TensorProduct.tmul_add, bρ_tmul]
  have hM : ∀ g, jp (O' := O') hc hO' T c g ∈ (bLoc (O' := O') hc hO' T).L.T := by
    intro g
    show ((1 : LL') ⊗ₜ[LL] c g : LL' ⊗[LL] T.V) ∈ bT (LL' := LL') (O' := O') T.L.T
    exact Submodule.subset_span ⟨⟨c g, hT g (Set.mem_univ g)⟩, rfl⟩
  exact ⟨⟨⟨hC, hK⟩, fun g _ => hM g⟩, ⟨hC, hK⟩,
    mJ (B := B) LL' x, fun g => mJ_eq PD T.ρ g (c g) x (hx g)⟩
end Formalism.MainNotions.UnusedSlot80.BCW
