-- Prove2me | solution 1 for GlobalTheory.Points.tendsto_iff_of_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:39:50.757115+00:00
-- url     : https://prove2.me/submissions/64f60afb-5599-4f08-b102-07e80c63cc69

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_f0.hex_86.Thm_GlobalTheory_Points_tendsto_valR_of_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CommRingCat.HomTopology
variable {C : Type} [CommRing C] [TopologicalSpace C] {X Y : Scheme.{0}}
variable [IsTopologicalRing C]
variable [IsLocalRing C] [IsOpenUnits C]
namespace GlobalTheory.Points
theorem _root_.solution {B : Type*} {e : B → (Sp C ⟶ X)} {l : Filter B} {x : Sp C ⟶ X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : ⊤ ≤ x ⁻¹ᵁ U) {s : Set Γ(X, U)} (hs : Subring.closure s = ⊤) :
    Tendsto e l (𝓝 x) ↔ (∀ᶠ b in l, ⊤ ≤ e b ⁻¹ᵁ U) ∧
      ∀ f ∈ s, Tendsto (fun b => valR (e b) U f) l (𝓝 (valR x U f)) :=
  ⟨fun H => ⟨(tendsto_iff.1 H U hx).1, fun f _ => (tendsto_iff.1 H U hx).2 f⟩,
    fun H => tendsto_of_isAffineOpen hU hx H.1 fun f =>
      tendsto_valR_of_closure hx H.1 H.2 (hs ▸ Subring.mem_top f)⟩
end GlobalTheory.Points
