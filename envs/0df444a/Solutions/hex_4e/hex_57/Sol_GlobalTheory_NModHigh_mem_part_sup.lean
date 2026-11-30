-- Prove2me | solution 1 for GlobalTheory.NModHigh.mem_part_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:29:46.947971+00:00
-- url     : https://prove2.me/submissions/4ef6bb21-b2f4-4d11-9bb7-dc602ccf53d9

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.NModHigh
theorem _root_.solution {W : Submodule K (Vec K a ι)} (π : Vec K a ι →ₗ[K] Vec K a ι)
    (hπW : ∀ v, π v ∈ W) (hπ : ∀ v ∈ W, π v = v) {V₁ V₂ : Submodule O (Vec K a ι)}
    (h₁ : ∀ v ∈ V₁, π v ∈ V₁) (h₂ : ∀ v ∈ V₂, π v ∈ V₂) {x : Vec K a ι} (hx : x ∈ V₁ ⊔ V₂)
    (hxW : x ∈ W) : x ∈ part W V₁ ⊔ part W V₂ := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [← hπ _ hxW, map_add]
  exact Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨h₁ y hy, hπW y⟩)
    (Submodule.mem_inf.2 ⟨h₂ z hz, hπW z⟩)
end GlobalTheory.NModHigh
