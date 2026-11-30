-- Prove2me | solution 1 for P2M_GlobalTheory_CokerLift_killsCoker_Y__cb66aceaafaa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:15:12.183694+00:00
-- url     : https://prove2.me/submissions/bab576bc-1ac3-4126-9e81-23ec61a90575

import Mathlib
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_f3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KillsCokerAllOfKillsCokerPhiModuleLattice
import Theorems.hex_5a.hex_75.Thm_P2M_GlobalTheory_BK_Descent_mem_Y__0a5a98ce4d79


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CokerLift
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fact l.Prime]
namespace GlobalTheory.CokerLift
theorem _root_.solution [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
    {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} {Δ₁ : Descent P} {Δ₂ : Descent Q}
    (F : Descent.Hom Δ₁ Δ₂) (n η : ℕ) (hY : KillsCoker F.app n (Δ₁.Y η) (Δ₂.Y η)) :
    KillsCoker F.app n (Δ₁.Y' η) (Δ₂.Y' η) := by
  intro y hy
  obtain ⟨y₀, h₀, rfl⟩ := Δ₂.mem_Y'.1 hy
  obtain ⟨x, hx, hxy⟩ := hY y₀ h₀
  exact ⟨_, Δ₁.mem_Y'.2 ⟨x, hx, rfl⟩, by rw [map_smul, hxy, smul_comm]⟩
end GlobalTheory.CokerLift
