-- Prove2me | solution 1 for GlobalTheory.SumDatum.exists_tateSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:38.721081+00:00
-- url     : https://prove2.me/submissions/f5c8d47a-f04c-47d2-9f66-c90dc170cbab

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSandwichDatumBlockSumStatement
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedOfIntegers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.SumDatum
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G G₁ G₂ : PDivGroup p O}
  (i₁ : G₁ ⟶ G) (i₂ : G₂ ⟶ G) (q₁ : G ⟶ G₁) (q₂ : G ⟶ G₂)
include i₁ i₂
namespace GlobalTheory.SumDatum
theorem _root_.solution (h₁ : i₁ ≫ q₁ = 𝟙 _) (h₂ : i₂ ≫ q₂ = 𝟙 _) (h₁₂ : i₁ ≫ q₂ = 0)
    (h₂₁ : i₂ ≫ q₁ = 0) (h : q₁ ≫ i₁ + q₂ ≫ i₂ = 𝟙 _) :
    ∃ T : G.Tate ≃ₗ[ℤ_[p]] G₁.Tate × G₂.Tate,
      (∀ t, T t = (tateMap G G₁ O q₁ t, tateMap G G₂ O q₂ t)) ∧
      ∀ a b, T.symm (a, b) = tateMap G₁ G O i₁ a + tateMap G₂ G O i₂ b :=
  ⟨splitEquiv (tateMap G₁ G O i₁) (tateMap G₂ G O i₂) (tateMap G G₁ O q₁) (tateMap G G₂ O q₂)
    (fun x => by rw [← tateMap_comp, h₁, tateMap_id])
    (fun x => by rw [← tateMap_comp, h₂, tateMap_id])
    (fun x => by rw [← tateMap_comp, h₁₂, map_zero, LinearMap.zero_apply])
    (fun x => by rw [← tateMap_comp, h₂₁, map_zero, LinearMap.zero_apply])
    (fun x => by
      have := LinearMap.congr_fun (congrArg (tateMap G G O) h) x
      rwa [map_add, LinearMap.add_apply, tateMap_comp, tateMap_comp, tateMap_id] at this),
    fun _ => rfl, fun _ _ => rfl⟩
end GlobalTheory.SumDatum
