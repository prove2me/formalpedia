-- Prove2me | solution 1 for P2M_GlobalTheory_PerfdLat_OmegaProj_exists_smul_dual__169f675638ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:51:59.097839+00:00
-- url     : https://prove2.me/submissions/2a7ef290-ce0b-437a-89bc-2a8a2702c016

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.OmegaProj
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.PerfdLat.OmegaProj
theorem _root_.solution {B X Y : Type} [CommRing B] [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
    {a : B} (ha : IsSMulRegular B a) (F : X →ₗ[B] Module.Dual B Y) (hF : ∀ x y, ∃ r, a * r = F x y) :
    ∃ Ψ : X →ₗ[B] Module.Dual B Y, ∀ x y, a * Ψ x y = F x y := by
  choose g hg using hF
  refine ⟨LinearMap.mk₂ B g (fun x₁ x₂ y => ha ?_) (fun r x y => ha ?_) (fun x y₁ y₂ => ha ?_)
    (fun r x y => ha ?_), hg⟩
  · change a * g (x₁ + x₂) y = a * (g x₁ y + g x₂ y)
    rw [hg, mul_add, hg, hg, map_add, LinearMap.add_apply]
  · change a * g (r • x) y = a * (r * g x y)
    rw [hg, map_smul, LinearMap.smul_apply, ← hg, smul_eq_mul]
    ring
  · change a * g x (y₁ + y₂) = a * (g x y₁ + g x y₂)
    rw [hg, mul_add, hg, hg, map_add]
  · change a * g x (r • y) = a * (r * g x y)
    rw [hg, map_smul, ← hg, smul_eq_mul]
    ring
end GlobalTheory.PerfdLat.OmegaProj
