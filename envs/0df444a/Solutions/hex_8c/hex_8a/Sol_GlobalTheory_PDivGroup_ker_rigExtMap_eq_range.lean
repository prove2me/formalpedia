-- Prove2me | solution 1 for GlobalTheory.PDivGroup.ker_rigExtMap_eq_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:15:15.887149+00:00
-- url     : https://prove2.me/submissions/81277446-7ee9-46df-90bf-a52f6d750eaa

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}
variable (G)
variable {k : Type} [Field k] [CharP k p]
namespace GlobalTheory.PDivGroup
theorem _root_.solution
    (hW : ∃ (M : PDivGroup p k → ModuleCat.{0} (WittVector p k))
      (map : ∀ G H : PDivGroup p k, (G ⟶ H) →+ (M H →ₗ[WittVector p k] M G))
      (red : ∀ G : PDivGroup p k,
        M G →ₛₗ[(WittVector.constantCoeff : WittVector p k →+* k)] G.RigExt),
      (∀ G : PDivGroup p k, Module.Free (WittVector p k) (M G) ∧ Module.Finite (WittVector p k) (M G) ∧
        Module.finrank (WittVector p k) (M G) = G.height ∧ Function.Surjective (red G) ∧
        (∀ m, red G m = 0 ↔ ∃ n, m = p • n) ∧ map G G (𝟙 G) = LinearMap.id) ∧
      (∀ (G H K : PDivGroup p k) (f : G ⟶ H) (g : H ⟶ K),
        map G K (f ≫ g) = map G H f ∘ₗ map H K g) ∧
      ∀ (G H : PDivGroup p k) (f : G ⟶ H) (m : M H),
        red G (map G H f m) = PDivGroup.rigExtMap f (red H m))
    {G H : PDivGroup p k} {f : G ⟶ H} {g : H ⟶ G} (hf : f ≫ g = (p : ℤ_[p]) • 𝟙 G)
    (hg : g ≫ f = (p : ℤ_[p]) • 𝟙 H) :
    LinearMap.ker (rigExtMap f) = LinearMap.range (rigExtMap g) := by
  obtain ⟨M, map, red, h1, h2, h3⟩ := hW
  have hm : ∀ (K : PDivGroup p k) (m : M K), map K K ((p : ℤ_[p]) • 𝟙 K) m = p • m := fun K m => by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, (h1 K).2.2.2.2.2, LinearMap.smul_apply, LinearMap.id_apply]
  refine Submodule.ext fun x => ?_
  obtain ⟨m, rfl⟩ := (h1 H).2.2.2.1 x
  rw [LinearMap.mem_ker, ← h3, (h1 G).2.2.2.2.1]
  constructor
  · rintro ⟨n, hn⟩
    have := (h1 H).1
    have e : (p : WittVector p k) • m = (p : WittVector p k) • map H G g n := by
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← hn, ← hm, ← hg, h2,
        LinearMap.comp_apply]
    exact ⟨red G n, by rw [← h3, smul_right_injective _ (WittVector.p_nonzero p k) e]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := (h1 G).2.2.2.1 y
    rw [← (h1 G).2.2.2.2.1, h3, ← hy, ← h3, ← h3, ← LinearMap.comp_apply (map G H f), ← h2, hf, hm,
      (h1 G).2.2.2.2.1]
    exact ⟨n, rfl⟩
end GlobalTheory.PDivGroup
