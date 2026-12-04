-- Prove2me | solution 1 for GlobalTheory.PDivGroup.frobenius_verschiebung
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:11.194032+00:00
-- url     : https://prove2.me/submissions/5b429dbf-53a5-4005-918c-28888ac677dc

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_8f.hex_92.Thm_GlobalTheory_PDivGroup_eq_zero_of_prime_smul_eq_zero
import Theorems.hex_f3.hex_64.Thm_GlobalTheory_PDivGroup_relFrob_comp_verschiebung
import Theorems.hex_9b.hex_b6.Thm_GlobalTheory_PDivGroup_verschiebung_comp_relFrob
import Theorems.hex_15.hex_eb.Thm_GlobalTheory_PDivGroup_eq_verschiebung_of_relFrob_comp
import Theorems.hex_26.hex_ac.Thm_GlobalTheory_PDivGroup_SemiHom_app_relFrob
import Theorems.hex_1e.hex_e8.Thm_GlobalTheory_PDivGroup_SemiHom_app_verschiebung
import Theorems.hex_67.hex_f0.Thm_GlobalTheory_PDivGroup_relFrob_naturality
import Theorems.hex_45.hex_9a.Thm_GlobalTheory_PDivGroup_verschiebung_naturality
import Theorems.hex_7a.hex_63.Thm_GlobalTheory_PDivGroup_relFrob_baseChange
import Theorems.hex_2b.hex_1e.Thm_GlobalTheory_PDivGroup_verschiebung_baseChange
import Theorems.hex_09.hex_b2.Thm_GlobalTheory_PDivGroup_rigExtMap_relFrob_comp_rigOfOmega
import Theorems.hex_23.hex_e8.Thm_GlobalTheory_PDivGroup_vecExtMap_verschiebung
import Theorems.hex_08.hex_21.Thm_GlobalTheory_PDivGroup_rigExtMap_relFrob_rig
import Theorems.hex_8c.hex_8a.Thm_GlobalTheory_PDivGroup_ker_rigExtMap_eq_range
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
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
namespace GlobalTheory.PDivGroup
theorem _root_.solution (p : ℕ) [Fact p.Prime] :
    (∀ ⦃R : Type⦄ [CommRing R] (h : (p : R) = 0) (G : PDivGroup p R),
      relFrob h G ≫ verschiebung h G = (p : ℤ_[p]) • 𝟙 G ∧
      verschiebung h G ≫ relFrob h G = (p : ℤ_[p]) • 𝟙 (frobTwist h G) ∧
      (∀ (H : PDivGroup p R) (f : G ⟶ H), (p : ℤ_[p]) • f = 0 → f = 0) ∧
      (∀ v : frobTwist h G ⟶ G, relFrob h G ≫ v = (p : ℤ_[p]) • 𝟙 G → v = verschiebung h G) ∧
      (∀ (H : PDivGroup p R) (f : G ⟶ H), f ≫ relFrob h H = relFrob h G ≫ frobTwistMap h f ∧
        frobTwistMap h f ≫ verschiebung h H = verschiebung h G ≫ f) ∧
      (∀ ⦃S : Type⦄ [CommRing S] (h' : (p : S) = 0) (σ : R →+* S) (G' : PDivGroup p S)
        (s : SemiHom σ G' G) (n : ℕ),
        (∀ x, s.app n ((relFrob h G).app n x) = (relFrob h' G').app n ((s.frobTwist h h').app n x)) ∧
        ∀ a, (s.frobTwist h h').app n ((verschiebung h G).app n a) =
          (verschiebung h' G').app n (s.app n a)) ∧
      (∀ (S : Type) [CommRing S] [Algebra R S] (h' : (p : S) = 0),
        relFrob h' (G.baseChange S) ≫ (frobTwistBaseChange h G h').hom =
          baseChangeMap S (relFrob h G) ∧
        (frobTwistBaseChange h G h').hom ≫ baseChangeMap S (verschiebung h G) =
          verschiebung h' (G.baseChange S)) ∧
      rigExtMap (relFrob h G) ∘ₗ (frobTwist h G).rigOfOmega = 0 ∧
      vecExtMap (verschiebung h G) = 0 ∧
      (∀ (r : R) (x : G.RigExt),
        rigExtMap (relFrob h G) (r • (frobProj h G).rig x) = r • (absFrob h G).rig x)) ∧
    ∀ (k : Type) [Field k] [CharP k p] [PerfectRing k p],
      (∃ (M : PDivGroup p k → ModuleCat.{0} (WittVector p k))
        (map : ∀ G H : PDivGroup p k, (G ⟶ H) →+ (M H →ₗ[WittVector p k] M G))
        (red : ∀ G : PDivGroup p k,
          M G →ₛₗ[(WittVector.constantCoeff : WittVector p k →+* k)] G.RigExt),
        (∀ G : PDivGroup p k, Module.Free (WittVector p k) (M G) ∧
          Module.Finite (WittVector p k) (M G) ∧
          Module.finrank (WittVector p k) (M G) = G.height ∧ Function.Surjective (red G) ∧
          (∀ m, red G m = 0 ↔ ∃ n, m = p • n) ∧ map G G (𝟙 G) = LinearMap.id) ∧
        (∀ (G H K : PDivGroup p k) (f : G ⟶ H) (g : H ⟶ K),
          map G K (f ≫ g) = map G H f ∘ₗ map H K g) ∧
        ∀ (G H : PDivGroup p k) (f : G ⟶ H) (m : M H),
          red G (map G H f m) = PDivGroup.rigExtMap f (red H m)) →
      (∀ (G H : PDivGroup p k) (f : G ⟶ H) (g : H ⟶ G), f ≫ g = (p : ℤ_[p]) • 𝟙 G →
        g ≫ f = (p : ℤ_[p]) • 𝟙 H → LinearMap.ker (rigExtMap f) = LinearMap.range (rigExtMap g)) ∧
      ∀ (h : (p : k) = 0) (G : PDivGroup p k),
        LinearMap.ker (rigExtMap (relFrob h G)) = LinearMap.range (rigExtMap (verschiebung h G)) ∧
        LinearMap.ker (rigExtMap (verschiebung h G)) = LinearMap.range (rigExtMap (relFrob h G)) :=
  ⟨fun _ _ h G => ⟨relFrob_comp_verschiebung h G, verschiebung_comp_relFrob h G,
      fun _ _ => eq_zero_of_prime_smul_eq_zero, fun _ => eq_verschiebung_of_relFrob_comp h,
      fun _ f => ⟨relFrob_naturality h f, verschiebung_naturality h f⟩,
      fun _ _ h' _ _ s n => ⟨s.app_relFrob h h' n, s.app_verschiebung h h' n⟩,
      fun _ _ _ h' => ⟨relFrob_baseChange h G h', verschiebung_baseChange h G h'⟩,
      rigExtMap_relFrob_comp_rigOfOmega h G, vecExtMap_verschiebung h G,
      fun r x => by rw [map_smul, rigExtMap_relFrob_rig]⟩,
    fun _ _ _ _ hW => ⟨fun _ _ _ _ => ker_rigExtMap_eq_range hW, fun h G =>
      ⟨ker_rigExtMap_eq_range hW (relFrob_comp_verschiebung h G) (verschiebung_comp_relFrob h G),
        ker_rigExtMap_eq_range hW (verschiebung_comp_relFrob h G) (relFrob_comp_verschiebung h G)⟩⟩⟩
end GlobalTheory.PDivGroup
