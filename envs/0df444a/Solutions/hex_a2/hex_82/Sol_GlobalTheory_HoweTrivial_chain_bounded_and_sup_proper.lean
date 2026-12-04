-- Prove2me | solution 1 for GlobalTheory.HoweTrivial.chain_bounded_and_sup_proper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T19:05:09.139375+00:00
-- url     : https://prove2.me/submissions/7e1c675e-e79a-4eb5-beac-f7d770739853

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_49.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainBoundedAndSupProper
import Theorems.hex_81.hex_1e.Thm_GlobalTheory_HoweTrivial_chain_bound_of_finiteLength
import Theorems.hex_0f.hex_2d.Thm_GlobalTheory_HoweTrivial_sup_ne_top
import Theorems.hex_c4.hex_dc.Thm_GlobalTheory_HoweTrivial_trivial_irreducible
import Theorems.hex_51.hex_59.Thm_GlobalTheory_HoweTrivial_trivial_admissible
import Theorems.hex_57.hex_6e.Thm_GlobalTheory_HoweTrivial_mem_image_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweTrivial
namespace GlobalTheory.HoweTrivial
theorem _root_.solution :
    ∀ {Y G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    (om : G × H →* Module.End ℂ (Y → ℂ)), GlobalTheory.Published.HoweDualityFor om → (∀ x, ∀ φ ∈ SB Y, om x φ ∈ SB Y) →
    (∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ (Y → ℂ)), StrictMono N →
      (∀ i, Submodule.span ℂ {z | ∃ g, ∃ φ ∈ SB Y, z = om (g, 1) φ - φ} ≤ N i ∧ N i ≤ SB Y ∧
        ∀ h, ∀ φ ∈ N i, om (1, h) φ ∈ N i) → m ≤ L) ∧
    ∀ N N' : Submodule ℂ (Y → ℂ),
      (Submodule.span ℂ {z | ∃ g, ∃ φ ∈ SB Y, z = om (g, 1) φ - φ} ≤ N ∧ N ≤ SB Y ∧ ∀ h, ∀ φ ∈ N, om (1, h) φ ∈ N) →
      (Submodule.span ℂ {z | ∃ g, ∃ φ ∈ SB Y, z = om (g, 1) φ - φ} ≤ N' ∧ N' ≤ SB Y ∧ ∀ h, ∀ φ ∈ N', om (1, h) φ ∈ N') →
      N ≠ SB Y → N' ≠ SB Y → N ⊔ N' ≠ SB Y := by
  intro Y G H _ _ _ _ _ om hH hom
  obtain ⟨⟨T, _, _, Θ, p, hp, -, hfl, hco⟩, -⟩ :=
    hH ℂ (Representation.trivial ℂ G ℂ) (trivial_irreducible G) (trivial_admissible G)
  constructor
  · obtain ⟨L, hL⟩ := chain_bound_of_finiteLength hfl
    refine ⟨L, fun m N hN hs => hL m (fun i => Subrepresentation.subrepresentationSubmoduleOrderIso
      (image om hom hp.1 (N i) (hs i).2.2)) fun i j hij => ?_⟩
    refine (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := Θ)).strictMono ?_
    have hlt := hN hij
    refine lt_of_le_of_ne ?_ fun e => hlt.not_ge fun φ hφ => ?_
    · exact Submodule.map_mono (Submodule.comap_mono hlt.le)
    · have h1 := (mem_image_iff om hom hp (N j) (hs j).1 (hs j).2.2 ⟨φ, (hs j).2.1 hφ⟩).2 hφ
      rw [← e] at h1
      exact (mem_image_iff om hom hp (N i) (hs i).1 (hs i).2.2 _).1 h1
  · have key : ∀ (N : Submodule ℂ (Y → ℂ))
        (hs : Submodule.span ℂ {z | ∃ g, ∃ φ ∈ SB Y, z = om (g, 1) φ - φ} ≤ N ∧ N ≤ SB Y ∧
          ∀ h, ∀ φ ∈ N, om (1, h) φ ∈ N), N ≠ SB Y → image om hom hp.1 N hs.2.2 ≠ ⊤ := by
      intro N hs hne e
      refine hne (le_antisymm hs.2.1 fun φ hφ => ?_)
      refine (mem_image_iff om hom hp N hs.1 hs.2.2 ⟨φ, hφ⟩).1 ?_
      rw [e]
      exact Submodule.mem_top
    intro N N' hs hs' hne hne' e
    refine sup_ne_top Θ hfl hco _ _ (key N hs hne) (key N' hs' hne') ?_
    refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun t _ => ?_)
    obtain ⟨φ, hφ⟩ := hp.2.1 ((TensorProduct.lid ℂ T).symm t)
    have hm : (φ : Y → ℂ) ∈ N ⊔ N' := by rw [e]; exact φ.2
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hm
    have e1 : φ = (⟨a, hs.2.1 ha⟩ : SB Y) + ⟨b, hs'.2.1 hb⟩ := Subtype.ext hab.symm
    have e2 : t = TensorProduct.lid ℂ T (p ⟨a, hs.2.1 ha⟩) + TensorProduct.lid ℂ T (p ⟨b, hs'.2.1 hb⟩) := by
      rw [← map_add, ← map_add, ← e1, hφ, LinearEquiv.apply_symm_apply]
    rw [e2]
    exact Submodule.add_mem_sup ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
end GlobalTheory.HoweTrivial
