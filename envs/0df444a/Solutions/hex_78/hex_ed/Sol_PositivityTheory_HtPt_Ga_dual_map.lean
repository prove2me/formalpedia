-- Prove2me | solution 1 for PositivityTheory.HtPt.Ga.dual_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:36:46.846744+00:00
-- url     : https://prove2.me/submissions/b2dafa58-4ccc-484c-b503-6792cb31dc90

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_9b.hex_25.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaSurj
import Definitions.hex_ac.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DualUnique
import Theorems.hex_40.hex_57.Thm_PositivityTheory_HtPt_Ga_dual_exists
import Theorems.hex_8a.hex_8b.Thm_PositivityTheory_HtPt_Ga_dual_unique
import Theorems.hex_04.hex_56.Thm_PositivityTheory_HtPt_Ga_dual_split
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_af.hex_1f.Thm_P2M_PositivityTheory_HtPt_Ga_h_mem_om__8f02510cf154
import Theorems.hex_8d.hex_a4.Thm_PositivityTheory_HtPt_Ga_gram_unit
import Theorems.hex_20.hex_c8.Thm_PositivityTheory_HtPt_Ga_proj_mem_omHT
import Theorems.hex_50.hex_37.Thm_PositivityTheory_HtPt_Ga_q_surj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ga
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
namespace PositivityTheory.HtPt.Ga
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [Field K] [Algebra A K] [CharZero K] (hAK : Function.Injective (algebraMap A K)) (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω) (κ : A) (σ : E →+* K) (d : A) (m : ℕ), (∀ (σ : E →+* K) (a : 𝓞 E), σ (a : E) ∈ (algebraMap A K).range) → GeneratesDiff σ d → κ * (p : A) ^ m ∣ (p : A) ^ R → (∀ x ∈ D.om, κ • x ∈ D.om') → Module.Projective A (D.omHT (σ.comp c.toRingHom)) → (∃ (i : Module.Dual A (D.omHT (σ.comp c.toRingHom)) →ₗ[A] (Fin N → A)), D.IsDualMap σ d m i) ∧ (∀ i i', D.IsDualMap σ d m i → D.IsDualMap σ d m i' → ∀ w, ∃ x : Fin N → A, i w = i' w + ((p : A) ^ m) • x) ∧ ∀ i, D.IsDualMap σ d m i → ∃ r : (Fin N → A) →ₗ[A] Module.Dual A (D.omHT (σ.comp c.toRingHom)), ∀ w, ∃ w', r (i w) = w + ((p : A) ^ m) • w' := by
  intro A K _ _ _ _ hAK E _ _ c hc p R N _ Ω _ _ _ _ D κ σ d m hσ hd hκ hom hproj
  obtain ⟨G, H, Z, Z', hG, hGH, hHG⟩ := gram_unit A K hAK E c hc p R N Ω D σ d (hσ σ) hd
  obtain ⟨-, -, hsurj⟩ := q_surj A K hAK E c hc p R N Ω D κ (σ.comp c.toRingHom) m (hσ _) hκ hom
  obtain ⟨t, ht⟩ := hκ
  have hR : ∀ Y : Matrix (Fin N) (Fin N) A, ((p : A) ^ R) • Y = ((p : A) ^ m) • (κ * t) • Y := by
    intro Y
    rw [ht, smul_smul]
    congr 1
    ring
  rw [hR] at hGH hHG
  let y : Fin N → D.omHT (σ.comp c.toRingHom) := fun j =>
    ⟨_, proj_mem_omHT D (σ.comp c.toRingHom) (h_mem_om' D (Pi.single j 1))⟩
  have key : ∀ i, D.IsDualMap σ d m i ↔
      ∀ w j, ∃ z, ∑ l, i w l * G l j = w (y j) + (p : A) ^ m * z := by
    intro i
    constructor
    · intro h w j
      obtain ⟨z, hz⟩ := h w j (y j) rfl
      refine ⟨z, hAK ?_⟩
      rw [← hz, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hG]
    · intro h w j y' hy'
      obtain rfl : y' = y j := Subtype.ext hy'
      obtain ⟨z, hz⟩ := h w j
      refine ⟨z, ?_⟩
      rw [← hz, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hG]
  simp only [key]
  refine ⟨dual_exists y _ G H _ hHG, fun i i' hi hi' w =>
    dual_unique _ G H _ hGH _ _ (fun j => w (y j)) (hi w) (hi' w), fun i hi =>
    dual_split y _ G (fun x => ?_) i hi⟩
  obtain ⟨a, x', hx', e⟩ := hsurj x x.2
  refine ⟨a, ⟨x', hx'⟩, Subtype.ext ?_⟩
  rw [e, Submodule.coe_add, Submodule.coe_sum]
  rfl
end PositivityTheory.HtPt.Ga
