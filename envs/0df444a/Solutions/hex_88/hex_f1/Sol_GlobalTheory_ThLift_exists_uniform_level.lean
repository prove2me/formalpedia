-- Prove2me | solution 1 for GlobalTheory.ThLift.exists_uniform_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:15.680145+00:00
-- url     : https://prove2.me/submissions/e0fa9eff-744c-4981-a5da-54d72c1904af

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
import Theorems.hex_77.hex_ba.Thm_GlobalTheory_ThLift_gamma_le_of_dvd
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift
namespace GlobalTheory.ThLift
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (H : Subgroup SL(2, ℤ)) (m D : ℕ), 0 < D →
    ∀ f : X.K, (∀ γ ∈ H, ∃ h : X.K, X.sl (ofSL γ) f = f * h ^ m) →
    ∃ M : ℕ, 0 < M ∧ D ∣ M ∧ (∀ ρ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL ρ) f = f) ∧
      ∀ γ ∈ H, ∃ h : X.K, (∀ ρ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL ρ) h = h) ∧ X.sl (ofSL γ) f = f * h ^ m := by
  intro Ω _ _ ε X H m D hD f hH
  classical
  obtain ⟨M₀, hM₀, hf⟩ := X.level f
  haveI : NeZero M₀ := ⟨hM₀.ne'⟩
  have hfin : (Set.range fun γ : SL(2, ℤ) => X.sl (ofSL γ) f).Finite := by
    refine (Set.finite_range fun q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma M₀ => X.sl (ofSL q.out⁻¹) f).subset ?_
    rintro _ ⟨γ, rfl⟩
    refine ⟨(γ⁻¹ : SL(2, ℤ)), ?_⟩
    obtain ⟨d, hd⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma M₀) γ⁻¹
    simp only [hd, mul_inv_rev, inv_inv, map_mul, X.sl_mul, hf _ (inv_mem d.2)]
  have hex : ∀ t : X.K, ∃ (h : X.K) (L : ℕ), 0 < L ∧ (∀ ρ ∈ CongruenceSubgroup.Gamma L, X.sl (ofSL ρ) h = h) ∧
      ((∃ h', t = f * h' ^ m) → t = f * h ^ m) := by
    intro t
    by_cases ht : ∃ h', t = f * h' ^ m
    · obtain ⟨h, hh⟩ := ht
      obtain ⟨L, hL0, hL⟩ := X.level h
      exact ⟨h, L, hL0, hL, fun _ => hh⟩
    · exact ⟨1, 1, one_pos, fun _ _ => map_one _, fun h => absurd h ht⟩
  choose hh L hL0 hL ht using hex
  refine ⟨D * M₀ * ∏ t ∈ hfin.toFinset, L t, Nat.mul_pos (Nat.mul_pos hD hM₀) (Finset.prod_pos fun t _ => hL0 t),
    (dvd_mul_right _ _).mul_right _, fun ρ hρ => hf ρ (gamma_le_of_dvd ((dvd_mul_left _ _).mul_right _) hρ),
    fun γ hγ => ⟨hh (X.sl (ofSL γ) f), fun ρ hρ => hL _ ρ (gamma_le_of_dvd ?_ hρ), ht _ (hH γ hγ)⟩⟩
  exact (Finset.dvd_prod_of_mem L (hfin.mem_toFinset.2 ⟨γ, rfl⟩)).mul_left _
end GlobalTheory.ThLift
