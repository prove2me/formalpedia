-- Prove2me | solution 1 for GlobalTheory.ThLift.exists_invariant_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:08.521317+00:00
-- url     : https://prove2.me/submissions/c36b9c2f-9ecd-41cf-bb37-48b3fa3cac49

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
import Theorems.hex_70.hex_c3.Thm_GlobalTheory_ThLift_exists_invariant_rep
import Theorems.hex_6f.hex_2e.Thm_GlobalTheory_ThLift_gamma1_inf_le
import Theorems.hex_6c.hex_02.Thm_GlobalTheory_ThLift_gamma_le_gamma1
import Theorems.hex_5e.hex_78.Thm_GlobalTheory_ThLift_mem_Gam_of_mem_gamma1
import Theorems.hex_88.hex_f1.Thm_GlobalTheory_ThLift_exists_uniform_level
import Theorems.hex_ca.hex_7e.Thm_GlobalTheory_ThLift_cls_eq_of_mem_Gam
import Theorems.hex_d9.hex_5d.Thm_GlobalTheory_ThLift_exists_central
import Theorems.hex_04.hex_49.Thm_GlobalTheory_ThLift_rhoH_apply
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_fc.hex_5c.Thm_GlobalTheory_KZ_H3_cls_props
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
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime], l ≠ 2 → ¬ l ∣ N → 1 ≤ N → ∀ (n w : ℕ), Odd w → ∀ b : X.Fn l, b ∈ X.B N l w → ∃ f : X.Kˣ, Inv X (CongruenceSubgroup.Gamma1 (N * l ^ n)) (f : X.K) ∧ AdicCompletion.eval (idl l) (X.Kl l) n (b ![1, 0]) = X.cls l n f ∧ (∀ δ ∈ CongruenceSubgroup.Gamma1 N, -δ ∈ CongruenceSubgroup.Gamma (l ^ n) → ∃ g : X.K, Inv X (CongruenceSubgroup.Gamma1 (N * l ^ n)) g ∧ (f : X.K) * X.sl (ofSL δ) f = g ^ (l ^ n)) := by
  intro Ω _ _ _ ε X N l _ hl2 hlN hN n w hw b hb
  have P := fun n => GlobalTheory.KZ.H3.cls_props Ω ε X l n
  obtain ⟨f₀, hf₀⟩ := (P n).1 (AdicCompletion.eval (idl l) (X.Kl l) n (b ![1, 0]))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun γ _ => by simp, ?_, fun δ _ _ => ⟨1, fun γ _ => by simp, by simp⟩⟩
    rw [← hf₀, (P 0).2.1]
    exact ⟨f₀, by simp⟩
  have hlp : l.Prime := Fact.out
  set m := l ^ n with hm
  have hmodd : Odd m := (hlp.odd_of_ne_two hl2).pow
  set Γ' := CongruenceSubgroup.Gamma1 (N * l ^ n) with hΓ'
  have hσ1 : ∀ γ ∈ Γ', ∃ h : X.K, X.sl (ofSL γ) (f₀ : X.K) = f₀ * h ^ m := by
    intro γ hγ
    obtain ⟨hg, h0, h1⟩ := mem_Gam_of_mem_gamma1 N l n hn γ hγ
    have e := cls_eq_of_mem_Gam Ω ε X N l w n b hb f₀ hf₀.symm γ hg 1 (by rw [h0]; simp) h1 f₀ (by rw [one_pow, one_smul])
    obtain ⟨g, hg⟩ := ((P n).2.1 _ _).1 e.symm
    exact ⟨g, by simpa using congrArg Units.val hg⟩
  obtain ⟨M, hM0, hDM, hfM, hhM⟩ :=
    exists_uniform_level Ω ε X Γ' m (N * l ^ n) (Nat.mul_pos hN (pow_pos hlp.pos n)) f₀ hσ1
  obtain ⟨z, hz1, hz0, hzl, hz00, hz10, hzc⟩ := exists_central N l n M hlp hlN hn hM0 hDM
  have hkz : ∀ f : X.Kˣ, AdicCompletion.eval (idl l) (X.Kl l) n (b ![1, 0]) = X.cls l n f →
      ∃ k : X.K, X.sl (ofSL z) (f : X.K) * f = k ^ m := by
    intro f hf
    have e := cls_eq_of_mem_Gam Ω ε X N l w n b hb f hf z ⟨hz1, hz0⟩ (-1) (by rw [hz00]; simp) hz10 f⁻¹ (by
      rw [hw.neg_one_pow, neg_one_smul, eq_neg_iff_add_eq_zero, ← (P n).2.2.1, inv_mul_cancel, (P n).2.2.2.1])
    obtain ⟨g, hg⟩ := ((P n).2.1 _ _).1 e
    rw [map_inv, eq_inv_mul_iff_mul_eq] at hg
    exact ⟨g, by simpa using congrArg Units.val hg⟩
  have hΓM : CongruenceSubgroup.Gamma M ≤ Γ' := gamma_le_gamma1 _ _ hDM
  have hzn : ∀ γ ∈ Γ', z * γ * z⁻¹ ∈ Γ' := by
    intro γ hγ
    have e : z * γ * z⁻¹ = (z * γ * z⁻¹ * γ⁻¹) * γ := by group
    rw [e]; exact Γ'.mul_mem (hΓM (hzc γ)) hγ
  haveI : NeZero M := ⟨hM0.ne'⟩

  have hfix : ∀ x : X.K, (∀ δ ∈ (CongruenceSubgroup.Gamma M).subgroupOf Γ', rhoH X Γ' δ x = x) →
      ∀ ρ' ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL ρ') x = x := by
    intro x hx ρ' hρ'
    have := hx ⟨ρ'⁻¹, hΓM (inv_mem hρ')⟩ (by simpa [Subgroup.mem_subgroupOf] using inv_mem hρ')
    simpa [rhoH_apply] using this
  obtain ⟨k₀, hk₀⟩ := hkz f₀ hf₀.symm
  obtain ⟨M₂, hM₂, hk₂⟩ := X.level k₀
  haveI : NeZero M₂ := ⟨hM₂.ne'⟩
  obtain ⟨u, hu0, hu⟩ := exists_invariant_rep Ω X.K Γ' (rhoH X Γ') ((CongruenceSubgroup.Gamma M).subgroupOf Γ') (X.sl (ofSL z)) m hmodd
    (f₀ : X.K) f₀.ne_zero
    (fun δ hδ => by rw [rhoH_apply]; exact hfM _ (inv_mem (Subgroup.mem_subgroupOf.1 hδ)))
    (fun γ => by
      obtain ⟨h, hh1, hh2⟩ := hhM _ (inv_mem γ.2)
      exact ⟨h, fun δ hδ => by rw [rhoH_apply]; exact hh1 _ (inv_mem (Subgroup.mem_subgroupOf.1 hδ)),
        by rw [rhoH_apply]; exact hh2⟩)
    (fun x hx γ => by
      have hx' := hfix x hx
      rw [rhoH_apply, rhoH_apply, ← X.sl_mul (ofSL _) (ofSL z), ← X.sl_mul (ofSL z) (ofSL _), ← map_mul, ← map_mul]
      have e : z * (γ : SL(2, ℤ))⁻¹ = (z * (γ : SL(2, ℤ))⁻¹ * z⁻¹ * (γ : SL(2, ℤ))⁻¹⁻¹) * ((γ : SL(2, ℤ))⁻¹ * z) := by
        group
      rw [e, map_mul ofSL (z * (γ : SL(2, ℤ))⁻¹ * z⁻¹ * (γ : SL(2, ℤ))⁻¹⁻¹), X.sl_mul, hx' _ (hzc _)])
    k₀ hk₀ ((CongruenceSubgroup.Gamma M₂).subgroupOf Γ')
    (fun δ hδ => by rw [rhoH_apply]; exact hk₂ _ (inv_mem (Subgroup.mem_subgroupOf.1 hδ)))

  set U : X.Kˣ := Units.mk0 u hu0 with hU
  set F : X.Kˣ := f₀ * U ^ m with hF
  have hFinv : ∀ γ ∈ Γ', X.sl (ofSL γ) (F : X.K) = F := by
    intro γ hγ
    have := hu ⟨γ⁻¹, inv_mem hγ⟩
    rw [rhoH_apply] at this
    simpa [hF, hU] using this
  have hFcls : X.cls l n F = X.cls l n f₀ := ((P n).2.1 _ _).2 ⟨U, rfl⟩
  have hF' : AdicCompletion.eval (idl l) (X.Kl l) n (b ![1, 0]) = X.cls l n F := by rw [hFcls]; exact hf₀.symm
  obtain ⟨k, hk⟩ := hkz F hF'
  set sF := X.sl (ofSL z) (F : X.K) with hsF
  have hF0 : (F : X.K) ≠ 0 := F.ne_zero
  have hsF0 : sF ≠ 0 := by rw [hsF]; exact (map_ne_zero _).2 hF0
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hlp.ne_zero)] at hk
    exact mul_ne_zero hsF0 hF0 hk
  obtain ⟨e, he⟩ := hmodd
  set Kk : X.Kˣ := Units.mk0 k hk0 with hKk
  set F2 : X.Kˣ := F * (F * Kk⁻¹ ^ (e + 1)) ^ m with hF2
  have hF2eq : (F2 : X.K) = ((F : X.K) / sF) ^ (e + 1) := by
    have hs : sF = k ^ m / F := eq_div_of_mul_eq hF0 hk
    rw [hs, hF2]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hKk, Units.val_mk0]
    rw [he]
    field_simp
    ring
  have hsFinv : ∀ γ ∈ Γ', X.sl (ofSL γ) sF = sF := by
    intro γ hγ
    rw [hsF, ← X.sl_mul, ← map_mul]
    have e1 : z * γ = (z * γ * z⁻¹) * z := by group
    rw [e1, map_mul ofSL (z * γ * z⁻¹), X.sl_mul, hFinv _ (hzn γ hγ)]
  refine ⟨F2, fun γ hγ => ?_, by rw [hF'] ; exact ((P n).2.1 _ _).2 ⟨_, rfl⟩ |>.symm, ?_⟩
  · rw [hF2eq, map_pow, map_div₀, hFinv γ hγ, hsFinv γ hγ]
  · intro δ hδ hδl
    have hcop : Nat.Coprime N (l ^ n) := (((Nat.Prime.coprime_iff_not_dvd hlp).2 hlN).symm).pow_right n
    have m1 : z⁻¹ * δ ∈ Γ' := gamma1_inf_le N (l ^ n) hcop (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hz1) hδ, by
      have e1 : z⁻¹ * δ = (-z)⁻¹ * (-δ) := by
        rw [eq_inv_mul_iff_mul_eq, neg_mul, mul_inv_cancel_left]
      rw [e1]; exact mul_mem (inv_mem hzl) hδl⟩)
    have m2 : z * δ ∈ Γ' := gamma1_inf_le N (l ^ n) hcop (Subgroup.mem_inf.2 ⟨mul_mem hz1 hδ, by
      rw [← neg_mul_neg]; exact mul_mem hzl hδl⟩)
    have a1 : X.sl (ofSL δ) (F : X.K) = sF := by
      rw [← hsFinv _ m1, hsF, ← X.sl_mul, ← map_mul, mul_inv_cancel_left]
    have a2 : X.sl (ofSL δ) sF = F := by
      rw [hsF, ← X.sl_mul, ← map_mul, hFinv _ m2]
    refine ⟨1, fun γ _ => map_one _, ?_⟩
    rw [hF2eq, map_pow, map_div₀, a1, a2, ← mul_pow, div_mul_div_cancel₀ hsF0, div_self hF0, one_pow, one_pow]
end GlobalTheory.ThLift
