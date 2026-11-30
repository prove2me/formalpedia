-- Prove2me | solution 1 for GlobalTheory.CycRoots.exists_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:49.978769+00:00
-- url     : https://prove2.me/submissions/3b69ea57-7a61-4fe8-8152-9c7df68f52df

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCosetRepresentativesOfFiniteSubgroupPadicIStatement
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeVal
import Theorems.hex_cb.hex_f9.Thm_GlobalTheory_CycRoots_exists_ev
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_CycRoots_ev_C
import Theorems.hex_b9.hex_99.Thm_GlobalTheory_CycRoots_ev_unique
import Theorems.hex_0d.hex_13.Thm_GlobalTheory_CycRoots_prod_dvd
import Theorems.hex_a1.hex_9f.Thm_GlobalTheory_CycRoots_isUnit_quot
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_CycRoots_lvl_eq_prod
import Theorems.hex_20.hex_42.Thm_GlobalTheory_CycRoots_coprime_val
import Theorems.hex_5c.hex_8f.Thm_GlobalTheory_CycRoots_assoc_val
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_CycRoots_assoc_l
import Theorems.hex_4c.hex_1e.Thm_GlobalTheory_CycRoots_ev_act_X
import Theorems.hex_8d.hex_0d.Thm_GlobalTheory_CycRoots_assoc_sub
import Theorems.hex_64.hex_af.Thm_GlobalTheory_T_exists_coset_reps_finite_subgroup_padicInt_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.CycFr IsLocalRing
open GlobalTheory GlobalTheory.CycRoots
namespace GlobalTheory.CycRoots
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero O] [Algebra ℤ_[l] O] (Δ : Subgroup ℤ_[l]ˣ) [Finite Δ] (ξ : O⟦X⟧), l ≠ 2 → ¬ IsUnit (l : O) → (∃ ζ : O, IsPrimitiveRoot ζ l) → Associated ξ (X ^ Nat.card Δ) → (∀ δ ∈ Δ, act O (δ : ℤ_[l]) ξ = ξ) → ∃ (e : ℕ) (ϖ : Fin e → O), e * Nat.card Δ = l - 1 ∧ (∀ τ, Associated (ϖ τ ^ e) (l : O)) ∧ (∀ τ τ', τ ≠ τ' → Associated (ϖ τ - ϖ τ') (ϖ τ)) ∧ Associated (∏ τ, (ξ - C (ϖ τ))) (lvl l O 0) ∧ ∀ τ, ∃ (ζ : O) (w : O⟦X⟧), IsPrimitiveRoot ζ l ∧ ξ - C (ϖ τ) = (X - C (ζ - 1)) * w ∧ ¬ (X - C (ζ - 1)) ∣ w := by
  intro l _ O _ _ _ _ _ _ Δ _ ξ hl2 hl ⟨ζ, hζ⟩ hξ hinv
  classical
  haveI := Fintype.ofFinite Δ
  obtain ⟨e, a, hes, ha, hpow, hbij⟩ := GlobalTheory.T.exists_coset_reps_finite_subgroup_padicInt_units Δ hl2
  have hm : ζ - 1 ∈ maximalIdeal O := fun h => hl ((assoc_l ζ hζ).isUnit (h.pow _))
  have hz : ∀ b : ZMod l, ζ ^ b.val - 1 ∈ maximalIdeal O := fun b =>
    Ideal.mem_of_dvd _ (by simpa using sub_dvd_pow_sub_pow ζ 1 b.val) hm
  choose ev hevX hev using fun b : ZMod l => exists_ev (maximalIdeal O) _ (hz b)
  have hinj : Function.Injective fun b : ZMod l => ζ ^ b.val - 1 := fun b b' h =>
    ZMod.val_injective l (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (sub_left_inj.1 h))
  have ha0 : ∀ τ, (a τ : ZMod l) ≠ 0 := fun τ h => ha τ ((ZMod.natCast_eq_zero_iff _ _).1 h)
  let pt : Fin e × Δ → ZMod l := fun p => (a p.1 : ZMod l) * PadicInt.toZMod ((p.2 : ℤ_[l]ˣ) : ℤ_[l])
  have pt0 : ∀ p, pt p ≠ 0 := fun p =>
    mul_ne_zero (ha0 _) ((Units.isUnit _).map PadicInt.toZMod).ne_zero
  have ptinj : Function.Injective pt := fun p p' h => (hbij _ (pt0 p)).unique rfl h
  obtain ⟨w, hw, hξw⟩ : ∃ w : O⟦X⟧, IsUnit w ∧ ξ = X ^ Nat.card Δ * w := by
    obtain ⟨u, hu⟩ := hξ.symm
    exact ⟨u, u.isUnit, hu.symm⟩
  have hval : ∀ τ (δ : Δ), ev (pt (τ, δ)) ξ = ev (a τ) ξ := by
    intro τ δ
    rw [← ev_unique ((ev (a τ)).comp (act O ((δ : ℤ_[l]ˣ) : ℤ_[l]))) _ _
      (ev_act_X ζ hζ.pow_eq_one _ _ (hevX _) _) (hev (pt (τ, δ))) ξ, AlgHom.comp_apply,
      hinv _ δ.2]
  have hϖ : ∀ τ, Associated (ev (a τ) ξ) ((ζ - 1) ^ Nat.card Δ) := by
    intro τ
    rw [hξw, map_mul, map_pow, hevX]
    exact (associated_mul_isUnit_left_iff (hw.map _)).2 (assoc_val ζ hζ _ (ha0 τ)).symm.pow_pow
  have hfac : ∀ τ, ∃ q, IsUnit q ∧
      ξ - C (ev (a τ) ξ) = (∏ δ : Δ, (X - C (ζ ^ (pt (τ, δ)).val - 1))) * q := by
    intro τ
    obtain ⟨q, hq⟩ := prod_dvd (fun δ : Δ => ζ ^ (pt (τ, δ)).val - 1) (fun δ => ev (pt (τ, δ)))
      (fun δ => hevX _) (fun δ => hev _)
      (fun δ δ' h => (Prod.ext_iff.1 (ptinj (hinj h))).2) Finset.univ (ξ - C (ev (a τ) ξ))
      (fun δ _ => by rw [map_sub, ev_C, hval, sub_self])
    refine ⟨q, isUnit_quot _ (fun δ => hz _) ξ q _ ?_ (by rwa [← Nat.card_eq_fintype_card]) hq, hq⟩
    exact Ideal.mem_of_dvd _ ((dvd_pow_self _ Nat.card_pos.ne').trans (hϖ τ).symm.dvd) hm
  choose q hqu hq using hfac
  refine ⟨e, fun τ => ev (a τ) ξ, hes, fun τ => ?_, fun τ τ' h => ?_, ?_, fun τ => ?_⟩
  · refine (hϖ τ).pow_pow.trans ?_
    rw [← pow_mul, mul_comm, hes]
    exact assoc_l ζ hζ
  · refine Associated.trans ?_ (hϖ τ).symm
    rw [hξw]
    exact assoc_sub hl ζ hm _ w hw _ _ (hpow τ τ' h) _ _ (hevX _) (hevX _)
  · simp only [hq]
    rw [Finset.prod_mul_distrib, ← Fintype.prod_prod_type
      (fun p : Fin e × Δ => (X - C (ζ ^ (pt p).val - 1) : O⟦X⟧)), lvl_eq_prod ζ hζ]
    refine (associated_mul_isUnit_left_iff (IsUnit.prod_univ_iff.2 hqu)).2 (Associated.of_eq ?_)
    refine Finset.prod_bij (fun p _ => pt p) (fun p _ => by simpa using pt0 p)
      (fun p _ p' _ h => ptinj h) (fun b hb => ?_) (fun _ _ => rfl)
    obtain ⟨p, hp, -⟩ := hbij b (Finset.ne_of_mem_erase hb)
    exact ⟨p, Finset.mem_univ _, hp.symm⟩
  · refine ⟨ζ ^ (pt (τ, 1)).val,
      (∏ δ ∈ Finset.univ.erase 1, (X - C (ζ ^ (pt (τ, δ)).val - 1))) * q τ,
      hζ.pow_of_coprime _ (coprime_val _ (pt0 _)), ?_, fun h => ?_⟩
    · rw [hq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : Δ)), mul_assoc]
    · have h1 := map_dvd (ev (pt (τ, 1))) h
      rw [map_sub, hevX, ev_C, sub_self, zero_dvd_iff, map_mul, map_prod] at h1
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun δ hδ => ?_) ((hqu τ).map _).ne_zero h1
      rw [map_sub, hevX, ev_C, sub_ne_zero]
      exact fun h2 => Finset.ne_of_mem_erase hδ (Prod.ext_iff.1 (ptinj (hinj h2))).2.symm
end GlobalTheory.CycRoots
