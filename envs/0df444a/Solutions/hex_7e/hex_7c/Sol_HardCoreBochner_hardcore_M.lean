-- Prove2me | solution 1 for HardCoreBochner.hardcore_M
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:32:02.489288+00:00
-- url     : https://prove2.me/submissions/2d7a91e4-9f27-44f3-88ae-75bb25e3decb

import Definitions.hex_14.hex_bd.Def_mm_coupling
import Definitions.hex_9f.hex_25.Def_HardCoreBochner_IsDownClosedLaw
import Definitions.hex_95.hex_27.Def_HardCoreBochner_Mmat
import Definitions.hex_17.hex_67.Def_HardCoreBochner_avail

section
namespace HardCoreBochner.Dev.HCM

open scoped BigOperators
open HardCoreBochner MarkovMixing

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem hc_empty : IsHardcore G (fun _ => false) := by
  intro v w _ h; simp at h

theorem Z_pos (lam : ℝ) (hlam : 0 < lam) : 0 < ∑ τ : V → Bool, hardcoreWeight G lam τ := by
  have hnn : ∀ τ, 0 ≤ hardcoreWeight G lam τ := by
    intro τ; unfold hardcoreWeight; split_ifs
    · positivity
    · exact le_rfl
  have h1 : hardcoreWeight G lam (fun _ => false) = 1 := by
    unfold hardcoreWeight; rw [if_pos (hc_empty G)]; simp
  calc (0:ℝ) < hardcoreWeight G lam (fun _ => false) := by rw [h1]; norm_num
    _ ≤ _ := Finset.single_le_sum (fun τ _ => hnn τ) (Finset.mem_univ _)

theorem w_pos (lam : ℝ) (hlam : 0 < lam) (σ : V → Bool) (h : IsHardcore G σ) :
    0 < hardcoreWeight G lam σ := by
  unfold hardcoreWeight; rw [if_pos h]; positivity

theorem mu_pos_iff (lam : ℝ) (hlam : 0 < lam) (σ : V → Bool) :
    0 < hardcoreDist G lam σ ↔ IsHardcore G σ := by
  unfold hardcoreDist
  constructor
  · intro h; by_contra hc
    unfold hardcoreWeight at h; rw [if_neg hc] at h; simp at h
  · intro h; exact div_pos (w_pos G lam hlam σ h) (Z_pos G lam hlam)

theorem mu_nonneg (lam : ℝ) (hlam : 0 < lam) (σ : V → Bool) : 0 ≤ hardcoreDist G lam σ := by
  by_cases h : IsHardcore G σ
  · exact ((mu_pos_iff G lam hlam σ).2 h).le
  · unfold hardcoreDist hardcoreWeight; rw [if_neg h]; simp only [zero_div]; exact le_rfl

theorem downClosed (lam : ℝ) (hlam : 0 < lam) : IsDownClosedLaw (hardcoreDist G lam) := by
  refine ⟨mu_nonneg G lam hlam, ?_, ?_⟩
  · unfold hardcoreDist
    rw [← Finset.sum_div]
    exact div_self (Z_pos G lam hlam).ne'
  · intro σ τ hle hpos
    rw [mu_pos_iff G lam hlam] at hpos ⊢
    intro a b hab ⟨ha, hb⟩
    apply hpos a b hab
    have h1 := hle a; have h2 := hle b
    rw [ha] at h1; rw [hb] at h2
    exact ⟨by revert h1; cases σ a <;> simp, by revert h2; cases σ b <;> simp⟩

theorem hc_update_iff (σ : V → Bool) (hσ : IsHardcore G σ) (v : V) (hv : σ v = false) :
    IsHardcore G (Function.update σ v true) ↔ avail G σ v := by
  constructor
  · intro h
    refine ⟨hv, fun w hw => ?_⟩
    by_contra hc
    have hc' : σ w = true := by simpa using hc
    have hwv : w ≠ v := fun e => by subst e; exact G.loopless.irrefl _ hw
    exact h v w hw ⟨by simp, by simp [Function.update_of_ne hwv, hc']⟩
  · rintro ⟨_, hav⟩ a b hab ⟨ha, hb⟩
    by_cases hav' : a = v
    · subst hav'
      have hbv : b ≠ a := fun e => by subst e; exact G.loopless.irrefl _ hab
      rw [Function.update_of_ne hbv] at hb
      have := hav b hab; rw [this] at hb; simp at hb
    · by_cases hbv : b = v
      · subst hbv
        rw [Function.update_of_ne hav'] at ha
        have := hav a hab.symm; rw [this] at ha; simp at ha
      · rw [Function.update_of_ne hav'] at ha; rw [Function.update_of_ne hbv] at hb
        exact hσ a b hab ⟨ha, hb⟩

theorem weight_update (lam : ℝ) (σ : V → Bool) (hσ : IsHardcore G σ) (v : V) (hv : σ v = false)
    (hu : IsHardcore G (Function.update σ v true)) :
    hardcoreWeight G lam (Function.update σ v true) = lam * hardcoreWeight G lam σ := by
  unfold hardcoreWeight
  rw [if_pos hu, if_pos hσ]
  have : (Finset.univ.filter fun w : V => Function.update σ v true w = true) =
      insert v (Finset.univ.filter fun w : V => σ w = true) := by
    ext w; by_cases hw : w = v
    · subst hw; simp
    · simp [Function.update_of_ne hw, hw]
  rw [this, Finset.card_insert_of_notMem (by simp [hv]), pow_succ]; ring

theorem rate_hc (lam : ℝ) (hlam : 0 < lam) (σ : V → Bool) (hσ : IsHardcore G σ) (v : V) :
    rate (hardcoreDist G lam) v σ = if avail G σ v then lam else 0 := by
  unfold rate
  by_cases hav : avail G σ v
  · have hv := hav.1
    have hu := (hc_update_iff G σ hσ v hv).2 hav
    rw [if_pos hav, if_pos ⟨hv, (mu_pos_iff G lam hlam _).2 hu⟩]
    unfold hardcoreDist
    rw [weight_update G lam σ hσ v hv hu]
    have h1 := w_pos G lam hlam σ hσ
    have h2 := Z_pos G lam hlam
    field_simp
  · rw [if_neg hav]
    split_ifs with h
    · exfalso; apply hav
      exact (hc_update_iff G σ hσ v h.1).1 ((mu_pos_iff G lam hlam _).1 h.2)
    · rfl

theorem avail_update (σ : V → Bool) (v u : V) (hv : avail G σ v) :
    avail G (Function.update σ v true) u ↔ (u ≠ v ∧ avail G σ u ∧ ¬ G.Adj u v) := by
  unfold avail
  constructor
  · rintro ⟨h1, h2⟩
    have huv : u ≠ v := fun e => by subst e; simp at h1
    rw [Function.update_of_ne huv] at h1
    refine ⟨huv, ⟨h1, fun w hw => ?_⟩, fun hadj => ?_⟩
    · have hwv : w ≠ v := fun e => by
        subst e; have := h2 w hw; simp at this
      have := h2 w hw; rwa [Function.update_of_ne hwv] at this
    · have := h2 v hadj; simp at this
  · rintro ⟨huv, ⟨h1, h2⟩, h3⟩
    refine ⟨by rw [Function.update_of_ne huv]; exact h1, fun w hw => ?_⟩
    have hwv : w ≠ v := fun e => by subst e; exact h3 hw
    rw [Function.update_of_ne hwv]; exact h2 w hw

end HardCoreBochner.Dev.HCM

namespace HardCoreBochner

open scoped BigOperators

theorem chk_hardcore_M {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) (hlam : 0 < lam) (δ : ℝ) :
    IsDownClosedLaw (MarkovMixing.hardcoreDist G lam) ∧
      (∀ σ, 0 < MarkovMixing.hardcoreDist G lam σ ↔ MarkovMixing.IsHardcore G σ) ∧
      (∀ σ, MarkovMixing.IsHardcore G σ → ∀ v,
        rate (MarkovMixing.hardcoreDist G lam) v σ = if avail G σ v then lam else 0) ∧
      (∀ σ, MarkovMixing.IsHardcore G σ → ∀ u v,
        Mmat (MarkovMixing.hardcoreDist G lam) δ σ u v =
          if avail G σ u ∧ avail G σ v then
            lam * ((1 - δ + lam) * (if u = v then 1 else 0) + lam * G.adjMatrix ℝ u v)
          else 0) := by
  refine ⟨Dev.HCM.downClosed G lam hlam, Dev.HCM.mu_pos_iff G lam hlam,
    fun σ hσ v => Dev.HCM.rate_hc G lam hlam σ hσ v, fun σ hσ u v => ?_⟩
  unfold Mmat
  rw [Dev.HCM.rate_hc G lam hlam σ hσ v]
  by_cases hav : avail G σ v
  · have hu := (Dev.HCM.hc_update_iff G σ hσ v hav.1).2 hav
    rw [Dev.HCM.rate_hc G lam hlam _ hu u, Dev.HCM.rate_hc G lam hlam σ hσ u]
    simp only [if_pos hav, Dev.HCM.avail_update G σ v u hav, SimpleGraph.adjMatrix_apply]
    by_cases huv : u = v
    · subst huv; simp [hav]; ring
    · by_cases hau : avail G σ u
      · by_cases hadj : G.Adj u v
        · simp [huv, hau, hav, hadj]
        · simp [huv, hau, hav, hadj]
      · simp [huv, hau, hav]
  · simp [hav]

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_hardcore_M := @HardCoreBochner.chk_hardcore_M
