-- Prove2me | solution 1 for SmallGainISS.OmegaPath.lemma_8_6
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:56:14.091297+00:00
-- url     : https://prove2.me/submissions/22b803b0-8385-45dd-a205-8c051b87d2c6

import Definitions.hex_50.hex_c4.Def_SmallGainISS_OmegaPath_GainOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity


open scoped NNReal
open Filter Topology
namespace SmallGainISS.OmegaPath

/-- Lemma 8.6 (p. 22).
(i) For `D = diag(ρ)`, `ρ ∈ 𝒦∞`, `ρ > id`, there are sequences `ρ₁⁽ᵏ⁾, ρ₂⁽ᵏ⁾ ∈ 𝒦∞`, `ρᵢ⁽ᵏ⁾ > id`,
with `D = D₁⁽ᵏ⁾ ∘ D₂⁽ᵏ⁾` for every `k`, chosen so that `D₂⁽ᵏ⁾(s) < D₂⁽ᵏ⁺¹⁾(s)` for all `0 < s`.
(ii) For `D = diag(id + α)`, `α ∈ 𝒦∞`, there are `α₁, α₂ ∈ 𝒦∞` with
`D = diag(id + α₁) ∘ diag(id + α₂)`. -/
theorem _root_.solution (n : ℕ) :
    (∀ ρ : ℝ≥0 → ℝ≥0, SmallGainISS.Lyapunov.IsKInf ρ → GtId ρ →
      ∃ ρ₁ ρ₂ : ℕ → ℝ≥0 → ℝ≥0,
        (∀ k, SmallGainISS.Lyapunov.IsKInf (ρ₁ k) ∧ SmallGainISS.Lyapunov.IsKInf (ρ₂ k) ∧ GtId (ρ₁ k) ∧ GtId (ρ₂ k) ∧
          (diagOp (n := n) ρ = diagOp (ρ₁ k) ∘ diagOp (ρ₂ k))) ∧
        ∀ k, ∀ s : Fin n → ℝ≥0, SPos s → SmallGainISS.Lyapunov.SLt (diagOp (ρ₂ k) s) (diagOp (ρ₂ (k + 1)) s)) ∧
    (∀ α : ℝ≥0 → ℝ≥0, SmallGainISS.Lyapunov.IsKInf α →
      ∃ α₁ α₂ : ℝ≥0 → ℝ≥0, SmallGainISS.Lyapunov.IsKInf α₁ ∧ SmallGainISS.Lyapunov.IsKInf α₂ ∧
        diagOp (n := n) (fun r => r + α r) =
          diagOp (fun r => r + α₁ r) ∘ diagOp (fun r => r + α₂ r)) := by
  classical
  open SmallGainISS.Lyapunov in
  have surj (f : ℝ≥0 → ℝ≥0) (hc : Continuous f) (hz : f 0 = 0) (hd : ∀ r, r ≤ f r) :
      Function.Surjective f := by
    intro r
    have hr : r ∈ Set.Icc (f 0) (f r) := ⟨by simpa only [hz] using (show 0 ≤ r from zero_le),hd r⟩
    obtain ⟨u,_,hu⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ r from zero_le) hc.continuousOn hr
    exact ⟨u,hu⟩
  have unbounded (f : ℝ≥0 → ℝ≥0) (hf : Function.Surjective f) : ¬ BddAbove (Set.range f) := by
    rintro ⟨M,hM⟩
    obtain ⟨r,hr⟩ := hf (M+1)
    have h := hM ⟨r,hr⟩
    exact (not_le_of_gt (lt_add_of_pos_right M (show (0:ℝ≥0)<1 by norm_num))) h
  have hInv0 (e : ℝ≥0 ≃o ℝ≥0) (hz : e 0 = 0) : e.symm 0 = 0 := by
    simpa only [hz] using e.symm_apply_apply (0:ℝ≥0)
  have hcomp (f : ℝ≥0 → ℝ≥0) (hf : SmallGainISS.Lyapunov.IsKInf f) (e : ℝ≥0 ≃o ℝ≥0)
      (hz : e 0 = 0) : SmallGainISS.Lyapunov.IsKInf (fun r => f (e.symm r)) := by
    obtain ⟨⟨hc,hm,h0⟩,hb⟩ := hf
    refine ⟨⟨hc.comp e.symm.continuous,hm.comp e.symm.strictMono,by simp [hInv0 e hz,h0]⟩,?_⟩
    rintro ⟨M,hM⟩
    refine hb ⟨M,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hM ⟨e x,by simp⟩
  constructor
  · intro ρ hρ hgt
    obtain ⟨⟨hc,hm,hz⟩,hb⟩ := hρ
    let a (k : ℕ) : ℝ≥0 := ((k : ℝ≥0)+1)/((k : ℝ≥0)+2)
    have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
    have hb' (k : ℕ) : a k < 1 := by
      apply NNReal.coe_lt_coe.mp
      simp only [a,NNReal.coe_div,NNReal.coe_add,NNReal.coe_one,NNReal.coe_natCast]
      apply (div_lt_iff₀ (by positivity : 0 < (k:ℝ)+2)).2
      linarith
    have hInc (k : ℕ) : a k < a (k+1) := by
      apply NNReal.coe_lt_coe.mp
      simp only [a,NNReal.coe_div,NNReal.coe_add,NNReal.coe_one,NNReal.coe_natCast,Nat.cast_add,Nat.cast_one]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      change ((k:ℝ)+1)*((k:ℝ)+1+2) < ((k:ℝ)+1+1)*((k:ℝ)+2)
      nlinarith
    let F (k : ℕ) (r : ℝ≥0) := a k * ρ r + (1-a k) * r
    have hFc (k : ℕ) : Continuous (F k) := (continuous_const.mul hc).add (continuous_const.mul continuous_id)
    have hFm (k : ℕ) : StrictMono (F k) := fun x y hxy =>
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hm hxy) (ha k))
        (mul_le_mul_of_nonneg_left hxy.le zero_le)
    have hF0 (k : ℕ) : F k 0 = 0 := by simp [F,hz]
    have hLow (k : ℕ) (r : ℝ≥0) (hr : 0 < r) : r < F k r := by
      have hp : 0 < (a k : ℝ) * ((ρ r : ℝ)-(r:ℝ)) :=
        mul_pos (NNReal.coe_pos.mpr (ha k)) (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hgt r hr)))
      apply NNReal.coe_lt_coe.mp
      simp only [F,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_sub (hb' k).le,NNReal.coe_one]
      linarith only [hp]
    have hHigh (k : ℕ) (r : ℝ≥0) (hr : 0 < r) : F k r < ρ r := by
      have hp : 0 < (1-(a k : ℝ))*((ρ r : ℝ)-(r:ℝ)) :=
        mul_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hb' k))) (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hgt r hr)))
      apply NNReal.coe_lt_coe.mp
      simp only [F,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_sub (hb' k).le,NNReal.coe_one]
      linarith only [hp]
    have hDom (k : ℕ) (r : ℝ≥0) : r ≤ F k r := by
      by_cases hr : r=0
      · simp [hr,hF0]
      · exact (hLow k r (pos_iff_ne_zero.mpr hr)).le
    have hFs (k : ℕ) : Function.Surjective (F k) := surj _ (hFc k) (hF0 k) (hDom k)
    let e (k : ℕ) := (hFm k).orderIsoOfSurjective (F k) (hFs k)
    have e0 (k : ℕ) : e k 0 = 0 := hF0 k
    let R (k : ℕ) (r : ℝ≥0) := ρ ((e k).symm r)
    refine ⟨R,F,?_,?_⟩
    · intro k
      refine ⟨hcomp ρ ⟨⟨hc,hm,hz⟩,hb⟩ (e k) (e0 k),
        ⟨⟨hFc k,hFm k,hF0 k⟩,unbounded _ (hFs k)⟩,?_,hLow k,?_⟩
      · intro r hr
        have hr' : 0 < (e k).symm r := by
          simpa only [hInv0 (e k) (e0 k)] using (e k).symm.strictMono hr
        have hh := hHigh k ((e k).symm r) hr'
        change e k ((e k).symm r) < R k r at hh
        rwa [OrderIso.apply_symm_apply] at hh
      · funext x i
        change ρ (x i) = ρ ((e k).symm (e k (x i)))
        rw [OrderIso.symm_apply_apply]
    · intro k s hs i
      have hp : 0 < ((a (k+1) : ℝ)-(a k:ℝ)) * ((ρ (s i):ℝ)-(s i:ℝ)) :=
        mul_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hInc k))) (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hgt _ (hs i))))
      change F k (s i) < F (k+1) (s i)
      apply NNReal.coe_lt_coe.mp
      simp only [F,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_sub (hb' k).le,
        NNReal.coe_sub (hb' (k+1)).le,NNReal.coe_one]
      linarith only [hp]
  · intro α hα
    obtain ⟨⟨hc,hm,hz⟩,hb⟩ := hα
    let β (r : ℝ≥0) := α r * (1/2)
    have hβc : Continuous β := hc.mul continuous_const
    have hβm : StrictMono β := fun x y h => mul_lt_mul_of_pos_right (hm h) (by norm_num)
    have hβ0 : β 0 = 0 := by simp [β,hz]
    have hβ : SmallGainISS.Lyapunov.IsKInf β := by
      refine ⟨⟨hβc,hβm,hβ0⟩,?_⟩
      rintro ⟨M,hM⟩
      refine hb ⟨M*2,?_⟩
      rintro _ ⟨r,rfl⟩
      have h := hM (show β r ∈ Set.range β from ⟨r,rfl⟩)
      dsimp [β] at h
      exact (mul_inv_le_iff₀ (by norm_num : (0:ℝ≥0)<2)).mp (by simpa [one_div] using h)
    let F (r : ℝ≥0) := r+β r
    have hF0 : F 0=0 := by simp [F,hβ0]
    have hFs : Function.Surjective F :=
      surj F (continuous_id.add hβc) hF0 (fun r => le_add_of_nonneg_right zero_le)
    let e := (strictMono_id.add_monotone hβm.monotone).orderIsoOfSurjective F hFs
    let γ (r : ℝ≥0) := β (e.symm r)
    refine ⟨γ,β,hcomp β hβ e hF0,hβ,?_⟩
    funext x i
    change x i + α (x i) = F (x i) + γ (e (x i))
    have h : γ (e (x i)) = β (x i) := by simp [γ]
    rw [h]
    dsimp [F,β]
    ring


end SmallGainISS.OmegaPath
