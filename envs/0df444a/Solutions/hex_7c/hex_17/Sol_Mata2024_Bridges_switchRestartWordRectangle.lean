-- Prove2me | solution 1 for Mata2024.Bridges.switchRestartWordRectangle
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:46:32.065551+00:00
-- url     : https://prove2.me/submissions/318dd039-13cc-44a7-a3ac-7a71810b3a23

import Theorems.hex_fc.hex_ce.Thm_Mata2024_Bridges_switchRestartWeightedWords
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (n : ℕ) (u : Fin n → E) (F : ℕ → Set ℝ≥0)
    (hF : ∀ k < n, MeasurableSet (F k)) (A : Set ℝ≥0) (hA : MeasurableSet A) :
    let G (m : ℕ) (ω : Ω) (k : ℕ) := (S.state (m+k+1) ω,S.hold (m+k) ω)
    let B : Set Ω := {ω | S.state 1 ω = j}
    let K : Set (ℕ → E×ℝ≥0) := {z | ∀ k : Fin n, (z k).1 = u k ∧ (z k).2 ∈ F k}
    ((S.Pmap i).restrict B).map (fun ω => (S.hold 0 ω,G 1 ω)) (A ×ˢ K) =
      (((S.Pmap i).restrict B).map (S.hold 0)) A * ((S.Pmap j).map (G 0)) K := by
  classical
  dsimp only
  let G (m : ℕ) (ω : Ω) (k : ℕ) := (S.state (m+k+1) ω,S.hold (m+k) ω)
  let B : Set Ω := {ω | S.state 1 ω = j}
  let K : Set (ℕ → E×ℝ≥0) := {z | ∀ k : Fin n, (z k).1 = u k ∧ (z k).2 ∈ F k}
  let c (k : ℕ) := if h : 0 < k ∧ k-1 < n then u ⟨k-1,h.2⟩ else j
  let ψ (k : ℕ) : ℝ → ℝ≥0∞ :=
    if k < n then (Real.toNNReal ⁻¹' F k).indicator (fun _ => 1) else fun _ => 1
  let w : ℝ≥0 → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hc : c 0 = j := by simp [c]
  have hψ (k : ℕ) : Measurable (ψ k) := by
    by_cases hk : k < n
    · simp only [ψ,if_pos hk]
      exact measurable_const.indicator ((hF k hk).preimage measurable_real_toNNReal)
    · simp [ψ,hk]
  have hw : Measurable w := measurable_const.indicator hA
  have H := Mata2024.Bridges.switchRestartWeightedWords S hS i j c hc ψ hψ w hw n
  let D (m : ℕ) (ω : Ω) := ∏ k ∈ Finset.range n,
    if S.state (m+k+1) ω = c (k+1) then ψ k (S.hold (m+k) ω : ℝ) else 0
  have hD (m : ℕ) (ω : Ω) : D m ω = (G m ⁻¹' K).indicator (fun _ => 1) ω := by
    have Hk (k : ℕ) (hk : k < n) :
        (if S.state (m+k+1) ω = c (k+1) then ψ k (S.hold (m+k) ω : ℝ) else 0) =
          if S.state (m+k+1) ω = u ⟨k,hk⟩ ∧ S.hold (m+k) ω ∈ F k then 1 else 0 := by
      have hh : 0 < k+1 ∧ k+1-1 < n := ⟨Nat.zero_lt_succ _,by simpa using hk⟩
      simp only [c,dif_pos hh,Nat.add_sub_cancel,ψ,if_pos hk,indicator_apply,mem_preimage,Real.toNNReal_coe]
      by_cases hs : S.state (m+k+1) ω = u ⟨k,hk⟩ <;> simp [hs,indicator_apply]
    by_cases hm : G m ω ∈ K
    · rw [indicator_of_mem (show ω ∈ G m ⁻¹' K from hm)]
      apply Finset.prod_eq_one
      intro k hkn
      have hk := Finset.mem_range.mp hkn
      change ∀ l : Fin n, (G m ω l).1 = u l ∧ (G m ω l).2 ∈ F l at hm
      rw [Hk k hk,if_pos (hm ⟨k,hk⟩)]
    · rw [indicator_of_notMem (show ω ∉ G m ⁻¹' K from hm)]
      change ¬ ∀ l : Fin n, (G m ω l).1 = u l ∧ (G m ω l).2 ∈ F l at hm
      have hh := not_forall.mp hm
      obtain ⟨k,hk⟩ := hh
      apply Finset.prod_eq_zero (Finset.mem_range.mpr k.isLt)
      rw [Hk k k.isLt,if_neg hk]
  have hmK : MeasurableSet K := by
    have hm (k : Fin n) : MeasurableSet {z : ℕ → E×ℝ≥0 | (z k).1 = u k ∧ (z k).2 ∈ F k} :=
      ((hS.2.1 {u k}).preimage (measurable_fst.comp (measurable_pi_apply k.val))).inter
      ((hF k k.isLt).preimage (measurable_snd.comp (measurable_pi_apply k.val)))
    exact (MeasurableSet.iInter hm).congr (by ext z; simp [K])
  have hmG (m : ℕ) : Measurable (G m) := measurable_pi_lambda _ (fun k =>
    ((hS.2.2.2.1 (m+k+1)).1).prodMk (hS.2.2.2.1 (m+k)).2)
  have hm0 := (hS.2.2.2.1 0).2
  have hProd (ω : Ω) : w (S.hold 0 ω)*D 1 ω =
      ((fun ω => (S.hold 0 ω,G 1 ω)) ⁻¹' (A ×ˢ K)).indicator (fun _ => 1) ω := by
    rw [hD]
    by_cases h₁ : S.hold 0 ω ∈ A <;> by_cases h₂ : G 1 ω ∈ K <;>
      simp [w,h₁,h₂,indicator_apply]
  have h0 (ω : Ω) : w (S.hold 0 ω) = (S.hold 0 ⁻¹' A).indicator (fun _ => 1) ω := rfl
  change (∫⁻ ω in B,w (S.hold 0 ω)*D 1 ω ∂S.Pmap i) =
    (∫⁻ ω in B,w (S.hold 0 ω) ∂S.Pmap i)*(∫⁻ ω,D 0 ω ∂S.Pmap j) at H
  simp_rw [hProd,h0,hD 0,
    lintegral_indicator ((hA.prod hmK).preimage (hm0.prodMk (hmG 1))),
    lintegral_indicator (hA.preimage hm0),lintegral_indicator (hmK.preimage (hmG 0)),
    lintegral_const,Measure.restrict_apply_univ,one_mul] at H
  rw [Measure.map_apply (hm0.prodMk (hmG 1)) (hA.prod hmK),
    Measure.map_apply hm0 hA,Measure.map_apply (hmG 0) hmK]
  exact H
