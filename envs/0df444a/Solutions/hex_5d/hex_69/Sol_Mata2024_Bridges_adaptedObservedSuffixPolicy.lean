-- Prove2me | solution 1 for Mata2024.Bridges.adaptedObservedSuffixPolicy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:35.028377+00:00
-- url     : https://prove2.me/submissions/c5e25c76-0456-4861-8e81-8b9ffd17e4bb

import Theorems.hex_f7.hex_9d.Thm_Mata2024_Bridges_switchClippedObservation
import Theorems.hex_14.hex_ac.Thm_Mata2024_Bridges_stoppedTimeClippedMeasurability
import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Theorems.hex_b7.hex_a3.Thm_Mata2024_Bridges_strictDyadicUpperWindow
import Theorems.hex_f0.hex_a6.Thm_Mata2024_Bridges_adaptedMAPVersionCongruence
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (V : ℝ≥0×U→ℝ×E) (hV : Measurable V) (Ξ : Ω→U) (hΞ : Measurable Ξ)
    (hShift : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      V (t,Ξ ω) = (S.X (S.hold 0 ω+t) ω-S.X (S.hold 0 ω) ω,S.H (S.hold 0 ω+t) ω))
    (hT : IsStoppingTime (S.Fmap i) (fun ω => (S.hold 0 ω : WithTop ℝ≥0)))
    (K : ℝ≥0→Ω→ℕ) (hK : Adapted (S.Fmap i) K)
    (D : ℝ≥0→Set Ω) (hD : ∀ t, MeasurableSet[S.Fmap i t] (D t))
    (hD' : ∀ᵐ ω ∂S.Pmap i, ∀ t, ω ∈ D t → S.hold 0 ω ≤ t ∧ S.state 1 ω = j)
    (G : (ℕ→(t : ℝ≥0)→(Iic t→ℝ×E)→ℝ)) (hG : ∀ k t, Measurable (G k t)) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    Adapted (S.Fmap i) (fun t ω => if ω ∈ D t then
      limUnder atTop (fun n => G (K t ω) (d n (C n (t-S.hold 0 ω))) (fun s => V (s.val,Ξ ω)))
      else 0) := by
  classical
  dsimp only
  let F := S.Fmap i
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  let A (t : ℝ≥0) (ω : Ω) := if ω ∈ D t then
    limUnder atTop (fun n => G (K t ω) (d n (C n (t-S.hold 0 ω))) (fun s => V (s.val,Ξ ω)))
    else 0
  have hmC := (Mata2024.Bridges.strictDyadicApproximants).1
  have hF : F.IsRightContinuous := (hS.2.2.2.2.2.2.2.2.2.2.2.2 i).2.2.1
  letI : F.IsRightContinuous := hF
  intro t s hs
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_eq_of_neBot_nhdsGT]
  refine MeasurableSpace.measurableSet_iInf.mpr fun u => MeasurableSpace.measurableSet_iInf.mpr fun hu => ?_
  have hut : t < u := hu
  obtain ⟨O,hmO,hO⟩ := Mata2024.Bridges.switchClippedObservation S hS i u
  let T (ω : Ω) := min u (S.hold 0 ω)
  have hmT : Measurable[F u] T :=
    Mata2024.Bridges.stoppedTimeClippedMeasurability F (S.hold 0) hT u
  let W (a : ℝ≥0) (ω : Ω) :=
    ((O (T ω+a,ω)).1-(O (T ω,ω)).1,(O (T ω+a,ω)).2)
  have hmW (a : ℝ≥0) : Measurable[F u] (W a) := by
    letI : MeasurableSpace Ω := F u
    have h₀ := hmO.comp (hmT.prodMk measurable_id)
    have h₁ := hmO.comp ((hmT.add_const a).prodMk measurable_id)
    exact ((measurable_fst.comp h₁).sub (measurable_fst.comp h₀)).prodMk (measurable_snd.comp h₁)
  let A' (ω : Ω) := if ω ∈ D t then
    limUnder atTop (fun n => G (K t ω) (d n (C n (t-T ω))) (fun s => W s.val ω))
    else 0
  have hmA' : Measurable[F u] A' := by
    letI : MeasurableSpace Ω := F u
    have H (n : ℕ) : Measurable (fun ω => G (K t ω) (d n (C n (t-T ω))) (fun s => W s.val ω)) := by
      have hm (p : ℕ×ℕ) : Measurable (fun ω => G p.1 (d n p.2) (fun s => W s.val ω)) :=
        (hG _ _).comp (measurable_pi_lambda _ (fun s => hmW s.val))
      have hJoint : Measurable (fun z : (ℕ×ℕ)×Ω => G z.1.1 (d n z.1.2) (fun s => W s.val z.2)) :=
        measurable_from_prod_countable_right hm
      exact hJoint.comp ((((hK t).mono (F.mono hut.le) le_rfl).prodMk
        ((hmC n).comp (show Measurable[F u] (fun ω => t-T ω) from measurable_const.sub hmT))).prodMk measurable_id)
    exact Measurable.ite (F.mono hut.le _ (hD t))
      (StronglyMeasurable.limUnder (l:=atTop) (fun n => (H n).stronglyMeasurable)).measurable measurable_const
  have hEq : A' =ᵐ[S.Pmap i] A t := by
    filter_upwards [hO,hShift,hD'] with ω ho hsh hdst
    by_cases hw : ω ∈ D t
    · have hTt := (hdst t hw).1
      have ht : T ω = S.hold 0 ω := min_eq_right (hTt.trans hut.le)
      have hd : Tendsto (fun n => (2:ℝ≥0)/(2:ℝ≥0)^n) atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0:ℝ≥0) ≤ (2:ℝ≥0)⁻¹ from bot_le) (by norm_num : (2:ℝ≥0)⁻¹ < 1)
        simpa [div_eq_mul_inv,inv_pow] using h.const_mul (2:ℝ≥0)
      have HH : ∀ᶠ n in atTop, S.hold 0 ω + d n (C n (t-S.hold 0 ω)) ≤ u := by
        filter_upwards [((tendsto_const_nhds.add hd : Tendsto (fun n => t+2/(2:ℝ≥0)^n) atTop (𝓝 (t+0))).eventually_lt_const
          (show t+0 < u by simpa using hut))] with n hn
        have h := add_le_add (le_refl (S.hold 0 ω))
          (Mata2024.Bridges.strictDyadicUpperWindow n (t-S.hold 0 ω))
        rw [← add_assoc,add_tsub_cancel_of_le hTt] at h
        exact h.trans hn.le
      simp only [A,A',if_pos hw,ht]
      unfold limUnder
      congr 1
      apply Filter.map_congr
      filter_upwards [HH] with n hn
      rw [ht]
      congr 1
      funext a
      have ha := (add_le_add (le_refl (S.hold 0 ω)) a.property).trans hn
      change W a.val ω = V (a.val,Ξ ω)
      simp only [W,ht,ho,min_eq_right (hTt.trans hut.le),min_eq_right ha,hsh (hdst t hw).2]
    · simp [A,A',hw]
  -- Transfer from the completed observation sigma-algebra at u.
  have hmIn : Measurable[F u] (A t) := by
    let Hf (v : ℝ≥0) (ω : Ω) := if u ≤ v then A' ω else 0
    let Jf (v : ℝ≥0) (ω : Ω) := if u ≤ v then A t ω else 0
    have hHf : Adapted F Hf := fun v => by
      by_cases h : u≤v
      · simpa only [Hf,if_pos h] using hmA'.mono (F.mono h) le_rfl
      · simpa only [Hf,if_neg h] using (measurable_const : Measurable[F v] (fun _ : Ω => (0:ℝ)))
    have hE (v : ℝ≥0) : Hf v =ᵐ[S.Pmap i] Jf v := by
      by_cases h : u≤v
      · simpa only [Hf,Jf,if_pos h] using hEq
      · simp [Hf,Jf,h]
    simpa only [Jf,if_pos le_rfl] using
      (Mata2024.Bridges.adaptedMAPVersionCongruence S hS i Hf Jf hHf hE) u
  exact hmIn hs
