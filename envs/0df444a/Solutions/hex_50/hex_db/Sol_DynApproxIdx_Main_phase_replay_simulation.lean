-- Prove2me | solution 1 for DynApproxIdx.Main.phase_replay_simulation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T12:29:28.273648+00:00
-- url     : https://prove2.me/submissions/562bc0e3-c592-4b87-9752-00a9e0a59476
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_04.hex_df.Thm_DynBrooks_adaptive_coin_routing
import Theorems.hex_75.hex_fc.Thm_DynApproxIdx_Main_replay_queue_catches_up
import Theorems.hex_4b.hex_2a.Thm_DynApproxIdx_Main_replay_cost_transfer
import Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
import Theorems.hex_ad.hex_5a.Thm_DynApproxIdx_Main_scheduled_word_ram_replay

open DynApproxIdx.Main DynBrooks MeasureTheory

private theorem lane_law (w h : ℕ) :
    MeasurePreserving (laneWords (w := w) h) (coinMeasure w) (coinMeasure w) := by
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (Nat.pair h i)), ?_⟩
  apply Measure.map_infinitePi_infinitePi_of_inj (f := Nat.pair h)
  intro x y heq
  exact (Nat.pair_eq_pair.mp heq).2

private theorem countable_ops : Countable Op := by
  let code : Op → ℕ × ℕ × List ℕ
    | .ins i x => (0,i,[x])
    | .del i => (1,i,[])
    | .qry κ P => (2,κ.code,P)
  apply Function.Injective.countable (f := code)
  have hkind (a b : QKind) : a.code = b.code ↔ a = b := by
    cases a <;> cases b <;> simp [QKind.code]
  intro x y h
  cases x <;> cases y <;> simp_all [code]

private theorem bank_terminates {c K b : ℝ} {e d k w : ℕ} {R : Program}
    (hk : 1 ≤ k) (hR : RestrictedIndex c e b R K d) :
    ∀ᵐ v ∂(coinMeasure w), lanesFinish R k d w v := by
  let : Countable Op := countable_ops
  change ∀ᵐ v ∂(coinMeasure w), ∀ h s (τ : List Op), _
  refine ae_all_iff.mpr (fun h => ae_all_iff.mpr (fun s => ae_all_iff.mpr (fun τ => ?_)))
  by_cases hτ : RestrictedSeq k s τ
  · by_cases hw : d * Nat.clog 2 (s + maxLen k τ + maxWord τ + 3) ≤ w
    · have hdone := (hR.2 k hk s τ hτ w hw).2.1
      have hlane := (lane_law w h).quasiMeasurePreserving.ae hdone
      filter_upwards [hlane] with v hv
      exact fun _ _ => hv
    · exact Filter.Eventually.of_forall (fun _ _ h => (hw h).elim)
  · exact Filter.Eventually.of_forall (fun _ h => (hτ h).elim)

private def asReplay {k d w i : ℕ} {σ : List Op} (X : ScheduledCopy k σ d w i)
    (decode : (ℕ → BitVec w) → (ℕ → BitVec w)) (h : MeasurePreserving decode (coinMeasure w) (coinMeasure w)) :
    PhaseReplay k σ d w i where
  start := X.start
  pivot := X.pivot
  history := X.history
  schedule := X.schedule
  activeFrom := X.activeFrom
  activeUntil := X.activeUntil
  bits := w
  width := X.width
  tape := laneWords X.tag ∘ decode
  law := (lane_law w X.tag).comp h

private theorem copy_scale {k d w j : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (X : ScheduledCopy k σ d w (j-1)) :
    2 ^ k ≤ prefixSize k σ X.start ∧ prefixSize k σ X.start ≤ 2 * nAt k σ j := by
  have H := phase_history_bounds k hk σ X.history X.start X.pivot (j-1)
    X.schedule X.activeFrom X.activeUntil
  have heq : nAt k σ j = prefixSize k σ (j-1) := by cases j <;> simp [nAt,prefixSize,textAt]
  exact ⟨H.2.1, heq ▸ H.2.2.2⟩

private theorem weaken_bounds {w j : ℕ} {P : Program} {ω : ℕ → BitVec w}
    {inp : List ℕ} {ops : List (List ℕ)} {T S T' S' : ℝ} (hT : T ≤ T') (hS : S ≤ S')
    (h : WithinBounds P ω inp ops j T S) : WithinBounds P ω inp ops j T' S' := by
  obtain ⟨st, hs, ⟨m, hm, ht⟩, hmem⟩ := h
  refine ⟨st, hs, ⟨m, hm, ht.trans hT⟩, ?_⟩
  intro a ha
  obtain ⟨u, hu, hbound⟩ := hmem a ha
  exact ⟨u, hu, hbound.trans hS⟩

theorem solution (c₀ : ℝ) (e₀ : ℕ) (hc₀ : 1 < c₀) :
    ∃ c : ℝ, 1 < c ∧ ∃ e : ℕ, ∀ (b K : ℝ) (d : ℕ) (R : DynBrooks.Program),
      0 < b → RestrictedIndex c₀ e₀ b R K d →
      ∃ (P : DynBrooks.Program) (C : ℝ) (cw : ℕ),
      ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ →
      ∀ w : ℕ, cw * widthReq k σ ≤ w → ∀ j : ℕ, j ≤ σ.length →
      ∃ X Y : PhaseReplay k σ d w (j - 1),
        (∀ (i : ℕ) (κ : QKind) (pat out : List ℕ) (ω : ℕ → BitVec w),
          j = i + 1 → σ[i]? = some (.qry κ pat) →
          opOutput P ω [k] (σ.map Op.words) j = some out →
          ∃ p, X.history[p]? = some (.qry κ pat) ∧ textAt X.history p = textAt σ i ∧
            opOutput R (X.tape ω) [k, prefixSize k σ X.start] (X.history.map Op.words) (p+1) =
              some out) ∧
        (∀ᵐ ω ∂(DynBrooks.coinMeasure w),
          phaseWithin c₀ e₀ K R k (prefixSize k σ X.start) X.history (X.tape ω) →
          phaseWithin c₀ e₀ K R k (prefixSize k σ Y.start) Y.history (Y.tape ω) →
          OpWithin c e C P ω k σ j) := by
  obtain ⟨p, machine⟩ := scheduled_word_ram_replay c₀ e₀ 34 hc₀
    (fun s initial hs hload edits => replay_queue_catches_up s initial hs hload edits)
  refine ⟨4*c₀, by linarith, e₀+p, ?_⟩
  intro b K d R _ hR
  obtain ⟨P, D, cw, hD, hP⟩ := machine K d R hR.1 (by
    intro k hk s τ hτ v hw η i hi state hstart a ha
    have H := (hR.2 k hk s τ hτ v hw).2.2.1 η i hi state hstart a ha
    simpa only [scaleWork, mul_assoc] using H)
  refine ⟨P, 8*D*(2:ℝ)^e₀, cw, ?_⟩
  intro k hk σ hvalid w hw j hj
  obtain ⟨X,Y,f,hfresh,hforward,hrun⟩ := hP k hk σ hvalid w hw j hj
  have hfinish : ∀ᵐ v ∂(coinMeasure w), lanesFinish R k d w v := bank_terminates hk hR
  obtain ⟨_, recover, hunpack⟩ := adaptive_coin_routing w f hfresh
  have hlaw := hunpack (hfinish.mono fun v hv => (hrun v hv).1)
  refine ⟨asReplay X (unpackTape f) hlaw, asReplay Y (unpackTape f) hlaw, ?_, ?_⟩
  · intro i κ pat out ω hji hop hout
    exact hforward i κ pat out (unpackTape f ω) hji hop (by simpa only [recover] using hout)
  · have hphysical := hlaw.quasiMeasurePreserving.ae hfinish
    filter_upwards [hphysical] with ω hdone
    intro hx hy
    have hraw := (hrun (unpackTape f ω) hdone).2 hx hy
    rw [recover] at hraw
    have hb := replay_cost_transfer c₀ hc₀ e₀ p D hD k hk σ j
      (prefixSize k σ X.start) (prefixSize k σ Y.start) (copy_scale hk X) (copy_scale hk Y)
    exact weaken_bounds hb.1 hb.2 hraw
