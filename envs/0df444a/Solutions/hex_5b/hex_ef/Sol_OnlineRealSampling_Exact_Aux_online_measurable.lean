-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.online_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:20:50.344606+00:00
-- url     : https://prove2.me/submissions/2f9d34d0-ef56-4f0e-89ef-ce7d5f8f6216

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.F3

section Good

variable {X : Type} [MeasurableSpace X]

/-- `f` can be substituted into any family that is measurable in the first argument. -/
def Good {γ : Type} (f : X → γ) : Prop :=
  ∀ (β : Type) [MeasurableSpace β] (g : X → γ → β), (∀ c, Measurable (fun x => g x c)) →
    Measurable (fun x => g x (f x))

theorem good_const {γ : Type} (c : γ) : Good (X := X) (fun _ => c) := by
  intro β _ g hg; exact hg c

theorem good_comp {γ δ : Type} {f : X → γ} (hf : Good f) {h : X → γ → δ}
    (hh : ∀ c, Good (fun x => h x c)) : Good (fun x => h x (f x)) := by
  intro β _ g hg
  exact hf β (fun x c => g x (h x c)) (fun c => hh c β g hg)

theorem good_map {γ δ : Type} {f : X → γ} (hf : Good f) (F : γ → δ) :
    Good (fun x => F (f x)) :=
  good_comp (h := fun _ c => F c) hf (fun c => good_const (F c))

theorem good_pair {γ δ : Type} {f : X → γ} {f' : X → δ} (hf : Good f) (hf' : Good f') :
    Good (fun x => (f x, f' x)) :=
  good_comp (h := fun x c => (c, f' x)) hf (fun c => good_map hf' (fun d => (c, d)))

theorem Good.meas {γ β : Type} [MeasurableSpace β] {f : X → γ} (hf : Good f) (F : γ → β) :
    Measurable (fun x => F (f x)) := hf β (fun _ c => F c) (fun _ => measurable_const)

theorem good_of_measurable {γ : Type} [MeasurableSpace γ] [Countable γ]
    [MeasurableSingletonClass γ] {f : X → γ} (hf : Measurable f) : Good f := by
  intro β _ g hg S hS
  have : (fun x => g x (f x)) ⁻¹' S = ⋃ c, f ⁻¹' {c} ∩ (fun x => g x c) ⁻¹' S := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iUnion fun c => (hf (measurableSet_singleton c)).inter (hg c hS)

theorem good_bind {γ δ : Type} {f : X → Option γ} (hf : Good f) {k : X → γ → Option δ}
    (hk : ∀ c, Good (fun x => k x c)) : Good (fun x => (f x).bind (k x)) := by
  refine good_comp (h := fun x o => o.bind (k x)) hf ?_
  intro o
  cases o with
  | none => exact good_const none
  | some c => exact hk c

theorem good_firstHit {γ : Type} (H : X → ℕ → Bool) (V : X → ℕ → γ) (R : X → Option γ)
    (hH : ∀ n, Measurable (fun x => H x n)) (hV : ∀ n, Good (fun x => V x n))
    (hR1 : ∀ x n, H x n = true → (∀ m < n, H x m = false) → R x = some (V x n))
    (hR2 : ∀ x, (∀ n, H x n = false) → R x = none) : Good R := by
  intro β _ g hg S hS
  have hset : (fun x => g x (R x)) ⁻¹' S =
      ({x | ∀ n, H x n = false} ∩ (fun x => g x none) ⁻¹' S) ∪
      ⋃ n, ({x | H x n = true} ∩ {x | ∀ m < n, H x m = false}) ∩
        (fun x => g x (some (V x n))) ⁻¹' S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_iUnion]
    by_cases hex : ∃ n, H x n = true
    · classical
      have hn : H x (Nat.find hex) = true := Nat.find_spec hex
      have hm : ∀ m < Nat.find hex, H x m = false := fun m hm => by
        have := Nat.find_min hex hm; simpa using this
      rw [hR1 x _ hn hm]
      constructor
      · intro h; right; exact ⟨_, ⟨hn, hm⟩, h⟩
      · rintro (⟨h1, _⟩ | ⟨k, ⟨hk, hk'⟩, h⟩)
        · exact absurd (h1 (Nat.find hex)) (by simp [hn])
        · have : k = Nat.find hex := by
            rcases lt_trichotomy k (Nat.find hex) with h' | h' | h'
            · exact absurd (hm k h') (by simp [hk])
            · exact h'
            · exact absurd (hk' _ h') (by simp [hn])
          subst this; exact h
    · have hall : ∀ n, H x n = false := fun n => by
        by_contra hc; exact hex ⟨n, by simpa using hc⟩
      rw [hR2 x hall]
      constructor
      · intro h; left; exact ⟨hall, h⟩
      · rintro (⟨_, h⟩ | ⟨k, ⟨hk, _⟩, _⟩)
        · exact h
        · exact absurd hk (by simp [hall k])
  rw [hset]
  have hmH : ∀ n, MeasurableSet {x | H x n = true} := fun n => hH n (measurableSet_singleton true)
  have hmF : ∀ n, MeasurableSet {x | H x n = false} :=
    fun n => hH n (measurableSet_singleton false)
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.inter ?_ (hg none hS)
    rw [Set.setOf_forall]; exact MeasurableSet.iInter hmF
  · refine MeasurableSet.iUnion fun n => MeasurableSet.inter (MeasurableSet.inter (hmH n) ?_) ?_
    · have : {x | ∀ m < n, H x m = false} = ⋂ m ∈ Finset.range n, {x | H x m = false} := by
        ext; simp
      rw [this]; exact Finset.measurableSet_biInter _ fun m _ => hmF m
    · exact (hV n) β (fun x c => g x (some c)) (fun c => hg (some c)) hS

end Good

theorem measurable_bitsValue (s m : ℕ) : Measurable (fun v : ℕ → Bool => bitsValue v s m) := by
  have : (fun v : ℕ → Bool => bitsValue v s m) =
      (fun u : Fin m → Bool => ∑ i : Fin m, (if u i then 2 ^ (m - 1 - (i : ℕ)) else 0 : ℕ)) ∘
        (fun v (i : Fin m) => v (s + i)) := by
    funext v; simp only [bitsValue, Function.comp]
    rw [Finset.sum_range (fun j => if v (s + j) = true then 2 ^ (m - 1 - j) else 0)]
  rw [this]
  exact (measurable_of_countable _).comp
    (measurable_pi_lambda _ fun i => measurable_pi_apply (s + (i : ℕ)))

section Machines

variable {X : Type} [MeasurableSpace X]

variable {σ : Type} (A : Machine σ) (O : X → OracleAccess) (w : ℕ) (ω : X → ℕ → Bool)
  (hφ : ∀ x k, Good (fun p => (O p).φ x k)) (hc : ∀ x k, Good (fun p => (O p).cost x k))
  (hω : Measurable ω)

include hφ hc hω in
theorem good_advance (c : Config σ) : Good (fun p => A.advance (O p) w (ω p) c) := by
  unfold Machine.advance
  cases A.step c.st with
  | halt => exact good_const c
  | compute nx => exact good_const _
  | coin nx =>
    exact good_map (f := fun p => ω p c.pos)
      (good_of_measurable ((measurable_pi_apply c.pos).comp hω))
      (fun b => c.apply A (nx b) 1 1 0)
  | coins m nx =>
    exact good_map (f := fun p => bitsValue (ω p) c.pos m)
      (good_of_measurable ((measurable_bitsValue c.pos m).comp hω))
      (fun v => c.apply A (nx v) m (m / w + 1) 0)
  | query x k nx =>
    exact good_map (f := fun p => ((O p).φ x k, (O p).cost x k)) (good_pair (hφ x k) (hc x k))
      (fun q => c.apply A (nx q.1) 0 (q.2 + 1) 1)

include hφ hc hω in
theorem good_iter (s : σ) (n : ℕ) : Good (fun p => A.iter (O p) w (ω p) s n) := by
  induction n with
  | zero => exact good_const _
  | succ n ih =>
    have : (fun p => A.iter (O p) w (ω p) s (n + 1)) =
        fun p => A.advance (O p) w (ω p) (A.iter (O p) w (ω p) s n) := by
      funext p; simp only [Machine.iter, Function.iterate_succ_apply']
    rw [this]
    exact good_comp (h := fun p c => A.advance (O p) w (ω p) c) ih
      (fun c => good_advance A O w ω hφ hc hω c)

include hφ hc hω in
theorem good_run (s : σ) : Good (fun p => A.run (O p) w (ω p) s) := by
  refine good_firstHit (fun p n => (A.step (A.iter (O p) w (ω p) s n).st).isHalt)
    (fun p n => A.iter (O p) w (ω p) s n) _ ?_ ?_ ?_ ?_
  · intro n; exact (good_iter A O w ω hφ hc hω s n).meas (fun c => (A.step c.st).isHalt)
  · intro n; exact good_iter A O w ω hφ hc hω s n
  · intro p n hn hm
    classical
    have hH : A.Halts (O p) w (ω p) s := ⟨n, hn⟩
    unfold Machine.run
    rw [dif_pos hH]
    have h1 : Nat.find hH ≤ n := Nat.find_min' hH hn
    have h2 : ¬ Nat.find hH < n := fun hlt => by
      have h3 := hm _ hlt
      have h4 : A.HaltsBy (O p) w (ω p) s (Nat.find hH) := Nat.find_spec hH
      simp [Machine.HaltsBy, h3] at h4
    have : Nat.find hH = n := by omega
    rw [this]
  · intro p hall
    unfold Machine.run
    rw [dif_neg]
    rintro ⟨n, hn⟩
    simp [Machine.HaltsBy, hall n] at hn

end Machines

theorem sampleRun_eq (w : ℕ) (O : OracleAccess) (Z M Δ : ℕ) (ω : ℕ → Bool) :
    sampleRun w O Z M Δ ω = ((intervalSample w).run O w ω (ISState.init Z M)).bind (fun c1 =>
      ((recycle w).run O w (fun j => ω (c1.pos + j))
        (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs)).map (fun c2 =>
        { X := c1.st.lo, Z' := c2.st.Z', M' := c2.st.M', T := c1.pos + c2.pos, r := c1.st.r,
          tFinal := c1.st.t, sv := c2.st.sv, Um := c2.st.Um, Up := c2.st.Up, V := c2.st.V,
          usage := c1.usage.seq c2.usage })) := by
  unfold sampleRun
  cases (intervalSample w).run O w ω (ISState.init Z M) with
  | none => rfl
  | some c1 =>
    simp only [Option.bind_some]
    cases (recycle w).run O w (fun j => ω (c1.pos + j))
      (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs) <;> rfl

/-- The post-processing of one iteration. -/
noncomputable def iterPost (w : ℕ) (ε : ℝ) (ps : PState) (out : SampleOut) : IterRecord :=
  let pre := schedule w ε ps
  let after : PState := ⟨pre.val.1, pre.val.2, out.Z', out.M'⟩
  { X := out.X, sample := out, after := after,
    usage :=
      { bits := out.usage.bits
        time := out.usage.time + pre.led.time + 1
        calls := out.usage.calls
        ops := out.usage.ops + pre.led.ops
        maxBits := max out.usage.maxBits pre.led.maxBits
        space := out.usage.space + bitLen after.t + bitLen after.Δ + pre.led.maxBits } }

theorem iteration_eq (w : ℕ) (ε : ℝ) (O : OracleAccess) (ps : PState) (ω : ℕ → Bool) :
    iteration w ε O ps ω =
      (sampleRun w O ps.Z ps.M (schedule w ε ps).val.2 ω).map (iterPost w ε ps) := by
  unfold iteration
  dsimp only
  cases sampleRun w O ps.Z ps.M (schedule w ε ps).val.2 ω <;> rfl

theorem onlineRun_succ (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess) (ω : ℕ → Bool) (n : ℕ) :
    onlineRun w ε orc ω (n + 1) =
      (onlineRun w ε orc ω n).bind (fun st =>
        (iteration w ε (orc (st.recs.map (·.X))) st.ps (fun j => ω (st.pos + j))).map
          (fun rec => (⟨rec.after, st.pos + rec.usage.bits, st.recs ++ [rec]⟩ : OnlineState))) := by
  rw [onlineRun]
  cases onlineRun w ε orc ω n with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases iteration w ε (orc (st.recs.map (·.X))) st.ps (fun j => ω (st.pos + j)) <;> rfl

end OnlineRealSampling.Exact.F3

open OnlineRealSampling.Exact OnlineRealSampling.Exact.F3

theorem solution (w : ℕ) (ε : ℝ) {Ξ : Type} [MeasurableSpace Ξ]
    (env : Ξ → List ℕ → CDFOracle) (henv : AdmissibleEnv env) (n : ℕ) {β : Type}
    [MeasurableSpace β] (Ψ : Ξ → Option OnlineState → β) (hΨ : ∀ o, Measurable (fun ξ => Ψ ξ o)) :
    Measurable (fun p : Ξ × (ℕ → Bool) =>
      Ψ p.1 (onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n)) := by
  -- oracle data are good for every fixed history
  have hφ : ∀ (h : List ℕ) x k, Good (fun p : Ξ × (ℕ → Bool) => (env p.1 h).toOracleAccess.φ x k) :=
    fun h x k => good_of_measurable ((henv.meas_φ h x k).comp measurable_fst)
  have hc : ∀ (h : List ℕ) x k,
      Good (fun p : Ξ × (ℕ → Bool) => (env p.1 h).toOracleAccess.cost x k) :=
    fun h x k => good_of_measurable ((henv.meas_cost h x k).comp measurable_fst)
  have hsh : ∀ k : ℕ, Measurable (fun (p : Ξ × (ℕ → Bool)) (j : ℕ) => p.2 (k + j)) := fun k =>
    measurable_pi_lambda _ fun j => (measurable_pi_apply (k + j)).comp measurable_snd
  have hrun : Good (fun p : Ξ × (ℕ → Bool) =>
      onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n) := by
    induction n with
    | zero => exact good_const _
    | succ n ih =>
      simp only [onlineRun_succ]
      refine good_bind ih (fun st => ?_)
      simp only [iteration_eq, sampleRun_eq]
      refine good_map (X := Ξ × (ℕ → Bool)) ?_ (Option.map _)
      refine good_map (X := Ξ × (ℕ → Bool)) ?_ (Option.map (iterPost w ε st.ps))
      refine good_bind (good_run (intervalSample w) _ w _ (hφ _) (hc _) (hsh st.pos) _)
        (fun c1 => ?_)
      exact good_map (good_run (recycle w) _ w _ (hφ _) (hc _) (measurable_pi_lambda _ fun j =>
        (measurable_pi_apply (st.pos + (c1.pos + j))).comp measurable_snd) _) _
  exact hrun β (fun p o => Ψ p.1 o) (fun o => (hΨ o).comp measurable_fst)
