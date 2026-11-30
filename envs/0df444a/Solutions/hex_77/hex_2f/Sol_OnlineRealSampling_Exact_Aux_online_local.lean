-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.online_local
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:00:12.684797+00:00
-- url     : https://prove2.me/submissions/d0a7848b-8380-4d13-ad94-9e8c38268d46

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_df.hex_a5.Thm_OnlineRealSampling_Exact_Aux_sample_local

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F1OnlineLocal

lemma sample_bits_eq_T (w : ℕ) (O : OracleAccess) (Z M Δ : ℕ) (ω : ℕ → Bool) (out : SampleOut)
    (h : sampleRun w O Z M Δ ω = some out) : out.usage.bits = out.T := by
  unfold sampleRun at h
  rcases h1 : (intervalSample w).run O w ω (ISState.init Z M) with _ | c1
  · rw [h1] at h; exact absurd h (by simp)
  rw [h1] at h
  rcases h2 : (recycle w).run O w (fun j => ω (c1.pos + j))
      (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs) with _ | c2
  · simp only [h2] at h; exact absurd h (by simp)
  simp only [h2, Option.some.injEq] at h
  subst h
  rfl

lemma iteration_local (w : ℕ) (ε : ℝ) (O : OracleAccess) (p : PState) (ω ω' : ℕ → Bool)
    (rec : IterRecord) (h : iteration w ε O p ω = some rec)
    (hω : ∀ j, j < rec.usage.bits → ω' j = ω j) : iteration w ε O p ω' = some rec := by
  unfold iteration at h ⊢
  rcases h1 : sampleRun w O p.Z p.M (schedule w ε p).val.2 ω with _ | out
  · simp only [h1] at h; exact absurd h (by simp)
  simp only [h1, Option.some.injEq] at h
  subst h
  have hb := sample_bits_eq_T _ _ _ _ _ _ _ h1
  have e : sampleRun w O p.Z p.M (schedule w ε p).val.2 ω' = some out :=
    Aux.sample_local _ _ _ _ _ _ _ _ h1 (fun j hj => hω j (by dsimp only; omega))
  simp only [e]

end F1OnlineLocal

theorem solution (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess) (ω ω' : ℕ → Bool) (n : ℕ)
    (st : OnlineState) (h : onlineRun w ε orc ω n = some st)
    (hω : ∀ j, j < st.pos → ω' j = ω j) :
    onlineRun w ε orc ω' n = some st := by
  induction n generalizing st with
  | zero => simpa [onlineRun] using h
  | succ n ih =>
    simp only [onlineRun] at h ⊢
    rcases h1 : onlineRun w ε orc ω n with _ | st0
    · simp only [h1] at h; exact absurd h (by simp)
    simp only [h1] at h
    rcases h2 : iteration w ε (orc (st0.recs.map (·.X))) st0.ps (fun j => ω (st0.pos + j))
      with _ | rec
    · simp only [h2] at h; exact absurd h (by simp)
    simp only [h2, Option.some.injEq] at h
    subst h
    rw [ih st0 h1 (fun j hj => hω j (by dsimp only; omega))]
    have e := F1OnlineLocal.iteration_local w ε _ _ _ (fun j => ω' (st0.pos + j)) rec h2
      (fun j hj => hω _ (by dsimp only; omega))
    simp only [e]
