-- Prove2me | solution 1 for PulseBarrier.mixture_barrier
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T21:36:32.538801+00:00
-- url     : https://prove2.me/submissions/a09ad92a-c453-4e36-ac59-8b7d22916b07

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/- A lower bound on the cost expression of the two-regime pulse schedule.
S, B, X are cumulative log costs. The hypotheses allow arbitrary subdivisions.
No assertion is made about protocols outside this model. -/
namespace PulseBarrier

structure Schedule (K p : ℝ) (S B X : ℝ → ℝ) : Prop where
  pos : 0 < K
  start : 0 ≤ p
  stop : p ≤ K
  monoX : Monotone X
  size : ∀ u v, 0 ≤ u → u ≤ v → v ≤ p → v-u ≤ S v-S u
  growth : ∀ u v, 0 ≤ u → u ≤ v → v ≤ p → 0.584962500*(v-u) ≤ (S v-B v)-(S u-B u)
  shrink : ∀ t, 0 ≤ t → t ≤ K → 0 ≤ X t ∧ X t ≤ t / 2
  packing : ∀ t, 0 ≤ t → t ≤ K → S t - 2*X t ≤ S (X t) - B (X t)
  pre : ∀ t, 0 ≤ t → t ≤ p →
    X t = B t ∧ S t ≤ 2*t ∧
    0.637429920*t ≤ B t + 0.222392422*S t ∧
    B t + 0.222392421*S t ≤ 0.637429921*t
  post : ∀ u v, p ≤ u → u ≤ v → v ≤ K →
    X v - X u + (v-u) ≤ 2*(B v - B u) ∧
    v-u ≤ B v - B u + 0.584962501*(S v - S u) ∧
    B v - B u + 0.584962500*(S v - S u) ≤ v-u

variable {K p : ℝ} {S B X : ℝ → ℝ} (h : Schedule K p S B X)
include h

theorem prefix_bound (t : ℝ) (ht : 0 ≤ t) (hp : t ≤ p) :
    S t - B t ≤ 0.6669858*t := by
  have step (n : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ p →
      S u - B u ≤ 0.66698574*u + ((1/2 : ℝ)^n)*(2*u) := by
    induction n with
    | zero =>
      intro u hu hv
      have hh := (h.shrink u hu (hv.trans h.stop)).1
      obtain ⟨hb,hs,_⟩ := h.pre u hu hv
      rw [pow_zero]
      linarith
    | succ n ih =>
      intro u hu hv
      obtain ⟨hx,hx'⟩ := h.shrink u hu (hv.trans h.stop)
      have hi := ih (X u) hx (by linarith)
      have hd := mul_le_mul_of_nonneg_left hx' (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n)
      have hk := h.packing u hu (hv.trans h.stop)
      obtain ⟨he,_,_,hb⟩ := h.pre u hu hv
      rw [pow_succ]
      have hn := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n) hu
      linarith only [hi,hd,hk,he,hb,hu,hn]
  have z := step 26 t ht hp
  norm_num at z
  linarith

theorem cap (t : ℝ) (ht : 0 ≤ t) (hk : t ≤ K) :
    S t - B t ≤ 0.6669858*t := by
  rcases le_total t p with hp | hp
  · exact prefix_bound h t ht hp
  have ha := prefix_bound h p h.start le_rfl
  obtain ⟨hi,_,hb⟩ := h.post p t le_rfl hp hk
  have mono := h.monoX hp
  linarith only [mono,hp,ha,hi,hb]

theorem barrier :
    0.2879101*K ≤ B p + 2*(B K - B p) - (K - p) := by
  obtain ⟨hx,hy⟩ := h.shrink K h.pos.le le_rfl
  have hk : X K ≤ K := by linarith
  have ht := h.packing K h.pos.le le_rfl
  have hu := h.packing (X K) hx hk
  obtain ⟨hn,hm⟩ := h.shrink (X K) hx hk
  have hc := cap h (X (X K)) hn (by linarith)
  obtain ⟨hp,_,hb,_⟩ := h.pre p h.start le_rfl
  rcases le_total p (X K) with hpt | hpt
  · obtain ⟨i,j,_⟩ := h.post p (X K) le_rfl hpt hk
    obtain ⟨l,m,_⟩ := h.post (X K) K hpt hk le_rfl
    have hf : S (X (X K)) - B (X (X K)) ≤
        S p - B p + 0.584962500*(X (X K)-p) := by
      rcases le_total (X (X K)) p with hq | hq
      · linarith only [h.growth (X (X K)) p hn hq le_rfl]
      · obtain ⟨hi,_,hz⟩ := h.post p (X (X K)) le_rfl hq (by linarith)
        linarith only [hi,hz,h.monoX hq,hq]
    linarith only [ht,hu,hc,hp,hb,i,j,l,m,hpt,hk,h.start,h.monoX hpt,hf]
  · obtain ⟨he,_,ha,_⟩ := h.pre (X K) hx hpt
    obtain ⟨i,j,_⟩ := h.post p K le_rfl h.stop le_rfl
    have hl := h.size (X K) p hx hpt le_rfl
    linarith only [ht,hu,hc,hp,hb,he,ha,i,j,hl,hpt,h.stop,hx]

end PulseBarrier

namespace PulseBarrier

/- The prefix uses sizes 4 and 8. The tail uses 2 and 4.
R t measures time spent on size 8 in the prefix, U t on size 4
in the tail. No bound on the number of switches is needed.
c and e stand for log₂(3/2) and log₂(7/6). -/
end PulseBarrier
open PulseBarrier
theorem solution {K p c e : ℝ} {S B X R U : ℝ → ℝ}
    (hc : 0.58496250072115 ≤ c ∧ c ≤ 0.58496250072116)
    (he : 0.22239242133644 ≤ e ∧ e ≤ 0.22239242133645)
    (hk : 0 < K) (hp : 0 ≤ p) (hpk : p ≤ K)
    (hm : Monotone X)
    (hr : ∀ u v, 0 ≤ u → u ≤ v → v ≤ p → R u ≤ R v)
    (hs : ∀ t, 0 ≤ t → t ≤ K → 0 ≤ X t ∧ X t ≤ t / 2)
    (pack : ∀ t, 0 ≤ t → t ≤ K → S t - 2*X t ≤ S (X t) - B (X t))
    (hpre : ∀ t, 0 ≤ t → t ≤ p →
      X t = B t ∧ 0 ≤ R t ∧ R t ≤ t ∧ S t = t + R t ∧ B t = (1-c)*t - e*R t)
    (tail : ∀ u v, p ≤ u → u ≤ v → v ≤ K →
      X v - X u + (v-u) ≤ 2*(B v - B u) ∧
      0 ≤ U v - U u ∧ S v - S u = U v - U u ∧ B v - B u = v-u-c*(U v-U u)) :
    0.2879101*K ≤ B p + 2*(B K - B p) - (K - p) := by
  apply barrier (S := S) (X := X)
  refine ⟨hk,hp,hpk,hm,?_,?_,hs,pack,?_,?_⟩
  · intro u v hu huv hv
    have a := (hpre u hu (huv.trans hv)).2.2.2.1
    have b := (hpre v (hu.trans huv) hv).2.2.2.1
    linarith only [a,b,hr u v hu huv hv]
  · intro u v hu huv hv
    obtain ⟨_,_,_,a,b⟩ := hpre u hu (huv.trans hv)
    obtain ⟨_,_,_,d,f⟩ := hpre v (hu.trans huv) hv
    have g := hr u v hu huv hv
    linarith only [a,b,d,f,g,huv,mul_le_mul_of_nonneg_right hc.1 (sub_nonneg.mpr huv),
      mul_nonneg (by linarith [he.1] : 0 ≤ e) (sub_nonneg.mpr g)]
  · intro t ht ht'
    obtain ⟨a,b,d,f,g⟩ := hpre t ht ht'
    refine ⟨a,by linarith,?_,?_⟩
    · linarith only [ht,b,f,g,mul_le_mul_of_nonneg_right hc.2 ht,mul_le_mul_of_nonneg_right he.2 b]
    · linarith only [ht,b,f,g,mul_le_mul_of_nonneg_right hc.1 ht,mul_le_mul_of_nonneg_right he.1 b]
  · intro u v hu huv hv
    obtain ⟨a,b,d,f⟩ := tail u v hu huv hv
    refine ⟨a,?_,?_⟩
    · linarith only [b,d,f,mul_le_mul_of_nonneg_right hc.2 b]
    · linarith only [b,d,f,mul_le_mul_of_nonneg_right hc.1 b]

