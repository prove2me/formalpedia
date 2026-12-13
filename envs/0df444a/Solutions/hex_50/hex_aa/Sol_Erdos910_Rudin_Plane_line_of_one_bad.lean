-- Prove2me | solution 1 for Erdos910.Rudin.Plane.line_of_one_bad
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:36:09.135195+00:00
-- url     : https://prove2.me/submissions/1da651f7-a43a-4e4f-ab8d-23a9a8dfa23d

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_c5.hex_a2.Thm_Erdos910_Rudin_split_preimage
import Theorems.hex_3a.hex_78.Thm_Erdos910_Rudin_Plane_pullback_decode
import Theorems.hex_c8.hex_82.Thm_Erdos910_Rudin_Plane_dlink_disjoint
import Theorems.hex_1b.hex_64.Thm_Erdos910_Rudin_Plane_pt_notMem_closure

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

theorem Islice_indep {s : ℕ} {x x' y : ℝ} (hxx : InRun (stages S₀ s).L (stages S₀ s).m x x')
    (h : (x, y) ∈ Islice S₀ s) : (x', y) ∈ Islice S₀ s :=
  mem_iInter.2 fun d => approx_indep S₀ d s x x' y hxx (mem_iInter.1 h d)

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

namespace RudinSeq.Section

variable {E : Type} [MetricSpace E] {Q : RudinSeq E}

theorem IsStrip.trans {U V W : Section Q} (hWV : W.IsStrip V) (hVU : V.IsStrip U) :
    W.IsStrip U :=
  ⟨hWV.1.trans hVU.1, hWV.2.trans hVU.2⟩

end RudinSeq.Section

namespace Plane

open Chains
open RudinSeq (Section)

end Plane

end Erdos910.Rudin
end

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

section generic

variable {Z : Type*} [TopologicalSpace Z]

end generic

namespace Plane

open Chains
open RudinSeq (Section)

theorem I_subset_image (t : ℕ) : Q.I ⊆ (stage t).φ '' rect (stage t).L := by
  rw [I_eq t]
  exact image_mono (Islice_subset_rect _ _)

theorem pre_subset_Islice {X : Set E} (hXI : X ⊆ Q.I) {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ pre X t) :
    p ∈ Islice (base planeHomeomorph) (t + 1) := by
  have h := hXI hp.2
  rw [I_eq t] at h
  obtain ⟨p', hp', he⟩ := h
  rwa [(stage t).emb.inj (Islice_subset_rect _ _ hp') hp.1 he] at hp'

/-- `Xₜ` cannot be split by two closed sets. -/
theorem split_pre {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    (t : ℕ) {A B : Set (ℝ × ℝ)} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : ∀ p ∈ pre X t, p ∈ A ∨ p ∈ B) (hdis : ∀ p ∈ pre X t, p ∈ A → p ∉ B) :
    (∀ p ∈ pre X t, p ∈ A) ∨ (∀ p ∈ pre X t, p ∈ B) := by
  have := split_preimage (isCompact_rect _) (stage t).emb.cont (stage t).emb.inj hXp hXc
    (hXI.trans (I_subset_image t)) hA hB (fun p hp hpX => hcov p ⟨hp, hpX⟩)
    (fun p hp hpX => hdis p ⟨hp, hpX⟩)
  exact this.imp (fun h p hp => h p hp.1 hp.2) (fun h p hp => h p hp.1 hp.2)

/-- A point of `Xₜ` is not over a link that misses `X`. -/
theorem off_link {X : Set E} {t i : ℕ} (h : Disjoint ((stage t).φ '' slink i) X) {p : ℝ × ℝ}
    (hp : p ∈ pre X t) : p.1 < i ∨ (i : ℝ) + 1 < p.1 := by
  by_contra hc
  push Not at hc
  exact disjoint_left.1 h ⟨p, ⟨⟨hc.1, hc.2⟩, hp.1.2⟩, rfl⟩ hp.2

theorem pt_mem_dlink (r : Fin 3) (t : ℕ) :
    pt (base planeHomeomorph) r ∈ (stage t).dlink (r - t) :=
  interior_subset (pt_mem _ r t)

theorem exists_stage_mod (n₀ : ℕ) (r : Fin 3) : ∃ t, n₀ ≤ t ∧ (t : Fin 3) = r := by
  refine ⟨3 * n₀ + r.val, by omega, ?_⟩
  have := r.isLt
  apply Fin.ext
  rw [Fin.val_natCast]
  omega

theorem cast_add_three {t : ℕ} {r : Fin 3} (ht : (t : Fin 3) = r) :
    ((t + 1 + 1 + 1 : ℕ) : Fin 3) = r := by
  rw [Fin.ext_iff, Fin.val_natCast] at ht ⊢
  omega

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X)
    (hXI : X ⊆ Q.I) (W : Section Q) {r : Fin 3} (hr : pt (base planeHomeomorph) r ∈ X)
    (hr1 : pt (base planeHomeomorph) (r + 1) ∉ X) :
    ∃ t c e y, (∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1)) ∧
      ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc c e ∧ p.2 = y := by
  obtain ⟨n₁, hn₁⟩ := dlink_disjoint hXc hr1
  obtain ⟨n₂, hn₂⟩ := dlink_disjoint isClosed_closure (pt_notMem_closure W r)
  set s₀ := max n₁ n₂ with hs₀
  -- at stages `t ≡ r`, `Xₜ` lies left of the middle link
  have P0 : ∀ t, s₀ ≤ t → (t : Fin 3) = r → ∀ p ∈ pre X t, p.1 < (stage t).m := by
    intro t hts ht
    have hmid : Disjoint ((stage t).φ '' slink (stage t).m) X := by
      have := hn₁ t (le_trans (le_max_left _ _) hts)
      rw [ht, add_sub_cancel_left] at this
      exact this
    have hpt : pt (base planeHomeomorph) r ∈ (stage t).φ '' slink 0 := by
      have := pt_mem_dlink r t
      rw [ht, sub_self] at this
      exact this
    obtain ⟨p₀, hp₀s, hp₀e⟩ := hpt
    have hLm := (stage t).lt
    have hp₀ : p₀ ∈ pre X t := ⟨slink_subset_rect (by omega) hp₀s, by rw [hp₀e]; exact hr⟩
    have hm1 : (1 : ℝ) ≤ (stage t).m := by exact_mod_cast (stage t).one_le
    rcases split_pre hXc hXp hXI t (A := {p | p.1 ≤ (stage t).m})
        (B := {p | ((stage t).m : ℝ) + 1 ≤ p.1})
        (isClosed_le continuous_fst continuous_const)
        (isClosed_le continuous_const continuous_fst)
        (fun p hp => by
          rcases off_link hmid hp with h | h
          exacts [Or.inl h.le, Or.inr h.le])
        (fun p _ (h1 : p.1 ≤ (stage t).m) (h2 : ((stage t).m : ℝ) + 1 ≤ p.1) => by linarith)
        with h | h
    · intro p hp
      rcases off_link hmid hp with h' | h'
      · exact h'
      · have : p.1 ≤ (stage t).m := h p hp
        linarith
    · exfalso
      have h1 : ((stage t).m : ℝ) + 1 ≤ p₀.1 := h p₀ hp₀
      have h2 := hp₀s.1.2
      simp only [Nat.cast_zero, zero_add] at h2
      linarith
  -- three steps back, over the left run
  have pull3 : ∀ t, s₀ ≤ t → (t : Fin 3) = r → ∀ p ∈ pre X t, p.1 ∈ Icc (1 : ℝ) (stage t).m →
      ∃ p' ∈ pre X (t + 1 + 1 + 1), p'.1 ∈ Icc (1 : ℝ) (stage (t + 1 + 1 + 1)).m ∧
        p'.2 = (numN (base planeHomeomorph) (t + 1 + 1 + 1) : ℝ) *
          (5 - (numN (base planeHomeomorph) (t + 1 + 1) : ℝ) *
            (5 - (numN (base planeHomeomorph) (t + 1) : ℝ) * p.2)) - 1 := by
    intro t hts ht p hp hp1
    have P3 := P0 (t + 1 + 1 + 1) (by omega) (cast_add_three ht)
    obtain ⟨p₁, hp₁, h₁⟩ := pullback_decode hXI hp (Or.inl hp1)
    rcases h₁ with ⟨hc, -, -⟩ | ⟨hx₁, hy₁⟩
    · linarith [hp1.2]
    obtain ⟨p₂, hp₂, h₂⟩ := pullback_decode hXI hp₁ (Or.inr hx₁)
    rcases h₂ with ⟨-, hx₂, -⟩ | ⟨hx₂, hy₂⟩
    · exfalso
      obtain ⟨p₃, hp₃, h₃⟩ := pullback_decode hXI hp₂ (Or.inl hx₂)
      rcases h₃ with ⟨hc, -, -⟩ | ⟨hx₃, -⟩
      · linarith [hx₂.2]
      · linarith [P3 p₃ hp₃, hx₃.1]
    · obtain ⟨p₃, hp₃, h₃⟩ := pullback_decode hXI hp₂ (Or.inr hx₂)
      rcases h₃ with ⟨-, hx₃, hy₃⟩ | ⟨hx₃, -⟩
      · exact ⟨p₃, hp₃, hx₃, by rw [hy₃, hy₂, hy₁]⟩
      · exfalso
        linarith [P3 p₃ hp₃, hx₃.1]
  -- heights over the left run differ by at most `216⁻ᵈ`
  have hgap : ∀ d : ℕ, ∀ t, s₀ ≤ t → (t : Fin 3) = r → ∀ p ∈ pre X t, ∀ q ∈ pre X t,
      p.1 ∈ Icc (1 : ℝ) (stage t).m → q.1 ∈ Icc (1 : ℝ) (stage t).m →
      |p.2 - q.2| ≤ (1 / 216 : ℝ) ^ d := by
    intro d
    induction d with
    | zero =>
      intro t _ _ p hp q hq _ _
      rw [pow_zero, abs_le]
      constructor <;> linarith [hp.1.2.1, hp.1.2.2, hq.1.2.1, hq.1.2.2]
    | succ d ih =>
      intro t hts ht p hp q hq hp1 hq1
      obtain ⟨p₃, hp₃, hp₃1, hp₃2⟩ := pull3 t hts ht p hp hp1
      obtain ⟨q₃, hq₃, hq₃1, hq₃2⟩ := pull3 t hts ht q hq hq1
      have key := ih (t + 1 + 1 + 1) (by omega) (cast_add_three ht) p₃ hp₃ q₃ hq₃ hp₃1 hq₃1
      rw [hp₃2, hq₃2] at key
      have h6 : ∀ n, (6 : ℝ) ≤ numN (base planeHomeomorph) n := fun n => by
        exact_mod_cast (nums_spec (base planeHomeomorph) n).1.six_le
      set a := (numN (base planeHomeomorph) (t + 1) : ℝ)
      set b := (numN (base planeHomeomorph) (t + 1 + 1) : ℝ)
      set c := (numN (base planeHomeomorph) (t + 1 + 1 + 1) : ℝ)
      have ha : (6 : ℝ) ≤ a := h6 _
      have hb : (6 : ℝ) ≤ b := h6 _
      have hc : (6 : ℝ) ≤ c := h6 _
      have e : c * (5 - b * (5 - a * p.2)) - 1 - (c * (5 - b * (5 - a * q.2)) - 1) =
          a * b * c * (p.2 - q.2) := by ring
      have hab : (36 : ℝ) ≤ a * b := by nlinarith
      have h216 : (216 : ℝ) ≤ a * b * c := by nlinarith
      rw [e, abs_mul, abs_of_pos (by linarith)] at key
      have := mul_le_mul_of_nonneg_right h216 (abs_nonneg (p.2 - q.2))
      rw [pow_succ]
      linarith
  have same : ∀ t, s₀ ≤ t → (t : Fin 3) = r → ∀ p ∈ pre X t, ∀ q ∈ pre X t,
      p.1 ∈ Icc (1 : ℝ) (stage t).m → q.1 ∈ Icc (1 : ℝ) (stage t).m → p.2 = q.2 := by
    intro t hts ht p hp q hq hp1 hq1
    by_contra hne
    have hpos : 0 < |p.2 - q.2| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 216 : ℝ) < 1 by norm_num)
    linarith [hgap d t hts ht p hp q hq hp1 hq1]
  -- a stage `t ≡ r` whose first link misses `W`
  obtain ⟨t, hts, ht⟩ := exists_stage_mod s₀ r
  have hW0 : Disjoint ((stage t).φ '' slink 0) (closure W.carrier) := by
    have := hn₂ t (le_trans (le_max_right _ _) hts)
    rw [ht, sub_self] at this
    exact this
  have hin : ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc (1 : ℝ) (stage t).m := by
    intro p hp hpW
    refine ⟨?_, (P0 t hts ht p hp).le⟩
    by_contra h1
    push Not at h1
    exact disjoint_left.1 hW0
      ⟨p, ⟨⟨by simpa using hp.1.1.1, by simpa using h1.le⟩, hp.1.2⟩, rfl⟩ (subset_closure hpW)
  by_cases hne : ∃ p ∈ pre X t, (stage t).φ p ∈ W.carrier
  · obtain ⟨p₀, hp₀, hp₀W⟩ := hne
    have hp₀1 := hin p₀ hp₀ hp₀W
    refine ⟨t, 1, (stage t).m, p₀.2, fun x hx => ?_, fun p hp hpW =>
      ⟨hin p hp hpW, same t hts ht p hp p₀ hp₀ (hin p hp hpW) hp₀1⟩⟩
    exact Islice_indep _ (x := p₀.1) (y := p₀.2) (Or.inl ⟨hp₀1, hx⟩) (pre_subset_Islice hXI hp₀)
  · push Not at hne
    exact ⟨t, 1, 0, 0, fun x hx => absurd (hx.1.trans hx.2) (by norm_num),
      fun p hp hpW => absurd hpW (hne p hp)⟩
