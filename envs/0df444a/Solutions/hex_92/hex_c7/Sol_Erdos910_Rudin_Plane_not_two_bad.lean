-- Prove2me | solution 1 for Erdos910.Rudin.Plane.not_two_bad
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:34:04.290761+00:00
-- url     : https://prove2.me/submissions/1139b474-684b-4821-ad5c-24e3a48180c2

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_c5.hex_a2.Thm_Erdos910_Rudin_split_preimage
import Theorems.hex_f1.hex_8b.Thm_Erdos910_Rudin_Plane_eventually_disjoint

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
theorem solution {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    (hne : X ≠ Q.I) {r : Fin 3} (h0 : pt (base planeHomeomorph) r ∈ X)
    (h2 : pt (base planeHomeomorph) (r + 2) ∈ X) : False := by
  obtain ⟨q, hqI, hqX⟩ : ∃ q ∈ Q.I, q ∉ X := not_subset.1 fun h => hne (hXI.antisymm h)
  obtain ⟨n₀, hn₀⟩ := eventually_disjoint hXc hqX
  obtain ⟨t, htn, ht⟩ := exists_stage_mod n₀ r
  have hLm := (stage t).lt
  -- the link containing `q` misses `X`
  obtain ⟨q', hq'r, hq'⟩ := I_subset_image t hqI
  obtain ⟨l, hl, hq'l⟩ := mem_iUnion₂.1 (rect_subset_iUnion (by omega) hq'r)
  have hdis := hn₀ t htn l hl ⟨q', hq'l, hq'⟩
  -- the two special points are in the end links
  have hp0 : pt (base planeHomeomorph) r ∈ (stage t).φ '' slink 0 := by
    have := pt_mem_dlink r t
    rw [ht, sub_self] at this
    exact this
  have hp2 : pt (base planeHomeomorph) (r + 2) ∈ (stage t).φ '' slink ((stage t).L - 1) := by
    have := pt_mem_dlink (r + 2) t
    rw [ht, add_sub_cancel_left] at this
    exact this
  obtain ⟨p₀, hp₀s, hp₀e⟩ := hp0
  obtain ⟨p₁, hp₁s, hp₁e⟩ := hp2
  have hp₀ : p₀ ∈ pre X t := ⟨slink_subset_rect (by omega) hp₀s, by rw [hp₀e]; exact h0⟩
  have hp₁ : p₁ ∈ pre X t := ⟨slink_subset_rect (by omega) hp₁s, by rw [hp₁e]; exact h2⟩
  have hlL : (l : ℝ) + 1 ≤ (stage t).L := by exact_mod_cast hl
  have hcast : (((stage t).L - 1 : ℕ) : ℝ) = (stage t).L - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hx0 : p₀.1 < l := by
    rcases off_link hdis hp₀ with h | h
    · exact h
    · exfalso
      have := hp₀s.1.2
      simp only [Nat.cast_zero, zero_add] at this
      linarith
  have hx1 : (l : ℝ) + 1 < p₁.1 := by
    rcases off_link hdis hp₁ with h | h
    · exfalso
      have := hp₁s.1.1
      rw [hcast] at this
      linarith
    · exact h
  rcases split_pre hXc hXp hXI t (A := {p | p.1 ≤ l}) (B := {p | (l : ℝ) + 1 ≤ p.1})
      (isClosed_le continuous_fst continuous_const) (isClosed_le continuous_const continuous_fst)
      (fun p hp => by
        rcases off_link hdis hp with h | h
        exacts [Or.inl h.le, Or.inr h.le])
      (fun p _ (h1 : p.1 ≤ l) (h2 : (l : ℝ) + 1 ≤ p.1) => by linarith) with h | h
  · have : p₁.1 ≤ l := h p₁ hp₁
    linarith
  · have : (l : ℝ) + 1 ≤ p₀.1 := h p₀ hp₀
    linarith
