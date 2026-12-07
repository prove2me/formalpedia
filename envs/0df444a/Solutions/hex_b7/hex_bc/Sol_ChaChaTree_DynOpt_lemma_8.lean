-- Prove2me | solution 1 for ChaChaTree.DynOpt.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:20:28.863331+00:00
-- url     : https://prove2.me/submissions/d337cd31-1cc7-4a53-b478-faca0661479f

import Mathlib
import Definitions.hex_85.hex_e4.Def_ChaChaTree_DynOpt_Instance
import Definitions.hex_ba.hex_57.Def_ChaChaTree_DynOpt_Rectangles
import Definitions.hex_bd.hex_91.Def_ChaChaTree_DynOpt_Split

set_option autoImplicit false

namespace CCT8
open ChaChaTree.DynOpt

variable (P : Finset (ℕ × ℕ)) (seg : ℕ → ℕ)

lemma pre_unique (hd : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) {p q q' : ℕ × ℕ}
    (h : IsPre P q p) (h' : IsPre P q' p) : q = q' :=
  hd q h.1 q' h'.1 (le_antisymm (h'.2.2 q h.1 h.2.1) (h.2.2 q' h'.1 h'.2.1))

lemma pre_exists {p r : ℕ × ℕ} (hr : r ∈ P) (hrt : r.2 < p.2) : ∃ q, IsPre P q p := by
  obtain ⟨q, hq, hmax⟩ := (P.filter fun x => x.2 < p.2).exists_max_image (fun x => x.2)
    ⟨r, Finset.mem_filter.2 ⟨hr, hrt⟩⟩
  rw [Finset.mem_filter] at hq
  exact ⟨q, hq.1, hq.2, fun x hx hxt => hmax x (Finset.mem_filter.2 ⟨hx, hxt⟩)⟩

lemma sw_contracted {p : ℕ × ℕ} :
    IsSwitch (contracted seg P) (segPoint seg p) ↔ ∃ q, IsPre P q p ∧ seg q.1 ≠ seg p.1 := by
  constructor
  · rintro ⟨q', hq', ⟨_, hlt, hmax⟩, hne⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    refine ⟨q, ⟨hq, hlt, fun r hr hrt => ?_⟩, hne⟩
    exact hmax (segPoint seg r) (Finset.mem_image_of_mem _ hr) hrt
  · rintro ⟨q, ⟨hq, hlt, hmax⟩, hne⟩
    refine ⟨segPoint seg q, Finset.mem_image_of_mem _ hq, ⟨Finset.mem_image_of_mem _ hq, hlt,
      fun r' hr' hrt => ?_⟩, hne⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hr'
    exact hmax r hr hrt

lemma pointwise (hd : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) (p : ℕ × ℕ) :
    (if IsSwitch (contracted seg P) (segPoint seg p) then 1 else 0) +
      (if IsSwitch (filtered seg P (seg p.1)) p then 1 else 0) =
    (if IsSwitch P p then 1 else 0) +
      (if IsSwitch (filtered seg P (seg p.1)) p ∧ IsSwitch (contracted seg P) (segPoint seg p)
        then 1 else 0) := by
  by_cases hex : ∃ q, IsPre P q p
  · obtain ⟨q, hq⟩ := hex
    by_cases hs : seg q.1 = seg p.1
    · have hA : ¬ IsSwitch (contracted seg P) (segPoint seg p) := by
        rw [sw_contracted]
        rintro ⟨q', hq', hne⟩
        rw [pre_unique P hd hq' hq] at hne; exact hne hs
      have hqf : q ∈ filtered seg P (seg p.1) := Finset.mem_filter.2 ⟨hq.1, hs⟩
      have hBC : IsSwitch (filtered seg P (seg p.1)) p ↔ IsSwitch P p := by
        constructor
        · rintro ⟨qi, hqi, ⟨_, hlt, hmax⟩, hne⟩
          have hqiP : qi ∈ P := (Finset.mem_filter.1 hqi).1
          have : qi = q := hd qi hqiP q hq.1
            (le_antisymm (hq.2.2 qi hqiP hlt) (hmax q hqf hq.2.1))
          subst this
          exact ⟨qi, hqiP, hq, hne⟩
        · rintro ⟨q', hq'P, hq', hne⟩
          rw [pre_unique P hd hq' hq] at hne
          exact ⟨q, hqf, ⟨hqf, hq.2.1, fun r hr hrt => hq.2.2 r (Finset.mem_filter.1 hr).1 hrt⟩,
            hne⟩
      rw [if_neg hA, if_neg (show ¬ (IsSwitch (filtered seg P (seg p.1)) p ∧ IsSwitch (contracted seg P) (segPoint seg p)) from fun h => hA h.2)]
      by_cases hB : IsSwitch (filtered seg P (seg p.1)) p
      · rw [if_pos hB, if_pos (hBC.1 hB)]
      · rw [if_neg hB, if_neg (fun h => hB (hBC.2 h))]
    · have hA : IsSwitch (contracted seg P) (segPoint seg p) := (sw_contracted P seg).2 ⟨q, hq, hs⟩
      have hC : IsSwitch P p := ⟨q, hq.1, hq, fun h => hs (by rw [h])⟩
      rw [if_pos hA, if_pos hC]
      by_cases hB : IsSwitch (filtered seg P (seg p.1)) p
      · rw [if_pos hB, if_pos (show (IsSwitch (filtered seg P (seg p.1)) p ∧ IsSwitch (contracted seg P) (segPoint seg p)) from ⟨hB, hA⟩)]
      · rw [if_neg hB, if_neg (show ¬ (IsSwitch (filtered seg P (seg p.1)) p ∧ IsSwitch (contracted seg P) (segPoint seg p)) from fun h => hB h.1)]
  · have hA : ¬ IsSwitch (contracted seg P) (segPoint seg p) := by
      rw [sw_contracted]; rintro ⟨q, hq, _⟩; exact hex ⟨q, hq⟩
    have hB : ¬ IsSwitch (filtered seg P (seg p.1)) p := by
      rintro ⟨qi, hqi, ⟨_, hlt, _⟩, _⟩
      exact hex (pre_exists P (Finset.mem_filter.1 hqi).1 hlt)
    have hC : ¬ IsSwitch P p := by
      rintro ⟨q, _, hq, _⟩; exact hex ⟨q, hq⟩
    rw [if_neg hA, if_neg hB, if_neg hC, if_neg (show ¬ (IsSwitch (filtered seg P (seg p.1)) p ∧ IsSwitch (contracted seg P) (segPoint seg p)) from fun h => hB h.1)]

lemma sw_contr_sum (hd : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) :
    switches (contracted seg P) =
      ∑ p ∈ P, (if IsSwitch (contracted seg P) (segPoint seg p) then 1 else 0) := by
  unfold switches
  rw [Finset.card_filter]
  unfold contracted
  rw [Finset.sum_image]
  intro x hx y hy hxy
  have h := congrArg Prod.snd hxy
  exact hd x hx y hy h

lemma sw_filt_sum (N T k : ℕ) (hP : IsInstance N T P) (hS : IsSegmentation N k seg) :
    ∑ i ∈ Finset.Icc 1 k, switches (filtered seg P i) =
      ∑ p ∈ P, (if IsSwitch (filtered seg P (seg p.1)) p then 1 else 0) := by
  have hmap : ∀ p ∈ P, seg p.1 ∈ Finset.Icc 1 k := by
    intro p hp
    have := hP.1 hp
    rw [Finset.mem_product] at this
    exact hS.1 p.1 this.1
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl; intro i _
  unfold switches
  rw [Finset.card_filter]
  unfold filtered
  apply Finset.sum_congr rfl; intro p hp
  rw [(Finset.mem_filter.1 hp).2]

theorem main (N T : ℕ) (hP : IsInstance N T P) (k : ℕ)
    (hS : IsSegmentation N k seg) :
    deltaS (fun Q => -4 * (switches Q : ℤ)) k seg P = 4 * (doubleswitches seg P : ℤ) := by
  have hd := hP.2
  have h1 := sw_contr_sum P seg hd
  have h2 := sw_filt_sum P seg N T k hP hS
  have h3 : switches P = ∑ p ∈ P, (if IsSwitch P p then 1 else 0) := by
    unfold switches; rw [Finset.card_filter]
  have h4 : doubleswitches seg P = ∑ p ∈ P,
      (if IsSwitch (filtered seg P (seg p.1)) p ∧ IsSwitch (contracted seg P) (segPoint seg p)
        then 1 else 0) := by
    unfold doubleswitches; rw [Finset.card_filter]
  have hsum := Finset.sum_congr rfl (fun p (_ : p ∈ P) => pointwise P seg hd p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← h1, ← h3, ← h4] at hsum
  rw [← h2] at hsum
  unfold deltaS
  have hz : (∑ i ∈ Finset.Icc 1 k, -4 * (switches (filtered seg P i) : ℤ)) =
      -4 * ((∑ i ∈ Finset.Icc 1 k, switches (filtered seg P i) : ℕ) : ℤ) := by
    push_cast; rw [Finset.mul_sum]
  rw [hz]
  have := congrArg (fun n : ℕ => (n : ℤ)) hsum
  push_cast at this
  beta_reduce
  push_cast
  linarith

end CCT8

open ChaChaTree.DynOpt in
theorem solution (N T : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsInstance N T P) (k : ℕ) (seg : ℕ → ℕ)
    (hS : IsSegmentation N k seg) :
    deltaS (fun Q => -4 * (switches Q : ℤ)) k seg P = 4 * (doubleswitches seg P : ℤ) :=
  CCT8.main P seg N T hP k hS

#print axioms solution
