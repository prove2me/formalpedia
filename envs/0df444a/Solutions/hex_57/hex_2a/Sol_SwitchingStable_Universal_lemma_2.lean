-- Prove2me | solution 1 for SwitchingStable.Universal.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:14:18.527981+00:00
-- url     : https://prove2.me/submissions/fab6f95b-f2ab-4525-ac15-27f11de060a9

import Mathlib
import Definitions.hex_76.hex_15.Def_SwitchingStable_Universal_Transport

namespace SwitchingStable.Universal.L2

open StableMatching

variable {n : ℕ}

/-- Forward reachability along a permutation of a finite type is symmetric. -/
lemma orbit_back (σ : Equiv.Perm (Fin n)) (a : Fin n) (k : ℕ) :
    ∃ m : ℕ, σ^[m] (σ^[k] a) = a := by
  refine ⟨(orderOf σ - 1) * k, ?_⟩
  have hpos : 0 < orderOf σ := orderOf_pos σ
  rw [← Function.iterate_add_apply, ← Equiv.Perm.coe_pow]
  have : (orderOf σ - 1) * k + k = orderOf σ * k := by
    obtain ⟨N, hN⟩ : ∃ N, orderOf σ = N + 1 := ⟨orderOf σ - 1, by omega⟩
    rw [hN]; simp; ring
  rw [this, pow_mul, pow_orderOf_eq_one, one_pow]; rfl

lemma part1 (I : Instance n) (μ ν : Matching n) (hμ : I.IsStable μ) (hν : I.IsStable ν)
    (a : Fin n) (ha : μ a ≠ ν a) :
    (∀ b : Fin n, (∃ k : ℕ, (μ.trans ν.symm)^[k] a = b) →
        I.manPrefers b (μ b) (ν b) ∧ I.womanPrefers (μ b) (ν.symm (μ b)) b) ∨
    (∀ b : Fin n, (∃ k : ℕ, (μ.trans ν.symm)^[k] a = b) →
        I.manPrefers b (ν b) (μ b) ∧ I.womanPrefers (μ b) b (ν.symm (μ b))) := by
  set σ : Equiv.Perm (Fin n) := μ.trans ν.symm with hσ
  have hσapp : ∀ b, σ b = ν.symm (μ b) := fun b => rfl
  -- every point of the orbit moves
  have hmove : ∀ b, (∃ k : ℕ, σ^[k] a = b) → σ b ≠ b := by
    rintro b ⟨k, rfl⟩ hfix
    obtain ⟨m, hm⟩ := orbit_back σ a k
    have hall : ∀ j, σ^[j] (σ^[k] a) = σ^[k] a := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, hfix]
    rw [hall] at hm
    apply ha
    have h1 : σ a = a := by rw [← hm]; exact hfix
    rw [hσapp] at h1
    simpa using congrArg ν h1
  have hne : ∀ b, (∃ k : ℕ, σ^[k] a = b) → μ b ≠ ν b := by
    intro b hb h
    apply hmove b hb
    rw [hσapp, h]; simp
  have hstep : ∀ b, (∃ k : ℕ, σ^[k] a = b) → (∃ k : ℕ, σ^[k] a = σ b) := by
    rintro b ⟨k, rfl⟩; exact ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩
  -- the μ-side propagates forward
  have hprop : ∀ b, (∃ k : ℕ, σ^[k] a = b) → I.manPrefers b (μ b) (ν b) →
      I.womanPrefers (μ b) (σ b) b ∧ I.manPrefers (σ b) (μ (σ b)) (ν (σ b)) := by
    intro b hb hP
    have hb' : σ b ≠ b := hmove b hb
    have hνb' : ν (σ b) = μ b := by rw [hσapp]; simp
    have hw : I.womanPrefers (μ b) (σ b) b := by
      have hnb := hν b (μ b)
      unfold Instance.IsBlockingPair at hnb
      have : ν.symm (μ b) = σ b := rfl
      rw [this] at hnb
      unfold Instance.womanPrefers at *
      have hinj : I.womanRank (μ b) (σ b) ≠ I.womanRank (μ b) b := by
        intro h; exact hb' ((I.womanRank (μ b)).injective h)
      by_contra hc
      exact hnb ⟨hP, lt_of_le_of_ne (not_lt.mp hc) hinj.symm⟩
    refine ⟨hw, ?_⟩
    have hmb := hμ (σ b) (μ b)
    unfold Instance.IsBlockingPair at hmb
    simp only [Equiv.symm_apply_apply] at hmb
    have hn2 := hne (σ b) (hstep b hb)
    rw [hνb'] at hn2 ⊢
    unfold Instance.manPrefers at *
    have hinj : I.manRank (σ b) (μ (σ b)) ≠ I.manRank (σ b) (μ b) := by
      intro h; exact hn2 ((I.manRank (σ b)).injective h)
    by_contra hc
    exact hmb ⟨lt_of_le_of_ne (not_lt.mp hc) hinj.symm, hw⟩
  have hiter : ∀ b, (∃ k : ℕ, σ^[k] a = b) → I.manPrefers b (μ b) (ν b) →
      ∀ j, I.manPrefers (σ^[j] b) (μ (σ^[j] b)) (ν (σ^[j] b)) := by
    intro b hb hP j
    induction j with
    | zero => exact hP
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hbj : ∃ k : ℕ, σ^[k] a = σ^[j] b := by
        obtain ⟨k, rfl⟩ := hb; exact ⟨j + k, Function.iterate_add_apply _ _ _ _⟩
      exact (hprop _ hbj ih).2
  by_cases hPa : I.manPrefers a (μ a) (ν a)
  · left
    rintro b ⟨k, rfl⟩
    have hP := hiter a ⟨0, rfl⟩ hPa k
    exact ⟨hP, (hprop _ ⟨k, rfl⟩ hP).1⟩
  · right
    have hnot : ∀ b, (∃ k : ℕ, σ^[k] a = b) → ¬ I.manPrefers b (μ b) (ν b) := by
      rintro b ⟨k, rfl⟩ hP
      obtain ⟨m, hm⟩ := orbit_back σ a k
      have := hiter _ ⟨k, rfl⟩ hP m
      rw [hm] at this
      exact hPa this
    rintro b hb
    have hn := hne b hb
    have hm1 : I.manPrefers b (ν b) (μ b) := by
      have := hnot b hb
      unfold Instance.manPrefers at *
      have hinj : I.manRank b (μ b) ≠ I.manRank b (ν b) := by
        intro h; exact hn ((I.manRank b).injective h)
      exact lt_of_le_of_ne (not_lt.mp this) hinj.symm
    refine ⟨hm1, ?_⟩
    have hb' : σ b ≠ b := hmove b hb
    have hν' : ν (σ b) = μ b := by rw [hσapp]; simp
    have hnot' := hnot (σ b) (hstep b hb)
    have hmb := hμ (σ b) (μ b)
    unfold Instance.IsBlockingPair at hmb
    simp only [Equiv.symm_apply_apply] at hmb
    show I.womanPrefers (μ b) b (σ b)
    unfold Instance.womanPrefers
    have hinj : I.womanRank (μ b) (σ b) ≠ I.womanRank (μ b) b := by
      intro h; exact hb' ((I.womanRank (μ b)).injective h)
    by_contra hc
    have hlt : I.womanPrefers (μ b) (σ b) b := lt_of_le_of_ne (not_lt.mp hc) hinj
    have hn2 := hne (σ b) (hstep b hb)
    rw [hν'] at hnot' hn2
    apply hnot'
    unfold Instance.manPrefers at *
    have hinj2 : I.manRank (σ b) (μ (σ b)) ≠ I.manRank (σ b) (μ b) := by
      intro h; exact hn2 ((I.manRank (σ b)).injective h)
    by_contra hc2
    exact hmb ⟨lt_of_le_of_ne (not_lt.mp hc2) hinj2.symm, hlt⟩

lemma count_below (T : Finset (Fin n)) {k : ℕ} (hT : T.card = k) (j : Fin k) :
    (T.filter (· < T.orderEmbOfFin hT j)).card = j := by
  have : T.filter (· < T.orderEmbOfFin hT j) = (Finset.Iio j).map (T.orderEmbOfFin hT).toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hy, hlt⟩
      have : y ∈ Set.range (T.orderEmbOfFin hT) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, (OrderEmbedding.lt_iff_lt _).mp hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (OrderEmbedding.lt_iff_lt _).mpr hi⟩
  rw [this, Finset.card_map, Fin.card_Iio]

lemma position (I : Instance n) (μ : Matching n) (hμ : I.IsStable μ) (u : Fin n) (r : ℕ)
    (hr : r < degree I u) :
    atPartner I μ u r ∈ StableCount.manPartners I u ∧
    (r < idx I μ u → I.manPrefers u (atPartner I μ u r) (μ u)) ∧
    (idx I μ u < r → I.manPrefers u (μ u) (atPartner I μ u r)) := by
  classical
  set S := StableCount.manPartners I u with hS
  set f := I.manRank u with hf
  set T := S.image f with hTdef
  have hT : T.card = degree I u := Finset.card_image_of_injective _ f.injective
  set e := T.orderEmbOfFin hT with he
  have hat : atPartner I μ u r = f.symm (e ⟨r, hr⟩) := by
    have hlen : r < (T.sort (· ≤ ·)).length := by rw [Finset.length_sort, hT]; exact hr
    unfold atPartner partners
    rw [he, Finset.orderEmbOfFin_apply]
    simp only [Int.toNat_natCast, List.getElem?_map]
    show (Option.map f.symm (T.sort (· ≤ ·))[r]?).getD (μ u) = _
    rw [List.getElem?_eq_getElem hlen]
    rfl
  have hmuS : μ u ∈ S := Finset.mem_image.mpr ⟨μ, by simp [hμ], rfl⟩
  obtain ⟨j, hj⟩ : f (μ u) ∈ Set.range e := by
    rw [he, Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f hmuS
  have hidx : idx I μ u = j := by
    have h1 : idx I μ u = (T.filter (· < f (μ u))).card := by
      unfold idx
      rw [hTdef, Finset.filter_image, Finset.card_image_of_injective _ f.injective]
      rfl
    rw [h1, ← hj, he, count_below]
  have hmem : atPartner I μ u r ∈ S := by
    have : e ⟨r, hr⟩ ∈ T := Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨v, hv, hfv⟩ := Finset.mem_image.mp this
    rw [hat, ← hfv]; simpa using hv
  refine ⟨hmem, fun h => ?_, fun h => ?_⟩
  · unfold Instance.manPrefers
    rw [← hf, hat, Equiv.apply_symm_apply, ← hj]
    apply (OrderEmbedding.lt_iff_lt _).mpr
    show r < j.val; omega
  · unfold Instance.manPrefers
    rw [← hf, hat, Equiv.apply_symm_apply, ← hj]
    apply (OrderEmbedding.lt_iff_lt _).mpr
    show j.val < r; omega

end SwitchingStable.Universal.L2

open SwitchingStable.Universal in
theorem solution {n : ℕ} (I : StableMatching.Instance n)
    (μ ν : StableMatching.Matching n) (hμ : I.IsStable μ) (hν : I.IsStable ν) :
    (∀ a : Fin n, μ a ≠ ν a →
      ((∀ b : Fin n, (∃ k : ℕ, (μ.trans ν.symm)^[k] a = b) →
        I.manPrefers b (μ b) (ν b) ∧ I.womanPrefers (μ b) (ν.symm (μ b)) b) ∨
       (∀ b : Fin n, (∃ k : ℕ, (μ.trans ν.symm)^[k] a = b) →
        I.manPrefers b (ν b) (μ b) ∧ I.womanPrefers (μ b) b (ν.symm (μ b))))) ∧
    (∀ (u : Fin n) (r : ℕ), r < degree I u →
      (r < idx I μ u → I.womanPrefers (atPartner I μ u r) (μ.symm (atPartner I μ u r)) u) ∧
      (idx I μ u < r → I.womanPrefers (atPartner I μ u r) u (μ.symm (atPartner I μ u r)))) := by
  refine ⟨fun a ha => L2.part1 I μ ν hμ hν a ha, ?_⟩
  intro u r hr
  obtain ⟨hmem, h1, h2⟩ := L2.position I μ hμ u r hr
  set w := atPartner I μ u r with hw
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hu := h1 h
    have hne : μ.symm w ≠ u := by
      intro heq
      have : μ u = w := by rw [← heq]; simp
      rw [this] at hu; exact lt_irrefl _ hu
    have hb := hμ u w
    unfold StableMatching.Instance.IsBlockingPair at hb
    unfold StableMatching.Instance.womanPrefers
    have hinj : I.womanRank w (μ.symm w) ≠ I.womanRank w u := by
      intro h; exact hne ((I.womanRank w).injective h)
    by_contra hc
    exact hb ⟨hu, lt_of_le_of_ne (not_lt.mp hc) hinj.symm⟩
  · have hu := h2 h
    obtain ⟨ρ, hρmem, hρu⟩ := Finset.mem_image.mp hmem
    have hρ : I.IsStable ρ := (Finset.mem_filter.mp hρmem).2
    have hne : μ u ≠ ρ u := by
      rw [hρu]; intro heq; rw [heq] at hu; exact lt_irrefl _ hu
    rcases L2.part1 I μ ρ hμ hρ u hne with hc | hc
    · set σ : Equiv.Perm (Fin n) := μ.trans ρ.symm
      have hσ : σ (μ.symm w) = u := by
        show ρ.symm (μ (μ.symm w)) = u
        rw [Equiv.apply_symm_apply, ← hρu, Equiv.symm_apply_apply]
      obtain ⟨m, hm⟩ := L2.orbit_back σ (μ.symm w) 1
      rw [Function.iterate_one, hσ] at hm
      have := (hc (μ.symm w) ⟨m, hm⟩).2
      rw [Equiv.apply_symm_apply, ← hρu, Equiv.symm_apply_apply] at this
      rwa [hρu] at this
    · have := (hc u ⟨0, rfl⟩).1
      rw [hρu] at this
      exact absurd hu (lt_asymm this)
