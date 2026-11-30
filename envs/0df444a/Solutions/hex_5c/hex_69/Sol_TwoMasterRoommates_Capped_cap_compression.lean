-- Prove2me | solution 1 for TwoMasterRoommates.Capped.cap_compression
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:52.80602+00:00
-- url     : https://prove2.me/submissions/78f8ab09-8d02-4ea2-b231-01d082f69f5e

import Mathlib
import Definitions.hex_5c.hex_12.Def_TwoMasterRoommates_Capped_Compression
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
theorem sameComparisons_isSolution {R : Type} [LinearOrder R] {n : ℕ}
    (I : Instance R n) (J : Instance ℤ n) (h : SameComparisons I J) (M : Fin n → Fin n) :
    IsSolution I M ↔ IsSolution J M := by
  obtain ⟨hA, ha, hb, hc⟩ := h
  have hr : ∀ v x y, I.r v x < I.r v y ↔ J.r v x < J.r v y := by
    intro v x y
    unfold Instance.r
    rw [← hA]
    cases I.isA v
    · simp [hb]
    · simp [ha]
  unfold IsSolution Blocks Q
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun v => (hc v (M v)).1 (h2 v), fun u v hb' => h3 u v ?_⟩
    obtain ⟨huv, h4, h5⟩ := hb'
    exact ⟨huv, (hr u v (M u)).2 h4, (hr v u (M v)).2 h5⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun v => (hc v (M v)).2 (h2 v), fun u v hb' => h3 u v ?_⟩
    obtain ⟨huv, h4, h5⟩ := hb'
    exact ⟨huv, (hr u v (M u)).1 h4, (hr v u (M v)).1 h5⟩
theorem denseRank_lt_iff {R : Type} [LinearOrder R] {n : ℕ} (f : Fin n → R) (x y : Fin n) :
    f x < f y ↔ denseRank f x < denseRank f y := by
  classical
  unfold denseRank
  simp only [Int.ofNat_eq_natCast, Nat.cast_lt]
  constructor
  · intro h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨f x, ?_, ?_⟩
      · simp [attained, h]
      · simp
    · intro r hr
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, lt_trans hr.2 h⟩
  · intro h
    by_contra h'
    push Not at h'
    have : ((attained f).filter fun r => r < f y) ⊆ (attained f).filter fun r => r < f x := by
      intro r hr
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, lt_of_lt_of_le hr.2 h'⟩
    exact absurd (Finset.card_le_card this) (not_le.2 h)
theorem cap_iff {R : Type} [LinearOrder R] {n : ℕ} (f : Fin n → R) (x : Fin n) (k : R) :
    f x ≤ k ↔ denseRank f x ≤ (((attained f).filter fun r => r ≤ k).card : ℤ) - 1 := by
  classical
  unfold denseRank
  simp only [Int.ofNat_eq_natCast]
  constructor
  · intro h
    have hsub : insert (f x) ((attained f).filter fun r => r < f x) ⊆
        (attained f).filter fun r => r ≤ k := by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · simp [attained, h]
      · simp only [Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, le_trans hr.2.le h⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp)] at this
    omega
  · intro h
    by_contra h'
    push Not at h'
    have : ((attained f).filter fun r => r ≤ k) ⊆ (attained f).filter fun r => r < f x := by
      intro r hr
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, lt_of_le_of_lt hr.2 h'⟩
    have := Finset.card_le_card this
    omega
theorem compress_r {R : Type} [LinearOrder R] {n : ℕ} (I : Instance R n) (v x : Fin n) :
    I.compress.r v x = denseRank (I.r v) x := by
  unfold Instance.compress Instance.r
  cases h : I.isA v <;> simp [h]
theorem compress_same {R : Type} [LinearOrder R] {n : ℕ} (I : Instance R n) :
    SameComparisons I I.compress := by
  refine ⟨rfl, fun x y => denseRank_lt_iff I.a x y, fun x y => denseRank_lt_iff I.b x y, ?_⟩
  intro v x
  rw [compress_r]
  show _ ↔ _ ≤ (if I.κ v = ⊤ then (⊤ : WithTop ℤ) else _)
  by_cases htop : I.κ v = ⊤
  · simp [htop]
  · rw [if_neg htop]
    obtain ⟨k, hk'⟩ := WithTop.ne_top_iff_exists.1 htop
    rw [← hk']
    simp only [WithTop.coe_le_coe]
    rw [cap_iff (I.r v) x k]
    have hcard : ((attained (I.r v)).filter fun r => r ≤ k).card =
        (((attained (I.r v)).image (fun r : R => (r : WithTop R))).filter
          fun r => r ≤ (k : WithTop R)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ WithTop.coe_injective]
      simp
    rw [hcard]
    norm_cast
    classical
    have himg : (Finset.image (fun r : R => (r : WithTop R)) (attained (I.r v))) =
        (do let a ← attained (I.r v); pure (a : WithTop R)) := by
      ext z
      simp
    rw [himg]
theorem denseMap_denseRank {R : Type} [LinearOrder R] {n : ℕ} (f : Fin n → R) :
    DenseMap (denseRank f) := by
  classical
  set g : R → ℕ := fun r => ((attained f).filter fun s => s < r).card with hg
  have hatt : attained (denseRank f) = ((attained f).image g).image (fun t : ℕ => (t : ℤ)) := by
    unfold attained denseRank
    ext z
    simp [hg]
  have ginj : Set.InjOn g (attained f : Set R) := by
    intro r hr s hs hrs
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hs
      have := (denseRank_lt_iff f x y).1 h
      unfold denseRank at this
      simp only [Int.ofNat_eq_natCast, Nat.cast_lt] at this
      exact absurd hrs (ne_of_lt this)
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hs
      have := (denseRank_lt_iff f y x).1 h
      unfold denseRank at this
      simp only [Int.ofNat_eq_natCast, Nat.cast_lt] at this
      exact absurd hrs (ne_of_gt this)
  have hcard : ((attained f).image g).card = (attained f).card :=
    Finset.card_image_of_injOn ginj
  have hsub : (attained f).image g ⊆ Finset.range (attained f).card := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ht
    simp only [Finset.mem_range, hg]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨r, hr, by simp⟩
  have heq : (attained f).image g = Finset.range (attained f).card :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  unfold DenseMap
  rw [hatt, heq]
  congr 2
  rw [Finset.card_image_of_injective _ (fun a b h => by exact_mod_cast h)]
  simp
theorem cap_compression' {R : Type} [LinearOrder R] {n : ℕ} (I : Instance R n) :
    SameComparisons I I.compress ∧ Dense I.compress ∧
      ∀ M, IsSolution I M ↔ IsSolution I.compress M :=
  ⟨compress_same I, ⟨denseMap_denseRank I.a, denseMap_denseRank I.b⟩,
    fun M => sameComparisons_isSolution I I.compress (compress_same I) M⟩
end WSR
open TwoMasterRoommates.Capped
theorem solution {R : Type} [LinearOrder R] {n : ℕ} (I : Instance R n) :
    SameComparisons I I.compress ∧ Dense I.compress ∧
      ∀ M, IsSolution I M ↔ IsSolution I.compress M := WSR.cap_compression' I
