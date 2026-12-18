-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.theorem_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:50:34.638995+00:00
-- url     : https://prove2.me/submissions/344b8568-c93f-486a-9eac-4a86b473da98

import Definitions.hex_8f.hex_34.Def_LabelSymmetricCollision215_Collision_Specht
import Theorems.hex_d5.hex_3b.Thm_MixedCloning_Optimal_spechtSpace_finrank


open Finset

namespace T47

def Ballot (B : Finset ℕ) : Prop := ∀ k : ℕ, 2 * (B.filter (· < k)).card ≤ k

open scoped Classical in
noncomputable def good (N s : ℕ) : Finset (Finset ℕ) :=
  ((range N).powersetCard s).filter Ballot

theorem mem_good {N s : ℕ} {B : Finset ℕ} :
    B ∈ good N s ↔ (B ⊆ range N ∧ B.card = s) ∧ Ballot B := by
  classical
  unfold good
  rw [mem_filter, mem_powersetCard]

theorem empty_mem_good (N : ℕ) : (∅ : Finset ℕ) ∈ good N 0 := by
  rw [mem_good]
  refine ⟨⟨empty_subset _, card_empty⟩, ?_⟩
  intro k
  simp

theorem good_sub (N s : ℕ) : good N s ⊆ good (N+1) s := by
  intro B hB
  rw [mem_good] at hB ⊢
  exact ⟨⟨hB.1.1.trans (range_subset_range.mpr (Nat.le_succ N)), hB.1.2⟩, hB.2⟩

theorem insert_mem_good (N s : ℕ) (hs : 1 ≤ s) (h2 : 2 * s ≤ N + 1) (B : Finset ℕ)
    (hB : B ∈ good N (s-1)) : insert N B ∈ good (N+1) s := by
  rw [mem_good] at hB ⊢
  obtain ⟨⟨hsub, hcard⟩, hbal⟩ := hB
  have hN : N ∉ B := fun h => by simpa using hsub h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [mem_insert] at hx
    rcases hx with rfl | hx
    · simp
    · exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (hsub hx)))
  · rw [card_insert_of_notMem hN, hcard]; omega
  · intro k
    by_cases hk : N < k
    · rw [filter_insert, if_pos hk, card_insert_of_notMem (fun h => hN (mem_filter.mp h).1)]
      have : (B.filter (· < k)).card ≤ s - 1 := hcard ▸ card_filter_le _ _
      omega
    · rw [filter_insert, if_neg hk]
      exact hbal k

theorem notMem_of_good {N s : ℕ} {B : Finset ℕ} (hB : B ∈ good N s) : N ∉ B := by
  rw [mem_good] at hB
  intro h
  simpa using hB.1.1 h

theorem split_card (N s : ℕ) (hs : 1 ≤ s) (h2 : 2 * s ≤ N + 1) :
    (good N s).card + (good N (s-1)).card ≤ (good (N+1) s).card := by
  classical
  have hinj : Set.InjOn (insert N) (good N (s-1) : Set (Finset ℕ)) := by
    intro B hB B' hB' h
    have e1 := erase_insert (notMem_of_good (Finset.mem_coe.mp hB))
    have e2 := erase_insert (notMem_of_good (Finset.mem_coe.mp hB'))
    rw [← e1, ← e2]
    exact congrArg (fun X => X.erase N) h
  rw [← card_image_of_injOn hinj, ← card_union_of_disjoint]
  · apply card_le_card
    intro X hX
    rw [mem_union] at hX
    rcases hX with hX | hX
    · exact good_sub N s hX
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
      exact insert_mem_good N s hs h2 B hB
  · rw [disjoint_left]
    intro X hX hX'
    obtain ⟨B, _, rfl⟩ := mem_image.mp hX'
    exact notMem_of_good hX (mem_insert_self _ _)

theorem choose_le_of_half (n s : ℕ) (hs : 1 ≤ s) (h : n + 1 ≤ 2 * s) :
    n.choose s ≤ n.choose (s-1) := by
  have e := Nat.choose_succ_right_eq n (s-1)
  have hs' : s - 1 + 1 = s := by omega
  rw [hs'] at e
  have hle : n - (s-1) ≤ s := by omega
  have : n.choose s * s ≤ n.choose (s-1) * s := by
    rw [e]; exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right this (by omega)

theorem good_card (N : ℕ) : ∀ s, 1 ≤ s →
    ((N.choose s : ℤ) - N.choose (s-1)) ≤ (good N s).card := by
  induction N with
  | zero =>
    intro s hs
    have : (0 : ℕ).choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]
    push_cast
    have : (0 : ℤ) ≤ ((0:ℕ).choose (s-1) : ℤ) := by positivity
    have : (0 : ℤ) ≤ ((good 0 s).card : ℤ) := by positivity
    linarith
  | succ N ih =>
    intro s hs
    by_cases h2 : 2 * s ≤ N + 1
    · have hsplit := split_card N s hs h2
      have hsplit' : ((good N s).card : ℤ) + (good N (s-1)).card ≤ (good (N+1) s).card := by
        exact_mod_cast hsplit
      rcases Nat.lt_or_ge s 2 with hs2 | hs2
      · have hs1 : s = 1 := by omega
        subst hs1
        have h0 : 1 ≤ (good N 0).card := card_pos.mpr ⟨_, empty_mem_good N⟩
        have h0' : (1 : ℤ) ≤ (good N 0).card := by exact_mod_cast h0
        have ih1 := ih 1 le_rfl
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right] at ih1 hsplit' ⊢
        push_cast at ih1 ⊢
        linarith
      · have ih1 := ih s hs
        have ih2 := ih (s-1) (by omega)
        have c1 : (N+1).choose s = N.choose (s-1) + N.choose s := by
          have := Nat.choose_succ_succ' N (s-1)
          rwa [show s - 1 + 1 = s by omega] at this
        have c2 : (N+1).choose (s-1) = N.choose (s-1-1) + N.choose (s-1) := by
          have := Nat.choose_succ_succ' N (s-1-1)
          rwa [show s - 1 - 1 + 1 = s - 1 by omega] at this
        rw [c1, c2]
        push_cast
        linarith
    · have hle := choose_le_of_half (N+1) s hs (by omega)
      have : ((N+1).choose s : ℤ) ≤ (N+1).choose (s-1) := by exact_mod_cast hle
      have : (0 : ℤ) ≤ ((good (N+1) s).card : ℤ) := by positivity
      linarith



theorem ballot_lt {N s : ℕ} {B : Finset ℕ} (hB : B ∈ good N s) (hBc : B.card = s)
    (hA : (range N \ B).card = N - s) (j : ℕ) (hj : j < s) (hj' : j < N - s) :
    (range N \ B).orderEmbOfFin hA ⟨j, hj'⟩ < B.orderEmbOfFin hBc ⟨j, hj⟩ := by
  classical
  rw [mem_good] at hB
  obtain ⟨⟨hsub, _⟩, hbal⟩ := hB
  set a := (range N \ B).orderEmbOfFin hA with ha
  set b := B.orderEmbOfFin hBc with hb
  have haA : a ⟨j, hj'⟩ ∈ range N \ B := orderEmbOfFin_mem _ _ _
  have hbB : b ⟨j, hj⟩ ∈ B := orderEmbOfFin_mem _ _ _
  by_contra hlt
  have hlt' : b ⟨j, hj⟩ < a ⟨j, hj'⟩ := by
    rcases lt_trichotomy (b ⟨j, hj⟩) (a ⟨j, hj'⟩) with h | h | h
    · exact h
    · exfalso; rw [h] at hbB; exact (mem_sdiff.mp haA).2 hbB
    · exact absurd h hlt
  set k := b ⟨j, hj⟩ + 1 with hk
  have hkN : k ≤ N := by
    have := mem_range.mp (hsub hbB); omega
  have h1 : j + 1 ≤ (B.filter (· < k)).card := by
    have hsub1 : (Iic (⟨j, hj⟩ : Fin s)).map b.toEmbedding ⊆ B.filter (· < k) := by
      intro x hx
      rw [mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [mem_filter]
      refine ⟨orderEmbOfFin_mem _ _ _, ?_⟩
      have : b i ≤ b ⟨j, hj⟩ := b.monotone (mem_Iic.mp hi)
      simp only [RelEmbedding.coe_toEmbedding]
      omega
    have := card_le_card hsub1
    rw [card_map, Fin.card_Iic] at this
    simpa using this
  have h2 : ((range N \ B).filter (· < k)).card ≤ j := by
    have hsub2 : (range N \ B).filter (· < k) ⊆
        (Iio (⟨j, hj'⟩ : Fin (N - s))).map a.toEmbedding := by
      intro x hx
      rw [mem_filter] at hx
      obtain ⟨hxA, hxk⟩ := hx
      have : x ∈ Set.range a := by rw [ha, range_orderEmbOfFin]; exact hxA
      obtain ⟨i, rfl⟩ := this
      rw [mem_map]
      refine ⟨i, ?_, rfl⟩
      rw [mem_Iio]
      have : a i < a ⟨j, hj'⟩ := by omega
      exact a.lt_iff_lt.mp this
    have := card_le_card hsub2
    rw [card_map, Fin.card_Iio] at this
    simpa using this
  have h3 : (B.filter (· < k)).card + ((range N \ B).filter (· < k)).card = k := by
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
      union_sdiff_of_subset hsub]
    have : (range N).filter (· < k) = range k := by
      ext x; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  have h4 := hbal k
  omega

theorem cell_ge {s : ℕ} (ν : YoungDiagram) (e : ν.cells ≃ Fin s) (he : StrictMono e) :
    ∀ j i (hc : (i, j) ∈ ν.cells), j ≤ (e ⟨(i, j), hc⟩).val := by
  intro j
  induction j with
  | zero => intro i hc; exact Nat.zero_le _
  | succ j ih =>
    intro i hc
    have hc' : (i, j) ∈ ν.cells := ν.up_left_mem (le_refl i) (Nat.le_succ j) hc
    have hlt : (⟨(i, j), hc'⟩ : ν.cells) < ⟨(i, j+1), hc⟩ := by
      rw [Subtype.mk_lt_mk]
      exact Prod.mk_lt_mk_iff_right.mpr (Nat.lt_succ_self j)
    have h1 := he hlt
    have h2 := ih i hc'
    rw [Fin.lt_def] at h1
    omega

section Tab
variable {N s : ℕ} (ν L : YoungDiagram)
  (hmem : ∀ c : ℕ × ℕ, c ∈ L.cells ↔
    (c.1 = 0 ∧ c.2 < N - s) ∨ (c.1 ≠ 0 ∧ (c.1 - 1, c.2) ∈ ν.cells))

include hmem in
theorem top_lt (c : ℕ × ℕ) (hc : c ∈ L.cells) (h0 : c.1 = 0) : c.2 < N - s := by
  rcases (hmem c).1 hc with h | h
  · exact h.2
  · exact absurd h0 h.1

include hmem in
theorem lower_mem (c : ℕ × ℕ) (hc : c ∈ L.cells) (h0 : c.1 ≠ 0) : (c.1 - 1, c.2) ∈ ν.cells := by
  rcases (hmem c).1 hc with h | h
  · exact absurd h.1 h0
  · exact h.2

noncomputable def fillNat (e : ν.cells ≃ Fin s) (B : Finset ℕ) (hBc : B.card = s)
    (hA : (range N \ B).card = N - s) (c : ℕ × ℕ) (hc : c ∈ L.cells) : ℕ :=
  if h0 : c.1 = 0 then (range N \ B).orderEmbOfFin hA ⟨c.2, top_lt ν L hmem c hc h0⟩
  else B.orderEmbOfFin hBc (e ⟨(c.1 - 1, c.2), lower_mem ν L hmem c hc h0⟩)

theorem fillNat_top (e : ν.cells ≃ Fin s) (B : Finset ℕ) (hBc : B.card = s)
    (hA : (range N \ B).card = N - s) (c : ℕ × ℕ) (hc : c ∈ L.cells) (h0 : c.1 = 0)
    (j : Fin (N - s)) (hj : j.val = c.2) :
    fillNat ν L hmem e B hBc hA c hc = (range N \ B).orderEmbOfFin hA j := by
  unfold fillNat
  rw [dif_pos h0]
  congr 1
  exact Fin.ext hj.symm

theorem fillNat_lower (e : ν.cells ≃ Fin s) (B : Finset ℕ) (hBc : B.card = s)
    (hA : (range N \ B).card = N - s) (c : ℕ × ℕ) (hc : c ∈ L.cells) (h0 : c.1 ≠ 0)
    (d : ν.cells) (hd : d.val = (c.1 - 1, c.2)) :
    fillNat ν L hmem e B hBc hA c hc = B.orderEmbOfFin hBc (e d) := by
  unfold fillNat
  rw [dif_neg h0]
  congr 2
  exact Subtype.ext hd.symm

theorem fillNat_lt (e : ν.cells ≃ Fin s) (B : Finset ℕ) (hBc : B.card = s)
    (hA : (range N \ B).card = N - s) (hsub : B ⊆ range N) (c : ℕ × ℕ) (hc : c ∈ L.cells) :
    fillNat ν L hmem e B hBc hA c hc < N := by
  unfold fillNat
  split_ifs with h0
  · have := orderEmbOfFin_mem (range N \ B) hA ⟨c.2, top_lt ν L hmem c hc h0⟩
    exact mem_range.mp (mem_sdiff.mp this).1
  · exact mem_range.mp (hsub (orderEmbOfFin_mem _ _ _))

end Tab

end T47

namespace T47

abbrev IsSYT (L : YoungDiagram) (T : MixedCloning.Optimal.Cell L → Fin L.card) : Prop :=
  Function.Bijective T ∧
    (∀ a b : MixedCloning.Optimal.Cell L, a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a < T b) ∧
    (∀ a b : MixedCloning.Optimal.Cell L, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b)

section Main
variable {N s : ℕ} (ν L : YoungDiagram)
  (hmem : ∀ c : ℕ × ℕ, c ∈ L.cells ↔
    (c.1 = 0 ∧ c.2 < N - s) ∨ (c.1 ≠ 0 ∧ (c.1 - 1, c.2) ∈ ν.cells))
  (hL : L.card = N)

noncomputable def fill (e : ν.cells ≃ Fin s) (B : Finset ℕ) (hBc : B.card = s)
    (hA : (range N \ B).card = N - s) (hsub : B ⊆ range N) :
    MixedCloning.Optimal.Cell L → Fin L.card :=
  fun c => ⟨fillNat ν L hmem e B hBc hA c.1 c.2, by
    rw [hL]; exact fillNat_lt ν L hmem e B hBc hA hsub c.1 c.2⟩

theorem fill_val (e : ν.cells ≃ Fin s) (B : Finset ℕ) (hBc : B.card = s)
    (hA : (range N \ B).card = N - s) (hsub : B ⊆ range N) (c : MixedCloning.Optimal.Cell L) :
    (fill ν L hmem hL e B hBc hA hsub c).val = fillNat ν L hmem e B hBc hA c.1 c.2 := rfl

include hL in
theorem fill_isSYT (e : ν.cells ≃ Fin s) (he : StrictMono e) (B : Finset ℕ)
    (hB : B ∈ good N s) (hBc : B.card = s)
    (hA : (range N \ B).card = N - s) (hsub : B ⊆ range N) :
    IsSYT L (fill ν L hmem hL e B hBc hA hsub) := by
  have inj : Function.Injective (fill ν L hmem hL e B hBc hA hsub) := by
    intro c d hcd
    have hv := congrArg Fin.val hcd
    rw [fill_val, fill_val] at hv
    obtain ⟨⟨c1, c2⟩, hc⟩ := c
    obtain ⟨⟨d1, d2⟩, hd⟩ := d
    dsimp only at hv
    by_cases hc0 : c1 = 0 <;> by_cases hd0 : d1 = 0
    · rw [fillNat_top ν L hmem e B hBc hA _ hc hc0 ⟨c2, top_lt ν L hmem _ hc hc0⟩ rfl,
        fillNat_top ν L hmem e B hBc hA _ hd hd0 ⟨d2, top_lt ν L hmem _ hd hd0⟩ rfl] at hv
      have h1 := (orderEmbOfFin (range N \ B) hA).injective hv
      have h2 : c2 = d2 := congrArg Fin.val h1
      apply Subtype.ext
      simp only [Prod.mk.injEq]
      exact ⟨by omega, h2⟩
    · rw [fillNat_top ν L hmem e B hBc hA _ hc hc0 ⟨c2, top_lt ν L hmem _ hc hc0⟩ rfl,
        fillNat_lower ν L hmem e B hBc hA _ hd hd0 ⟨(d1-1, d2), lower_mem ν L hmem _ hd hd0⟩
          rfl] at hv
      have h1 := orderEmbOfFin_mem (range N \ B) hA ⟨c2, top_lt ν L hmem _ hc hc0⟩
      have h2 := orderEmbOfFin_mem B hBc (e ⟨(d1-1, d2), lower_mem ν L hmem _ hd hd0⟩)
      rw [hv] at h1
      exact absurd h2 (mem_sdiff.mp h1).2
    · rw [fillNat_lower ν L hmem e B hBc hA _ hc hc0 ⟨(c1-1, c2), lower_mem ν L hmem _ hc hc0⟩
          rfl,
        fillNat_top ν L hmem e B hBc hA _ hd hd0 ⟨d2, top_lt ν L hmem _ hd hd0⟩ rfl] at hv
      have h1 := orderEmbOfFin_mem (range N \ B) hA ⟨d2, top_lt ν L hmem _ hd hd0⟩
      have h2 := orderEmbOfFin_mem B hBc (e ⟨(c1-1, c2), lower_mem ν L hmem _ hc hc0⟩)
      rw [← hv] at h1
      exact absurd h2 (mem_sdiff.mp h1).2
    · rw [fillNat_lower ν L hmem e B hBc hA _ hc hc0 ⟨(c1-1, c2), lower_mem ν L hmem _ hc hc0⟩
          rfl,
        fillNat_lower ν L hmem e B hBc hA _ hd hd0 ⟨(d1-1, d2), lower_mem ν L hmem _ hd hd0⟩
          rfl] at hv
      have h1 := (orderEmbOfFin B hBc).injective hv
      have h2 := e.injective h1
      have h3 := congrArg Subtype.val h2
      simp only [Prod.mk.injEq] at h3
      apply Subtype.ext
      simp only [Prod.mk.injEq]
      exact ⟨by omega, h3.2⟩
  refine ⟨?_, ?_, ?_⟩
  · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩
    rw [Fintype.card_fin]
    exact Fintype.card_coe L.cells
  · intro c d h1 h2
    rw [Fin.lt_def, fill_val, fill_val]
    obtain ⟨⟨c1, c2⟩, hc⟩ := c
    obtain ⟨⟨d1, d2⟩, hd⟩ := d
    dsimp only at h1 h2 ⊢
    subst h1
    by_cases hc0 : c1 = 0
    · rw [fillNat_top ν L hmem e B hBc hA _ hc hc0 ⟨c2, top_lt ν L hmem _ hc hc0⟩ rfl,
        fillNat_top ν L hmem e B hBc hA _ hd hc0 ⟨d2, top_lt ν L hmem _ hd hc0⟩ rfl]
      exact (orderEmbOfFin _ hA).strictMono (Fin.mk_lt_mk.mpr h2)
    · rw [fillNat_lower ν L hmem e B hBc hA _ hc hc0 ⟨(c1-1, c2), lower_mem ν L hmem _ hc hc0⟩
          rfl,
        fillNat_lower ν L hmem e B hBc hA _ hd hc0 ⟨(c1-1, d2), lower_mem ν L hmem _ hd hc0⟩
          rfl]
      apply (orderEmbOfFin B hBc).strictMono
      apply he
      rw [Subtype.mk_lt_mk]
      exact Prod.mk_lt_mk_iff_right.mpr h2
  · intro c d h1 h2
    rw [Fin.lt_def, fill_val, fill_val]
    obtain ⟨⟨c1, c2⟩, hc⟩ := c
    obtain ⟨⟨d1, d2⟩, hd⟩ := d
    dsimp only at h1 h2 ⊢
    subst h1
    have hd0 : d1 ≠ 0 := by omega
    by_cases hc0 : c1 = 0
    · rw [fillNat_top ν L hmem e B hBc hA _ hc hc0 ⟨c2, top_lt ν L hmem _ hc hc0⟩ rfl,
        fillNat_lower ν L hmem e B hBc hA _ hd hd0 ⟨(d1-1, c2), lower_mem ν L hmem _ hd hd0⟩
          rfl]
      have hge := cell_ge ν e he c2 (d1-1) (lower_mem ν L hmem _ hd hd0)
      have hjs : c2 < s := lt_of_le_of_lt hge (e _).isLt
      calc (range N \ B).orderEmbOfFin hA ⟨c2, top_lt ν L hmem _ hc hc0⟩
          < B.orderEmbOfFin hBc ⟨c2, hjs⟩ := ballot_lt hB hBc hA c2 hjs _
        _ ≤ B.orderEmbOfFin hBc (e ⟨(d1-1, c2), lower_mem ν L hmem _ hd hd0⟩) :=
          (orderEmbOfFin B hBc).monotone (Fin.le_def.mpr hge)
    · rw [fillNat_lower ν L hmem e B hBc hA _ hc hc0 ⟨(c1-1, c2), lower_mem ν L hmem _ hc hc0⟩
          rfl,
        fillNat_lower ν L hmem e B hBc hA _ hd hd0 ⟨(d1-1, c2), lower_mem ν L hmem _ hd hd0⟩
          rfl]
      apply (orderEmbOfFin B hBc).strictMono
      apply he
      rw [Subtype.mk_lt_mk]
      exact Prod.mk_lt_mk_iff_left.mpr (by omega)

theorem sub_of_fill_eq (e : ν.cells ≃ Fin s) (B B' : Finset ℕ) (hBc : B.card = s)
    (hBc' : B'.card = s) (hA : (range N \ B).card = N - s) (hA' : (range N \ B').card = N - s)
    (h : ∀ c (hc : c ∈ L.cells),
      fillNat ν L hmem e B hBc hA c hc = fillNat ν L hmem e B' hBc' hA' c hc) : B ⊆ B' := by
  intro x hx
  have : x ∈ Set.range (B.orderEmbOfFin hBc) := by rw [range_orderEmbOfFin]; exact hx
  obtain ⟨i, rfl⟩ := this
  have hd2 : ((e.symm i).val.1 + 1 - 1, (e.symm i).val.2) ∈ ν.cells := by
    simpa using (e.symm i).2
  have hc' : ((e.symm i).val.1 + 1, (e.symm i).val.2) ∈ L.cells :=
    (hmem _).2 (Or.inr ⟨Nat.succ_ne_zero _, hd2⟩)
  have hh := h _ hc'
  rw [fillNat_lower ν L hmem e B hBc hA _ hc' (Nat.succ_ne_zero _) (e.symm i) (by simp),
    fillNat_lower ν L hmem e B' hBc' hA' _ hc' (Nat.succ_ne_zero _) (e.symm i) (by simp),
    e.apply_symm_apply] at hh
  rw [hh]
  exact orderEmbOfFin_mem _ _ _

include hmem hL in
theorem card_good_le (hN : 2 * s ≤ N) (hν : ν.card = s) :
    (good N s).card ≤ MixedCloning.Optimal.spechtDim L := by
  classical
  have hcardν : Fintype.card ν.cells = s := by rw [Fintype.card_coe]; exact hν
  let e0 := OAI.PartialPermutation.Tableau.chosenFilling ν.cells
  let e : ν.cells ≃ Fin s := e0.val.trans (finCongr hcardν)
  have he : StrictMono e := by
    intro a b hab
    have := e0.property hab
    simp only [e, Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast]
    exact this
  have hdata : ∀ B ∈ good N s, B.card = s ∧ (range N \ B).card = N - s ∧ B ⊆ range N := by
    intro B hB
    rw [mem_good] at hB
    refine ⟨hB.1.2, ?_, hB.1.1⟩
    rw [card_sdiff_of_subset hB.1.1, card_range, hB.1.2]
  let F : {B // B ∈ good N s} → {T // IsSYT L T} := fun B =>
    ⟨fill ν L hmem hL e B.1 (hdata B.1 B.2).1 (hdata B.1 B.2).2.1 (hdata B.1 B.2).2.2,
     fill_isSYT ν L hmem hL e he B.1 B.2 _ _ _⟩
  have hF : Function.Injective F := by
    intro B B' h
    have h' := congrArg Subtype.val h
    have hpt : ∀ c (hc : c ∈ L.cells),
        fillNat ν L hmem e B.1 (hdata B.1 B.2).1 (hdata B.1 B.2).2.1 c hc =
        fillNat ν L hmem e B'.1 (hdata B'.1 B'.2).1 (hdata B'.1 B'.2).2.1 c hc :=
      fun c hc => congrArg Fin.val (congrFun h' ⟨c, hc⟩)
    exact Subtype.ext (Finset.Subset.antisymm (sub_of_fill_eq ν L hmem e _ _ _ _ _ _ hpt)
      (sub_of_fill_eq ν L hmem e _ _ _ _ _ _ (fun c hc => (hpt c hc).symm)))
  have := Fintype.card_le_of_injective F hF
  rw [Fintype.card_coe] at this
  unfold MixedCloning.Optimal.spechtDim
  convert this using 1

end Main

end T47

open LabelSymmetricCollision215.Collision

theorem T47.step1 (N s : ℕ) (hN : 2*s ≤ N) (μ : Shape s) :
    Module.finrank ℂ (Specht (liftedShape hN μ)) =
      MixedCloning.Optimal.spechtDim (liftedShape hN μ).val := by
  have hc : (liftedShape hN μ).val.colLen 0 ≤ N := by
    have := (liftedShape hN μ).property
    have hh : (liftedShape hN μ).val.colLen 0 ≤ (liftedShape hN μ).val.card := by
      rw [YoungDiagram.colLen_eq_card]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    omega
  let lam' : QAlgorithms.Schur.Partition N N :=
    ⟨(liftedShape hN μ).val, (liftedShape hN μ).property.1, hc⟩
  exact MixedCloning.Optimal.spechtSpace_finrank N lam'

theorem T47.mem_lifted (N s : ℕ) (hN : 2*s ≤ N) (μ : Shape s) (c : ℕ × ℕ) :
    c ∈ (liftedShape hN μ).val.cells ↔
      (c.1 = 0 ∧ c.2 < N - s) ∨ (c.1 ≠ 0 ∧ (c.1 - 1, c.2) ∈ μ.val.cells) := by
  show c ∈ ({0} ×ˢ Finset.range (N-s)) ∪ μ.val.cells.map shiftCell ↔ _
  rw [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
    Finset.mem_map]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨⟨r, c'⟩, hrc, heq⟩)
    · left; exact ⟨h1, h2⟩
    · right
      have heq' : (r+1, c') = c := heq
      subst heq'
      refine ⟨Nat.succ_ne_zero _, ?_⟩
      simpa using hrc
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨h1, h2⟩
    · right
      refine ⟨(c.1 - 1, c.2), h2, ?_⟩
      show (c.1 - 1 + 1, c.2) = c
      have : c.1 - 1 + 1 = c.1 := by omega
      rw [this]

theorem solution (N s : ℕ) (hs : 1 ≤ s) (hN : 2*s ≤ N) :
    ∀ μ : Shape s, (Nat.choose N s : ℝ) - Nat.choose N (s-1) ≤
      Module.finrank ℂ (Specht (liftedShape hN μ)) := by
  intro μ
  rw [T47.step1 N s hN μ]
  have hL : (liftedShape hN μ).val.card = N := (liftedShape hN μ).property.1
  have h1 := T47.card_good_le μ.val (liftedShape hN μ).val (T47.mem_lifted N s hN μ) hL hN
    μ.property.1
  have h2 := T47.good_card N s hs
  have h3 : ((N.choose s : ℤ) - N.choose (s-1)) ≤
      (MixedCloning.Optimal.spechtDim (liftedShape hN μ).val : ℤ) :=
    le_trans h2 (by exact_mod_cast h1)
  have h4 := (Int.cast_le (R := ℝ)).mpr h3
  push_cast at h4
  exact h4
