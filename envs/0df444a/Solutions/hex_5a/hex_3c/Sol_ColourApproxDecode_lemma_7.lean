-- Prove2me | solution 1 for ColourApproxDecode.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:42:16.459724+00:00
-- url     : https://prove2.me/submissions/675aa3eb-d0a7-413f-ad51-1581aa625a11

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ColourApproxDecode

namespace CAD7

/-- The residue condition satisfied by the tile coordinate of a node in a portal tile. -/
def Q (K : ℤ) (M : ℕ) (r : ℤ) : Prop := K ≤ (M : ℤ) ∨ r = 0 ∨ r = K - 1 ∨ (K / M) ∣ r

open Classical in
lemma count_Q (K : ℤ) (M : ℕ) (hK : 0 < K) (hMK : ¬ K ≤ (M : ℤ) → (K / M) * M = K ∧ 0 < K / M)
    (z0 c β : ℤ) (hz : z0 - c = 8 * K * β) :
    ((Finset.Ico z0 (z0 + 8 * K)).filter (fun v => Q K M (((v - c) / 4) % K))).card ≤ 8 * M + 8 := by
  classical
  by_cases hKM : K ≤ (M : ℤ)
  · calc ((Finset.Ico z0 (z0 + 8 * K)).filter (fun v => Q K M (((v - c) / 4) % K))).card
        ≤ (Finset.Ico z0 (z0 + 8 * K)).card := Finset.card_filter_le _ _
      _ = (8 * K).toNat := by rw [Int.card_Ico]; congr 1; ring
      _ ≤ 8 * M + 8 := by omega
  · obtain ⟨hDM, hDpos⟩ := hMK hKM
    set D := K / (M : ℤ) with hD
    let S1 : Finset ℤ := ((Finset.range (2 * M)) ×ˢ (Finset.range 4)).image
      (fun mj => z0 + 4 * D * (mj.1 : ℤ) + (mj.2 : ℤ))
    let S2 : Finset ℤ := ((Finset.range 2) ×ˢ (Finset.range 4)).image
      (fun qj => z0 + 4 * (K * (qj.1 : ℤ) + K - 1) + (qj.2 : ℤ))
    have hsub : (Finset.Ico z0 (z0 + 8 * K)).filter (fun v => Q K M (((v - c) / 4) % K)) ⊆
        S1 ∪ S2 := by
      intro v hv
      rw [Finset.mem_filter, Finset.mem_Ico] at hv
      obtain ⟨⟨hv1, hv2⟩, hQ⟩ := hv
      set w := v - z0 with hw
      have hw0 : 0 ≤ w := by omega
      have hw1 : w < 8 * K := by omega
      have hvc : (v - c) / 4 = w / 4 + 2 * K * β := by
        rw [show v - c = w + 4 * (2 * K * β) by rw [hw]; linarith,
          Int.add_mul_ediv_left _ _ (by norm_num : (4 : ℤ) ≠ 0)]
      have hmod : ((v - c) / 4) % K = (w / 4) % K := by
        rw [hvc, show w / 4 + 2 * K * β = w / 4 + K * (2 * β) by ring, Int.add_mul_emod_self_left]
      rw [hmod] at hQ
      have hq4 : w = 4 * (w / 4) + w % 4 := (Int.mul_ediv_add_emod w 4).symm
      have hj0 : 0 ≤ w % 4 := Int.emod_nonneg _ (by norm_num)
      have hj1 : w % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
      have hW0 : 0 ≤ w / 4 := Int.ediv_nonneg hw0 (by norm_num)
      have hW1 : w / 4 < 2 * K := by
        rw [Int.ediv_lt_iff_lt_mul (by norm_num)]
        linarith
      have hWK : w / 4 = K * ((w / 4) / K) + (w / 4) % K := (Int.mul_ediv_add_emod _ K).symm
      rcases hQ with h | h | h | h
      · exact absurd h hKM
      · -- residue `0`: a multiple of `D`
        rw [Finset.mem_union]
        left
        have hDdvd : D ∣ w / 4 := by
          rw [hWK, h, add_zero]
          exact Dvd.dvd.mul_right (⟨(M : ℤ), hDM.symm⟩ : D ∣ K) _
        obtain ⟨m', hm'⟩ := hDdvd
        have hm0 : 0 ≤ m' := by
          by_contra hneg
          push Not at hneg
          have : D * m' < 0 := mul_neg_of_pos_of_neg hDpos hneg
          linarith
        have hm1 : m' < 2 * M := by
          by_contra hge
          push Not at hge
          have : D * (2 * M) ≤ D * m' := mul_le_mul_of_nonneg_left hge hDpos.le
          have : D * (2 * M) = 2 * K := by rw [← hDM]; ring
          linarith
        rw [Finset.mem_image]
        refine ⟨(m'.toNat, (w % 4).toNat), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          omega
        · simp only
          rw [Int.toNat_of_nonneg hm0, Int.toNat_of_nonneg hj0]
          linarith
      · -- residue `K - 1`
        rw [Finset.mem_union]
        right
        set q := (w / 4) / K with hq
        have hq0 : 0 ≤ q := Int.ediv_nonneg hW0 hK.le
        have hq1 : q < 2 := by
          rw [hq, Int.ediv_lt_iff_lt_mul hK]
          linarith
        rw [Finset.mem_image]
        refine ⟨(q.toNat, (w % 4).toNat), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          omega
        · simp only
          rw [Int.toNat_of_nonneg hq0, Int.toNat_of_nonneg hj0]
          rw [h] at hWK
          linarith
      · -- residue divisible by `D`
        rw [Finset.mem_union]
        left
        have hDdvd : D ∣ w / 4 := by
          rw [hWK]
          exact dvd_add (Dvd.dvd.mul_right (⟨(M : ℤ), hDM.symm⟩ : D ∣ K) _) h
        obtain ⟨m', hm'⟩ := hDdvd
        have hm0 : 0 ≤ m' := by
          by_contra hneg
          push Not at hneg
          have : D * m' < 0 := mul_neg_of_pos_of_neg hDpos hneg
          linarith
        have hm1 : m' < 2 * M := by
          by_contra hge
          push Not at hge
          have : D * (2 * M) ≤ D * m' := mul_le_mul_of_nonneg_left hge hDpos.le
          have : D * (2 * M) = 2 * K := by rw [← hDM]; ring
          linarith
        rw [Finset.mem_image]
        refine ⟨(m'.toNat, (w % 4).toNat), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          omega
        · simp only
          rw [Int.toNat_of_nonneg hm0, Int.toNat_of_nonneg hj0]
          linarith
    calc ((Finset.Ico z0 (z0 + 8 * K)).filter (fun v => Q K M (((v - c) / 4) % K))).card
        ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le _ _
      _ ≤ (2 * M * 4) + (2 * 4) := by
          apply add_le_add
          · exact (Finset.card_image_le).trans (by simp)
          · exact (Finset.card_image_le).trans (by simp)
      _ = 8 * M + 8 := by ring

end CAD7

namespace CAD7

lemma mem_verts_of_mem_starTris {p : Node} {t : Tri} (h : t ∈ starTris p) : p ∈ verts t := by
  simp only [starTris, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [verts, QECDecodingHardness.AllThree.triangleVertices]

lemma verts_coords (f : Tri) : ∀ w ∈ verts f,
    (w.1 = f.2.1 ∨ w.1 = f.2.1 + 1) ∧ (w.2 = f.2.2 ∨ w.2 = f.2.2 + 1) := by
  intro w hw
  obtain ⟨c, u, v⟩ := f
  simp only [verts, QECDecodingHardness.AllThree.triangleVertices] at hw
  cases c
  · simp only [Bool.false_eq_true, if_false, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  · simp only [if_true, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp

lemma right_mem_verts (c : Bool) (u v : ℤ) : ((u + 1, v) : Node) ∈ verts ((c, (u, v)) : Tri) := by
  cases c <;> simp [verts, QECDecodingHardness.AllThree.triangleVertices]

lemma top_mem_verts (c : Bool) (u v : ℤ) : ((u, v + 1) : Node) ∈ verts ((c, (u, v)) : Tri) := by
  cases c <;> simp [verts, QECDecodingHardness.AllThree.triangleVertices]

lemma portal_QB (ℓ M m : ℕ) (A B : ℤ) (h : IsPortalTile ℓ M m A B) :
    Q (2 ^ (ℓ - 1 - m)) M (B % 2 ^ (ℓ - 1 - m)) := by
  obtain ⟨_, h2⟩ := h
  unfold Q
  rcases h2 with h | ⟨_, hB⟩ | ⟨_, hd⟩ | ⟨hB, _⟩
  · exact Or.inl h
  · rcases hB with hB | hB
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr (Or.inl hB))
  · exact Or.inr (Or.inr (Or.inr hd))
  · rcases hB with hB | hB
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr (Or.inl hB))

lemma portal_QA (ℓ M m : ℕ) (A B : ℤ) (h : IsPortalTile ℓ M m A B) :
    Q (2 ^ (ℓ - 1 - m)) M (A % 2 ^ (ℓ - 1 - m)) := by
  obtain ⟨_, h2⟩ := h
  unfold Q
  rcases h2 with h | ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, hd⟩
  · exact Or.inl h
  · rcases hA with hA | hA
    · exact Or.inr (Or.inl hA)
    · exact Or.inr (Or.inr (Or.inl hA))
  · rcases hA with hA | hA
    · exact Or.inr (Or.inl hA)
    · exact Or.inr (Or.inr (Or.inl hA))
  · exact Or.inr (Or.inr (Or.inr hd))

lemma ediv_eq_of_bounds (x d a : ℤ) (hd : 0 < d) (h1 : a * d ≤ x) (h2 : x < (a + 1) * d) :
    x / d = a := by
  have : x = (x - a * d) + d * a := by ring
  rw [this, Int.add_mul_ediv_left _ _ hd.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith)]
  ring

lemma bounds_of_ediv (x d a : ℤ) (hd : 0 < d) (h : x / d = a) : a * d ≤ x ∧ x < (a + 1) * d := by
  subst h
  exact ⟨Int.ediv_mul_le x hd.ne', Int.lt_ediv_add_one_mul_self x hd⟩

lemma straddle (X D : ℤ) (hD : 0 < D) (h : X / D ≠ (X + 1) / D) :
    X % D = D - 1 ∧ (X + 1) % D = 0 := by
  have h1 : X = D * (X / D) + X % D := (Int.mul_ediv_add_emod X D).symm
  have hr0 : 0 ≤ X % D := Int.emod_nonneg _ hD.ne'
  have hr1 : X % D < D := Int.emod_lt_of_pos _ hD
  by_cases hr : X % D + 1 < D
  · exfalso
    apply h
    have : (X + 1) / D = X / D := by
      rw [show X + 1 = (X % D + 1) + D * (X / D) by linarith, Int.add_mul_ediv_left _ _ hD.ne']
      rw [Int.ediv_eq_zero_of_lt (by linarith) hr, zero_add]
    exact this.symm
  · have hXD : X % D = D - 1 := by omega
    refine ⟨hXD, ?_⟩
    rw [show X + 1 = 0 + D * (X / D + 1) by linarith, Int.add_mul_emod_self_left]
    simp

/-- Two consecutive integers in `[z0, z0 + 2h)`, `z0 - c = 2h·a`, separated by a multiple of `h`
relative to `c`, straddle the midpoint. -/
lemma cross_mid (u c a h : ℤ) (hh : 0 < h) (hu1 : c + a * (2 * h) ≤ u)
    (hu2 : u + 1 < c + a * (2 * h) + 2 * h) (hne : (u - c) / h ≠ (u + 1 - c) / h) :
    u = c + a * (2 * h) + h - 1 := by
  obtain ⟨_, h0⟩ := straddle (u - c) h hh (by rwa [show u - c + 1 = u + 1 - c by ring])
  have hq : u - c + 1 = h * ((u - c + 1) / h) := by
    have := Int.mul_ediv_add_emod (u - c + 1) h
    rw [h0, add_zero] at this
    exact this.symm
  set j := (u - c + 1) / h with hj
  have hj1 : 2 * a < j := by
    by_contra hc
    push Not at hc
    have : h * j ≤ h * (2 * a) := mul_le_mul_of_nonneg_left hc hh.le
    nlinarith
  have hj2 : j < 2 * a + 2 := by
    by_contra hc
    push Not at hc
    have : h * (2 * a + 2) ≤ h * j := mul_le_mul_of_nonneg_left hc hh.le
    nlinarith
  have : j = 2 * a + 1 := by omega
  rw [this] at hq
  linarith

end CAD7

open Classical in
open CAD7 in
theorem solution (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ) (hM : IsPow2 M) (n : ℕ) (hn : n + 2 ≤ ℓ)
    (a b : ℤ) (ha : 0 ≤ a ∧ a < 2 ^ n) (hb : 0 ≤ b ∧ b < 2 ^ n) :
    ((trisMeeting (rhombusNodes ℓ o n a b)).filter
      (fun t => IsPortalErr ℓ o M n t ∧ ¬ IsBoundaryAtDepth ℓ o n t)).card ≤ 36 * (M + 1) := by
  set K : ℤ := 2 ^ (ℓ - 1 - (n + 1)) with hKdef
  have hKpos : 0 < K := by positivity
  have hh : (2 : ℤ) ^ (ℓ + 1 - (n + 1)) = 4 * K := by
    rw [hKdef, show ℓ + 1 - (n + 1) = (ℓ - 1 - (n + 1)) + 2 by omega, pow_add]
    ring
  have hs : (2 : ℤ) ^ (ℓ + 1 - n) = 8 * K := by
    rw [hKdef, show ℓ + 1 - n = (ℓ - 1 - (n + 1)) + 3 by omega, pow_add]
    ring
  have hRL : 8 * K * 2 ^ n = 2 * 2 ^ ℓ := by
    rw [← hs, ← pow_add, show ℓ + 1 - n + n = ℓ + 1 by omega, pow_succ]
    ring
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℤ, x0 = o.1 + a * (8 * K) := ⟨_, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ y0 : ℤ, y0 = o.2 + b * (8 * K) := ⟨_, rfl⟩
  -- nodes with coordinates in `R` lie in `R₀`
  have hRR0 : ∀ q : Node, x0 ≤ q.1 → q.1 < x0 + 8 * K → y0 ≤ q.2 → q.2 < y0 + 8 * K →
      InR0 ℓ o q := by
    intro q h1 h2 h3 h4
    have ha1 : a + 1 ≤ 2 ^ n := by linarith [ha.2]
    have hb1 : b + 1 ≤ 2 ^ n := by linarith [hb.2]
    have hxa : 8 * K * (a + 1) ≤ 8 * K * 2 ^ n := mul_le_mul_of_nonneg_left ha1 (by positivity)
    have hyb : 8 * K * (b + 1) ≤ 8 * K * 2 ^ n := mul_le_mul_of_nonneg_left hb1 (by positivity)
    have hxa0 : 0 ≤ a * (8 * K) := mul_nonneg ha.1 (by positivity)
    have hyb0 : 0 ≤ b * (8 * K) := mul_nonneg hb.1 (by positivity)
    refine ⟨by linarith, by nlinarith, by linarith, by nlinarith⟩
  -- facts about `M`
  have hMK : ¬ K ≤ (M : ℤ) → (K / (M : ℤ)) * M = K ∧ 0 < K / (M : ℤ) := by
    intro h
    obtain ⟨m, rfl⟩ := hM
    push_cast at h ⊢
    have hm : m ≤ ℓ - 1 - (n + 1) := by
      by_contra hc
      push Not at hc
      apply h
      rw [hKdef]
      exact pow_le_pow_right₀ (by norm_num) hc.le
    have hK2 : K = 2 ^ (ℓ - 1 - (n + 1) - m) * 2 ^ m := by
      rw [hKdef, ← pow_add]
      congr 1
      omega
    rw [hK2, Int.mul_ediv_cancel _ (by positivity)]
    exact ⟨rfl, by positivity⟩
  have hM1 : 1 ≤ M := by obtain ⟨m, rfl⟩ := hM; exact Nat.one_le_two_pow
  -- the candidate sets
  set VV : Finset ℤ := insert (y0 - 1)
    ((Finset.Ico y0 (y0 + 8 * K)).filter (fun v => Q K M (((v - o.2) / 4) % K))) with hVV
  set VH : Finset ℤ := insert (x0 - 1)
    ((Finset.Ico x0 (x0 + 8 * K)).filter (fun u => Q K M (((u - o.1) / 4) % K))) with hVH
  set TV : Finset Tri := ((Finset.univ : Finset Bool) ×ˢ VV).image
    (fun cv => (cv.1, (x0 + 4 * K - 1, cv.2))) with hTV
  set TH : Finset Tri := ((Finset.univ : Finset Bool) ×ˢ VH).image
    (fun cu => (cu.1, (cu.2, y0 + 4 * K - 1))) with hTH
  have hsub : (trisMeeting (rhombusNodes ℓ o n a b)).filter
      (fun t => IsPortalErr ℓ o M n t ∧ ¬ IsBoundaryAtDepth ℓ o n t) ⊆ TV ∪ TH := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨hmeet, ⟨hbd, hportal⟩, hnb⟩ := ht
    obtain ⟨p, hpR, hpt⟩ := Finset.mem_biUnion.mp hmeet
    have hpv : p ∈ verts t := mem_verts_of_mem_starTris hpt
    simp only [rhombusNodes, Finset.mem_product, Finset.mem_Ico, hs] at hpR
    obtain ⟨⟨hpx1, hpx2⟩, hpy1, hpy2⟩ := hpR
    have hpx1' : x0 ≤ p.1 := by rw [hx0]; linarith
    have hpy1' : y0 ≤ p.2 := by rw [hy0]; linarith
    have hpx2' : p.1 < x0 + 8 * K := by rw [hx0]; linarith
    have hpy2' : p.2 < y0 + 8 * K := by rw [hy0]; linarith
    have hpR0 : InR0 ℓ o p := hRR0 p hpx1' hpx2' hpy1' hpy2'
    have hidxp : rhombusIdx ℓ o n p = (a, b) := by
      simp only [rhombusIdx, hs, Prod.mk.injEq]
      exact ⟨ediv_eq_of_bounds _ _ _ (by positivity) (by linarith) (by linarith),
        ediv_eq_of_bounds _ _ _ (by positivity) (by linarith) (by linarith)⟩
    -- all `R₀`-nodes of `t` lie in `R`
    have hinR : ∀ q ∈ verts t, InR0 ℓ o q →
        x0 ≤ q.1 ∧ q.1 < x0 + 8 * K ∧ y0 ≤ q.2 ∧ q.2 < y0 + 8 * K := by
      intro q hq hqR0
      have hidxq : rhombusIdx ℓ o n q = (a, b) := by
        by_contra hne
        exact hnb ⟨p, hpv, q, hq, hpR0, hqR0, by rw [hidxp]; exact Ne.symm hne⟩
      simp only [rhombusIdx, hs, Prod.mk.injEq] at hidxq
      obtain ⟨hx1, hx2⟩ := bounds_of_ediv _ _ _ (by positivity) hidxq.1
      obtain ⟨hy1, hy2⟩ := bounds_of_ediv _ _ _ (by positivity) hidxq.2
      refine ⟨by rw [hx0]; linarith, by rw [hx0]; linarith, by rw [hy0]; linarith,
        by rw [hy0]; linarith⟩
    obtain ⟨p1, hp1, q1, hq1, hp1R0, hq1R0, hne⟩ := hbd
    obtain ⟨c, u, v⟩ := t
    have hp1c := verts_coords _ p1 hp1
    have hq1c := verts_coords _ q1 hq1
    have hpc := verts_coords _ p hpv
    simp only at hp1c hq1c hpc
    obtain ⟨hp1x1, hp1x2, hp1y1, hp1y2⟩ := hinR p1 hp1 hp1R0
    obtain ⟨hq1x1, hq1x2, hq1y1, hq1y2⟩ := hinR q1 hq1 hq1R0
    simp only [rhombusIdx, hh, ne_eq, Prod.mk.injEq, not_and_or] at hne
    rcases hne with hx | hy
    · -- crossing the vertical midline
      have hxne : (u - o.1) / (4 * K) ≠ (u + 1 - o.1) / (4 * K) := by
        intro heq
        apply hx
        rcases hp1c.1 with h1 | h1 <;> rcases hq1c.1 with h2 | h2 <;> rw [h1, h2] <;>
          first | rfl | exact heq | exact heq.symm
      have hu12 : x0 ≤ u ∧ u + 1 < x0 + 8 * K := by
        rcases hp1c.1 with h1 | h1 <;> rcases hq1c.1 with h2 | h2
        · exact (hx (by rw [h1, h2])).elim
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
        · exact (hx (by rw [h1, h2])).elim
      obtain ⟨hu1, hu2⟩ := hu12
      have hu : u = x0 + 4 * K - 1 := by
        have := cross_mid u o.1 a (4 * K) (by positivity) (by rw [hx0] at hu1; linarith)
          (by rw [hx0] at hu2; linarith) hxne
        rw [hx0]
        linarith
      subst hu
      rw [Finset.mem_union]
      left
      rw [hTV, Finset.mem_image]
      refine ⟨(c, v), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hv1 : y0 - 1 ≤ v := by rcases hpc.2 with h | h <;> linarith
      have hv2 : v < y0 + 8 * K := by rcases hpc.2 with h | h <;> linarith
      rw [hVV, Finset.mem_insert]
      rcases eq_or_lt_of_le hv1 with h | h
      · left
        exact h.symm
      · right
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by linarith, hv2⟩, ?_⟩
        have hmem := right_mem_verts c (x0 + 4 * K - 1) v
        have hR0 : InR0 ℓ o (x0 + 4 * K - 1 + 1, v) :=
          hRR0 _ (by simp only; linarith) (by simp only; linarith) (by simp only; linarith)
            (by simp only; exact hv2)
        have hpt := (hportal _ hmem hR0).2
        have := portal_QB ℓ M (n + 1) _ _ hpt
        simpa [tileIdx, ← hKdef] using this
    · -- crossing the horizontal midline
      have hyne : (v - o.2) / (4 * K) ≠ (v + 1 - o.2) / (4 * K) := by
        intro heq
        apply hy
        rcases hp1c.2 with h1 | h1 <;> rcases hq1c.2 with h2 | h2 <;> rw [h1, h2] <;>
          first | rfl | exact heq | exact heq.symm
      have hv12 : y0 ≤ v ∧ v + 1 < y0 + 8 * K := by
        rcases hp1c.2 with h1 | h1 <;> rcases hq1c.2 with h2 | h2
        · exact (hy (by rw [h1, h2])).elim
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
        · exact (hy (by rw [h1, h2])).elim
      obtain ⟨hv1, hv2⟩ := hv12
      have hv : v = y0 + 4 * K - 1 := by
        have := cross_mid v o.2 b (4 * K) (by positivity) (by rw [hy0] at hv1; linarith)
          (by rw [hy0] at hv2; linarith) hyne
        rw [hy0]
        linarith
      subst hv
      rw [Finset.mem_union]
      right
      rw [hTH, Finset.mem_image]
      refine ⟨(c, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hu1 : x0 - 1 ≤ u := by rcases hpc.1 with h | h <;> linarith
      have hu2 : u < x0 + 8 * K := by rcases hpc.1 with h | h <;> linarith
      rw [hVH, Finset.mem_insert]
      rcases eq_or_lt_of_le hu1 with h | h
      · left
        exact h.symm
      · right
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by linarith, hu2⟩, ?_⟩
        have hmem := top_mem_verts c u (y0 + 4 * K - 1)
        have hR0 : InR0 ℓ o (u, y0 + 4 * K - 1 + 1) :=
          hRR0 _ (by simp only; linarith) (by simp only; exact hu2) (by simp only; linarith)
            (by simp only; linarith)
        have hpt := (hportal _ hmem hR0).2
        have := portal_QA ℓ M (n + 1) _ _ hpt
        simpa [tileIdx, ← hKdef] using this
  have hVVc : VV.card ≤ 8 * M + 9 := by
    have := count_Q K M hKpos hMK y0 o.2 b (by rw [hy0]; ring)
    have h2 := Finset.card_insert_le (y0 - 1)
      ((Finset.Ico y0 (y0 + 8 * K)).filter (fun v => Q K M (((v - o.2) / 4) % K)))
    rw [hVV]
    omega
  have hVHc : VH.card ≤ 8 * M + 9 := by
    have := count_Q K M hKpos hMK x0 o.1 a (by rw [hx0]; ring)
    have h2 := Finset.card_insert_le (x0 - 1)
      ((Finset.Ico x0 (x0 + 8 * K)).filter (fun u => Q K M (((u - o.1) / 4) % K)))
    rw [hVH]
    omega
  have hTVc : TV.card ≤ 2 * VV.card := by
    rw [hTV]
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have hTHc : TH.card ≤ 2 * VH.card := by
    rw [hTH]
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  calc ((trisMeeting (rhombusNodes ℓ o n a b)).filter
        (fun t => IsPortalErr ℓ o M n t ∧ ¬ IsBoundaryAtDepth ℓ o n t)).card
      ≤ (TV ∪ TH).card := Finset.card_le_card hsub
    _ ≤ TV.card + TH.card := Finset.card_union_le _ _
    _ ≤ 36 * (M + 1) := by omega
