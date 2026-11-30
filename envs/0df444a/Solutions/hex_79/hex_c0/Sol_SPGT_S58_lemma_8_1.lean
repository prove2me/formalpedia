-- Prove2me | solution 1 for SPGT.S58.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:06:26.53786+00:00
-- url     : https://prove2.me/submissions/6c471a2f-6dd9-47d9-830d-1c530163ee12

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.RR
namespace S58c81
variable {W V : Type*}
structure RungFn (G : SimpleGraph V) (S : W → W → Set V) (N : W → Set V) (x y : W)
    (p : ℕ → V) (k : ℕ) : Prop where
  ip : IP G p k
  mem : ∀ i, i ≤ k → p i ∈ S x y
  nx : ∀ i, i ≤ k → (p i ∈ N x ↔ i = 0)
  ny : ∀ i, i ≤ k → (p i ∈ N y ↔ i = k)
theorem rungFn_of {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V} {x y : W}
    {L : List V} (h : IsRung G S N x y L) (d : V) :
    RungFn G S N x y (fun t => L.getD t d) (L.length - 1) := by
  obtain ⟨⟨hne, hnd, hadj⟩, hS, hN1, hN2⟩ := h
  have hlen : 0 < L.length := List.length_pos_iff.mpr hne
  have gd : ∀ i (hi : i ≤ L.length - 1), L.getD i d = L[i]'(by omega) := by
    intro i hi; rw [List.getD_eq_getElem]
  have hmem : ∀ i, i ≤ L.length - 1 → L.getD i d ∈ L := by
    intro i hi; rw [gd i hi]; exact List.getElem_mem _
  refine ⟨⟨?_, ?_⟩, fun i hi => hS _ (hmem i hi), ?_, ?_⟩
  · intro i j hi hj hij
    rw [gd i hi, gd j hj] at hij
    exact (hnd.getElem_inj_iff).mp hij
  · intro i j hi hj
    rw [gd i hi, gd j hj]
    have := hadj ⟨i, by omega⟩ ⟨j, by omega⟩
    simpa using this
  · intro i hi
    rw [hN1 _ (hmem i hi), gd i hi]
    constructor
    · intro h
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen, Option.some_inj] at h
      exact ((hnd.getElem_inj_iff).mp h).symm
    · intro h; subst h; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
  · intro i hi
    rw [hN2 _ (hmem i hi), gd i hi]
    constructor
    · intro h
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj] at h
      have := (hnd.getElem_inj_iff).mp h
      omega
    · intro h; subst h; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
theorem exists_out [Fintype W] [DecidableEq W] (T : Finset W) (hT : T.card < Fintype.card W) :
    ∃ t, t ∉ T := by
  by_contra h
  push Not at h
  have : T = Finset.univ := Finset.eq_univ_iff_forall.mpr h
  rw [this, Finset.card_univ] at hT
  omega
theorem nbr_avoid [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (T : Finset W) (hT : T.card ≤ 2) (x : W) (hx : x ∉ T) (t : W) (ht : t ∉ T) (hxt : x ≠ t) :
    ∃ w, J.Adj x w ∧ w ∉ T := by
  have hc := hJ.2 T hT
  have hx' : x ∈ ((↑T : Set W)ᶜ) := by simpa using hx
  have ht' : t ∈ ((↑T : Set W)ᶜ) := by simpa using ht
  obtain ⟨p⟩ := hc.preconnected ⟨x, hx'⟩ ⟨t, ht'⟩
  cases p with
  | nil => exact absurd rfl hxt
  | @cons _ w _ h _ =>
    refine ⟨w.1, h, ?_⟩
    have h2 := w.prop
    rw [Set.mem_compl_iff, Finset.mem_coe] at h2
    exact h2
theorem long_path [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (u v : W) (huv : J.Adj u v) :
    ∃ (m : ℕ) (w : ℕ → W), 3 ≤ m ∧ w 0 = v ∧ w m = u ∧
      (∀ i j, i ≤ m → j ≤ m → w i = w j → i = j) ∧ ∀ t, t < m → J.Adj (w t) (w (t + 1)) := by
  have h4 := hJ.1
  have huv' : u ≠ v := huv.ne
  obtain ⟨t1, ht1⟩ := exists_out ({u, v} : Finset W)
    (lt_of_le_of_lt (Finset.card_le_two) (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht1
  obtain ⟨a, hua, ha⟩ := nbr_avoid J hJ {v} (by simp) u (by simpa using huv') t1
    (by simpa using ht1.2) (Ne.symm ht1.1)
  simp only [Finset.mem_singleton] at ha
  obtain ⟨t2, ht2⟩ := exists_out ({u, a, v} : Finset W)
    (lt_of_le_of_lt (Finset.card_le_three) (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht2
  obtain ⟨b, hvb, hb⟩ := nbr_avoid J hJ {u, a} (Finset.card_le_two) v
    (by simp [Ne.symm huv', Ne.symm ha]) t2 (by simp [ht2.1, ht2.2.1])
    (Ne.symm ht2.2.2)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have hau : a ≠ u := (J.ne_of_adj hua).symm
  have hbv : b ≠ v := (J.ne_of_adj hvb).symm
  let T' : Finset W := Finset.univ \ {u, v}
  have hc := hJ.2 {u, v} Finset.card_le_two
  have hb' : b ∈ ((↑({u, v} : Finset W) : Set W)ᶜ) := by simp [hb.1, hbv]
  have ha' : a ∈ ((↑({u, v} : Finset W) : Set W)ᶜ) := by simp [hau, ha]
  have hreach : (Hgraph J T').Reachable b a := by
    have r := hc.preconnected ⟨b, hb'⟩ ⟨a, ha'⟩
    let φ : J.induce ((↑({u, v} : Finset W) : Set W)ᶜ) →g Hgraph J T' :=
      ⟨Subtype.val, fun {x y} h => ⟨h, by
        have := x.2; simpa [T'] using this, by have := y.2; simpa [T'] using this⟩⟩
    exact r.map φ
  obtain ⟨ℓ, q, hq, hq0, hqℓ, hqT⟩ := exists_induced_path J T' (by simp [T', hb.1, hbv])
    (by simp [T', hau, ha]) hreach
  have hℓ : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · subst h; exact absurd (hq0.symm.trans hqℓ) hb.2
    · exact h
  have hqT' : ∀ t, t ≤ ℓ → q t ≠ u ∧ q t ≠ v := by
    intro t ht
    have := hqT t ht
    simp only [T', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at this
    exact this
  let w : ℕ → W := fun t => if t = 0 then v else if t ≤ ℓ + 1 then q (t - 1) else u
  refine ⟨ℓ + 2, w, by omega, by simp [w], by simp [w], ?_, ?_⟩
  · intro i j hi hj hij
    simp only [w] at hij
    by_cases i0 : i = 0 <;> by_cases j0 : j = 0
    · omega
    · exfalso; rw [if_pos i0, if_neg j0] at hij
      split_ifs at hij with h
      · exact (hqT' _ (by omega)).2 hij.symm
      · exact huv' hij.symm
    · exfalso; rw [if_neg i0, if_pos j0] at hij
      split_ifs at hij with h
      · exact (hqT' _ (by omega)).2 hij
      · exact huv' hij
    · rw [if_neg i0, if_neg j0] at hij
      split_ifs at hij with h1 h2 h2
      · have := hq.inj (i - 1) (j - 1) (by omega) (by omega) hij; omega
      · exact absurd hij (hqT' _ (by omega)).1
      · exact absurd hij.symm (hqT' _ (by omega)).1
      · omega
  · intro t ht
    simp only [w]
    by_cases t0 : t = 0
    · subst t0; simp only [if_true, show ¬ (0 + 1 = 0) by omega, if_false,
        show 0 + 1 ≤ ℓ + 1 by omega, Nat.add_sub_cancel, hq0]
      exact hvb
    · simp only [if_neg t0, show ¬ (t + 1 = 0) by omega, show t ≤ ℓ + 1 by omega, if_true,
        if_false]
      split_ifs with tl
      · rw [show t + 1 - 1 = (t - 1) + 1 by omega]
        exact (hq.adj (t - 1) (t - 1 + 1) (by omega) (by omega)).mpr (Or.inl rfl)
      · rw [show t - 1 = ℓ by omega, hqℓ]
        exact hua.symm
theorem edisj {G : SimpleGraph V} {J : SimpleGraph W} {S : W → W → Set V} {N : W → Set V}
    (hS : IsStripSystem J G S N) (m : ℕ) (w : ℕ → W)
    (hinj : ∀ i j, i ≤ m → j ≤ m → w i = w j → i = j)
    (hadj : ∀ t, t < m → J.Adj (w t) (w (t + 1))) :
    ∀ i j, i < j → j < m → Disjoint (S (w i) (w (i + 1))) (S (w j) (w (j + 1))) := by
  intro i j hij hj
  apply hS.2.1 _ _ _ _ (hadj i (by omega)) (hadj j hj)
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · have := hinj i j (by omega) (by omega) h1; omega
  · have := hinj i (j + 1) (by omega) (by omega) h1
    have := hinj (i + 1) j (by omega) (by omega) h2
    omega
theorem build_Q {G : SimpleGraph V} {J : SimpleGraph W} {S : W → W → Set V} {N : W → Set V}
    (hS : IsStripSystem J G S N) (m : ℕ) (w : ℕ → W)
    (hinj : ∀ i j, i ≤ m → j ≤ m → w i = w j → i = j)
    (hadj : ∀ t, t < m → J.Adj (w t) (w (t + 1))) (d : V) :
    ∀ t', t' < m → ∃ (p : ℕ → V) (k : ℕ), IP G p k ∧ t' ≤ k ∧
      (∀ i, i ≤ k → ∃ j, j ≤ t' ∧ p i ∈ S (w j) (w (j + 1))) ∧
      (∀ i, i ≤ k → p i ∈ S (w 0) (w 1) → (p i ∈ N (w 0) ↔ i = 0)) ∧
      (∀ i, i ≤ k → p i ∈ S (w t') (w (t' + 1)) → (p i ∈ N (w (t' + 1)) ↔ i = k)) ∧
      p 0 ∈ S (w 0) (w 1) ∧ p k ∈ S (w t') (w (t' + 1)) := by
  have hS' := hS
  obtain ⟨s1, s2, s3, s4, s5, s6, Rs, hRs, -⟩ := hS
  have rf : ∀ t, t < m → RungFn G S N (w t) (w (t + 1))
      (fun s => (Rs (w t) (w (t + 1))).getD s d) ((Rs (w t) (w (t + 1))).length - 1) :=
    fun t ht => rungFn_of (hRs _ _ (hadj t ht)).1 d
  have ed := edisj hS' m w hinj hadj
  intro t'
  induction t' with
  | zero =>
    intro hm
    have r := rf 0 hm
    refine ⟨_, _, r.ip, Nat.zero_le _, fun i hi => ⟨0, le_refl _, r.mem i hi⟩,
      fun i hi _ => r.nx i hi, fun i hi _ => r.ny i hi, r.mem 0 (Nat.zero_le _),
      r.mem _ le_rfl⟩
  | succ t ih =>
    intro hm
    obtain ⟨p, k, hp, htk, I1, I2, I3, I5, I4⟩ := ih (by omega)
    have r := rf (t + 1) hm
    set kr := (Rs (w (t + 1)) (w (t + 1 + 1))).length - 1
    set rp := fun s => (Rs (w (t + 1)) (w (t + 1 + 1))).getD s d
    have dis : ∀ i, i ≤ k → p i ∉ S (w (t + 1)) (w (t + 1 + 1)) := by
      intro i hi hmem
      obtain ⟨j, hj, hpj⟩ := I1 i hi
      exact Set.disjoint_left.mp (ed j (t + 1) (by omega) hm) hpj hmem
    have hd : ∀ i j, i ≤ k → j ≤ kr → p i ≠ rp j := by
      intro i j hi hj h
      exact dis i hi (h ▸ r.mem j hj)
    have hc : ∀ i j, i ≤ k → j ≤ kr → (G.Adj (p i) (rp j) ↔ (i = k ∧ j = 0)) := by
      intro i j hi hj
      obtain ⟨jj, hjj, hpS⟩ := I1 i hi
      rcases Nat.lt_or_ge jj t with hlt | hge
      · 
        have hne : ¬ G.Adj (p i) (rp j) := by
          refine s5 (w jj) (w (jj + 1)) (w (t + 1)) (w (t + 1 + 1)) (hadj jj (by omega))
            (hadj (t + 1) hm) ?_ ?_ ?_ ?_ (p i) hpS (rp j) (r.mem j hj)
          all_goals intro h; have := hinj _ _ (by omega) (by omega) h; omega
        constructor
        · intro h; exact absurd h hne
        · rintro ⟨rfl, -⟩
          exact absurd hpS (Set.disjoint_left.mp (ed jj t hlt (by omega)).symm I4)
      · have hjt : jj = t := le_antisymm hjj hge
        subst hjt
        have hpS' : p i ∈ S (w (jj + 1)) (w jj) := by
          rw [← s1 _ _ (hadj jj (by omega))]; exact hpS
        rw [s6 (w (jj + 1)) (w jj) (w (jj + 1 + 1)) (hadj jj (by omega)).symm (hadj (jj + 1) hm)
          (fun h => by have := hinj _ _ (by omega) (by omega) h; omega) (p i) hpS' (rp j)
          (r.mem j hj), I3 i hi hpS, r.nx j hj]
    refine ⟨app p k rp, k + kr + 1, IP.append hp r.ip hd hc, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hik : i ≤ k
      · obtain ⟨j, hj, h⟩ := I1 i hik
        exact ⟨j, by omega, by rw [app_le hik]; exact h⟩
      · exact ⟨t + 1, le_rfl, by rw [app_gt (by omega)]; exact r.mem _ (by omega)⟩
    · intro i hi hmem
      by_cases hik : i ≤ k
      · rw [app_le hik] at hmem ⊢; exact I2 i hik hmem
      · rw [app_gt (by omega)] at hmem
        exact absurd hmem (Set.disjoint_left.mp (ed 0 (t + 1) (by omega) hm).symm (r.mem _ (by omega)))
    · intro i hi hmem
      by_cases hik : i ≤ k
      · rw [app_le hik] at hmem; exact absurd hmem (dis i hik)
      · rw [app_gt (by omega)] at hmem ⊢
        rw [r.ny _ (by omega)]; omega
    · rw [app_le (Nat.zero_le _)]; exact I5
    · rw [app_gt (by omega)]; exact r.mem _ (by omega)
theorem rung_even [Fintype W] [DecidableEq W] {G : SimpleGraph V} (hG : IsBerge G)
    {J : SimpleGraph W} {S : W → W → Set V} {N : W → Set V}
    (hS : IsStripSystem J G S N) (u v : W) (huv : J.Adj u v) (m' : ℕ) (w : ℕ → W)
    (hm : 2 ≤ m') (hw0 : w 0 = v) (hwm : w (m' + 1) = u)
    (hinj : ∀ i j, i ≤ m' + 1 → j ≤ m' + 1 → w i = w j → i = j)
    (hadj : ∀ t, t < m' + 1 → J.Adj (w t) (w (t + 1)))
    (Q : ℕ → V) (l : ℕ) (hQ : IP G Q l) (hl : m' ≤ l)
    (I1 : ∀ i, i ≤ l → ∃ j, j ≤ m' ∧ Q i ∈ S (w j) (w (j + 1)))
    (I2 : ∀ i, i ≤ l → Q i ∈ S (w 0) (w 1) → (Q i ∈ N (w 0) ↔ i = 0))
    (I3 : ∀ i, i ≤ l → Q i ∈ S (w m') (w (m' + 1)) → (Q i ∈ N (w (m' + 1)) ↔ i = l))
    (I5 : Q 0 ∈ S (w 0) (w 1)) (I4 : Q l ∈ S (w m') (w (m' + 1)))
    (R : List V) (hR : IsRung G S N u v R) (d : V) :
    Even (R.length + l + 1) := by
  have hS' := hS
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := hS'
  have r := rungFn_of hR d
  have hRpos : 1 ≤ R.length := List.length_pos_iff.mpr hR.1.1
  set k1 := R.length - 1
  set p := fun s => R.getD s d
  have ed := edisj hS (m' + 1) w hinj hadj
  have edu : ∀ j, j ≤ m' → Disjoint (S u v) (S (w j) (w (j + 1))) := by
    intro j hj
    apply s2 _ _ _ _ huv (hadj j (by omega))
    intro h
    rw [← hwm, ← hw0] at h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have := hinj _ _ (by omega) (by omega) h1; omega
    · have := hinj _ _ (by omega) (by omega) h1
      have := hinj _ _ (by omega) (by omega) h2
      omega
  have hd : ∀ i j, i ≤ k1 → j ≤ l → p i ≠ Q j := by
    intro i j hi hj h
    obtain ⟨jj, hjj, hq⟩ := I1 j hj
    exact Set.disjoint_left.mp (edu jj hjj) (r.mem i hi) (h ▸ hq)
  have hc : ∀ i j, i ≤ k1 → j ≤ l → (G.Adj (p i) (Q j) ↔ ((i = k1 ∧ j = 0) ∨ (i = 0 ∧ j = l))) := by
    intro i j hi hj
    obtain ⟨jj, hjj, hq⟩ := I1 j hj
    have not0 : jj ≠ 0 → j ≠ 0 := by
      rintro h1 rfl
      exact Set.disjoint_left.mp (ed 0 jj (by omega) (by omega)) I5 hq
    have notl : jj ≠ m' → j ≠ l := by
      rintro h1 rfl
      exact Set.disjoint_left.mp (ed jj m' (by omega) (by omega)) hq I4
    by_cases h0 : jj = 0
    · subst h0
      have hpv : p i ∈ S v u := by rw [← s1 _ _ huv]; exact r.mem i hi
      have hq' : Q j ∈ S v (w 1) := by rw [← hw0]; exact hq
      have hadj1 : J.Adj v (w 1) := by rw [← hw0]; exact hadj 0 (by omega)
      have hu1 : u ≠ w 1 := by
        rw [← hwm]; intro h; have := hinj _ _ (by omega) (by omega) h; omega
      rw [s6 v u (w 1) huv.symm hadj1 hu1 (p i) hpv (Q j) hq', r.ny i hi,
        show N v = N (w 0) by rw [hw0], I2 j hj hq]
      have := notl (by omega)
      constructor
      · intro h; exact Or.inl h
      · rintro (h | h)
        · exact h
        · exact absurd h.2 this
    · by_cases hm' : jj = m'
      · subst hm'
        have hq' : Q j ∈ S u (w jj) := by
          rw [← hwm, ← s1 _ _ (hadj jj (by omega))]; exact hq
        have hadj2 : J.Adj u (w jj) := by rw [← hwm]; exact (hadj jj (by omega)).symm
        have hv2 : v ≠ w jj := by
          rw [← hw0]; intro h; have := hinj _ _ (by omega) (by omega) h; omega
        rw [s6 u v (w jj) huv hadj2 hv2 (p i) (r.mem i hi) (Q j) hq', r.nx i hi,
          show N u = N (w (jj + 1)) by rw [hwm], I3 j hj hq]
        have := not0 h0
        constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · exact absurd h.2 this
          · exact h
      · have hne : ¬ G.Adj (p i) (Q j) := by
          refine s5 u v (w jj) (w (jj + 1)) huv (hadj jj (by omega)) ?_ ?_ ?_ ?_ (p i)
            (r.mem i hi) (Q j) hq
          · rw [← hwm]; intro h; have := hinj _ _ (by omega) (by omega) h; omega
          · rw [← hwm]; intro h; have := hinj _ _ (by omega) (by omega) h; omega
          · rw [← hw0]; intro h; have := hinj _ _ (by omega) (by omega) h; omega
          · rw [← hw0]; intro h; have := hinj _ _ (by omega) (by omega) h; omega
        have a1 := not0 h0
        have a2 := notl hm'
        constructor
        · intro h; exact absurd h hne
        · rintro (h | h)
          · exact absurd h.2 a1
          · exact absurd h.2 a2
  have hole := hole_of_append r.ip hQ hd hc (by omega)
  have hev := hole.even (fun L hL => hG.1 L hL)
  rw [show R.length + l + 1 = k1 + l + 2 by omega]
  exact hev
end S58c81
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (u v : W) (huv : J.Adj u v) (R₁ R₂ : List V) (h₁ : IsRung G S N u v R₁) (h₂ : IsRung G S N u v R₂) :
    R₁.length % 2 = R₂.length % 2 := by
  obtain ⟨m, w, hm, hw0, hwm, hinj, hadj⟩ := S58c81.long_path J hJ u v huv
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨d, -⟩ := List.exists_mem_of_ne_nil R₁ h₁.1.1
  obtain ⟨Q, l, hQ, hl, I1, I2, I3, I5, I4⟩ := S58c81.build_Q hS (m' + 1) w hinj hadj d m' (by omega)
  have e1 := S58c81.rung_even hG hS u v huv m' w (by omega) hw0 hwm hinj hadj Q l hQ hl I1 I2 I3 I5 I4
    R₁ h₁ d
  have e2 := S58c81.rung_even hG hS u v huv m' w (by omega) hw0 hwm hinj hadj Q l hQ hl I1 I2 I3 I5 I4
    R₂ h₂ d
  rw [Nat.even_iff] at e1 e2
  omega
