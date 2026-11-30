-- Prove2me | solution 1 for SPGT.S58a.exists_k4sub
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:13.992833+00:00
-- url     : https://prove2.me/submissions/270e673c-973f-4778-9a31-6c4d82bc2d6f

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_92.hex_70.Def_SPGT_S58a

open SPGT StrongPerfectGraph.Main SPGT.S58a

namespace S58aLib
variable {W : Type*}


theorem mem_tail_dropLast (L : List W) (t : ℕ) (h1 : 0 < t)
    (h2 : t + 1 < L.length) : L[t] ∈ L.tail.dropLast := by
  have hlt : t - 1 < L.tail.dropLast.length := by simp; omega
  have := List.getElem_mem hlt
  rw [List.getElem_dropLast, List.getElem_tail] at this
  simpa [Nat.sub_add_cancel h1] using this

theorem mem_interior_iff {L : List W} {z : W} :
    z ∈ L.tail.dropLast ↔ ∃ t, ∃ h : t + 1 < L.length, 0 < t ∧ L[t] = z := by
  constructor
  · intro hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    simp only [List.length_dropLast, List.length_tail] at hk
    refine ⟨k+1, by omega, by omega, ?_⟩
    simp [List.getElem_dropLast, List.getElem_tail]
  · rintro ⟨t, ht, h0, rfl⟩
    exact mem_tail_dropLast L t h0 ht

/-- a nodup list walk from reachability in an induced subgraph -/
theorem list_of_reach {G : SimpleGraph W} {X : Set W} {u v : X}
    (h : (G.induce X).Reachable u v) :
    ∃ S : List W, S.head? = some u.1 ∧ S.getLast? = some v.1 ∧ S.Nodup ∧ S.IsChain G.Adj ∧
      ∀ x ∈ S, x ∈ X := by
  classical
  obtain ⟨p⟩ := h
  let q := p.toPath
  refine ⟨q.1.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_map, List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.head_support]; rfl
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.getLast_support]; rfl
  · exact (List.nodup_map_iff Subtype.val_injective).mpr q.2.support_nodup
  · have := q.1.isChain_adj_support
    rw [List.isChain_map]
    exact this.imp (fun a b h => by simpa using h)
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact y.2

/-- shortest connection: from a nodup walk from `A` to `B` extract a path with interior outside `A ∪ B` -/
theorem first_hit {G : SimpleGraph W} (X A B : Set W) :
    ∀ (n : ℕ) (S : List W) (a b : W), S.length = n → S.head? = some a → S.getLast? = some b →
      a ∈ A → b ∈ B → S.Nodup → S.IsChain G.Adj → (∀ x ∈ S, x ∈ X) →
      ∃ S' : List W, ∃ a' b' : W, S'.head? = some a' ∧ S'.getLast? = some b' ∧ a' ∈ A ∧ b' ∈ B ∧
        S'.Nodup ∧ S'.IsChain G.Adj ∧ (∀ x ∈ S', x ∈ X) ∧ (∀ x ∈ S', x ∈ S) ∧
        ∀ z ∈ S'.tail.dropLast, z ∉ A ∧ z ∉ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S a b hlen hh hl ha hb hnd hc hX
  have hpos : 0 < S.length := by
    cases S with
    | nil => simp at hh
    | cons _ _ => simp
  by_cases hA : ∃ t, ∃ h : t + 1 < S.length, 0 < t ∧ S[t] ∈ A
  · obtain ⟨t, ht, h0, hta⟩ := hA
    obtain ⟨S', a', b', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      ih (S.drop t).length (by simp; omega) (S.drop t) S[t] b rfl
        (by rw [List.head?_drop, List.getElem?_eq_getElem (by omega)])
        (by rw [List.getLast?_drop, if_neg (by omega), hl]) hta hb
        (hnd.sublist (List.drop_sublist _ _)) (hc.drop t)
        (fun x hx => hX x (List.mem_of_mem_drop hx))
    exact ⟨S', a', b', h1, h2, h3, h4, h5, h6, h7, fun x hx => List.mem_of_mem_drop (h8 x hx), h9⟩
  by_cases hB : ∃ t, ∃ h : t + 1 < S.length, 0 < t ∧ S[t] ∈ B
  · obtain ⟨t, ht, h0, htb⟩ := hB
    obtain ⟨S', a', b', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      ih (S.take (t+1)).length (by simp; omega) (S.take (t+1)) a S[t] rfl
        (by rw [List.head?_take, if_neg (by omega), hh])
        (by rw [List.getLast?_take, if_neg (by omega)]; simp [List.getElem?_eq_getElem (show t < S.length by omega)])
        ha htb
        (hnd.sublist (List.take_sublist _ _)) (hc.take _)
        (fun x hx => hX x (List.mem_of_mem_take hx))
    exact ⟨S', a', b', h1, h2, h3, h4, h5, h6, h7, fun x hx => List.mem_of_mem_take (h8 x hx), h9⟩
  refine ⟨S, a, b, hh, hl, ha, hb, hnd, hc, hX, fun x hx => hx, fun z hz => ?_⟩
  obtain ⟨t, ht, h0, rfl⟩ := mem_interior_iff.mp hz
  exact ⟨fun h => hA ⟨t, ht, h0, h⟩, fun h => hB ⟨t, ht, h0, h⟩⟩



theorem interior_reverse (L : List W) : L.reverse.tail.dropLast = L.tail.dropLast.reverse := by
  rw [List.tail_reverse, List.dropLast_reverse, List.tail_dropLast]

theorem mem_trichotomy {L : List W} {z : W} (hz : z ∈ L) :
    L.head? = some z ∨ L.getLast? = some z ∨ z ∈ L.tail.dropLast := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hz
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · left; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem ht]
  · by_cases h1 : t + 1 < L.length
    · right; right
      have hlt : t - 1 < L.tail.dropLast.length := by simp; omega
      have := List.getElem_mem hlt
      rw [List.getElem_dropLast, List.getElem_tail] at this
      simpa [Nat.sub_add_cancel h0] using this
    · right; left
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 2; omega

theorem isTrackIn_reverse {J : SimpleGraph W} {L : List W} (h : IsTrackIn J L) :
    IsTrackIn J L.reverse := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, List.nodup_reverse.mpr h2, ?_⟩
  rw [List.isChain_reverse]
  exact h3.imp (fun a b h => h.symm)

theorem mkK4 {J : SimpleGraph W} (x : Fin 4 → W) (t : Fin 4 → Fin 4 → List W)
    (hx : Function.Injective x)
    (htr : ∀ i j : Fin 4, i < j → IsTrackIn J (t i j) ∧ (t i j).head? = some (x i) ∧
      (t i j).getLast? = some (x j))
    (hint : ∀ i j : Fin 4, i < j → ∀ z ∈ (t i j).tail.dropLast, ∀ k, z ≠ x k)
    (hdis : ∀ i j k l : Fin 4, i < j → k < l → (i ≠ k ∨ j ≠ l) →
      ∀ z ∈ (t i j).tail.dropLast, z ∉ (t k l).tail.dropLast) :
    IsK4Sub J x (fun i j => if i < j then t i j else (t j i).reverse) := by
  set T : Fin 4 → Fin 4 → List W := fun i j => if i < j then t i j else (t j i).reverse with hT
  have norm : ∀ u v : Fin 4, u ≠ v → ∃ i j, i < j ∧ s(u, v) = s(i, j) ∧
      (∀ z, z ∈ T u v ↔ z ∈ t i j) ∧
      (∀ z, z ∈ (T u v).tail.dropLast ↔ z ∈ (t i j).tail.dropLast) := by
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · refine ⟨u, v, h, rfl, fun z => ?_, fun z => ?_⟩ <;> simp [T, h]
    · refine ⟨v, u, h, Sym2.eq_swap, fun z => ?_, fun z => ?_⟩
      · simp [T, not_lt.mpr h.le]
      · simp only [T, if_neg (not_lt.mpr h.le), interior_reverse, List.mem_reverse]
  refine ⟨hx, fun u v huv => ?_, fun u v w y huv hwy hne z hz hz' => ?_⟩
  · rcases lt_or_gt_of_ne huv with h | h
    · have e1 : T u v = t u v := by simp [T, h]
      have e2 : T v u = (t u v).reverse := by simp [T, not_lt.mpr h.le]
      obtain ⟨h1, h2, h3⟩ := htr u v h
      refine ⟨by rw [e1]; exact h1, by rw [e1]; exact h2, by rw [e1]; exact h3,
        by rw [e1, e2], ?_⟩
      rw [e1]; rintro z hz ⟨k, rfl⟩; exact hint u v h _ hz k rfl
    · have e1 : T u v = (t v u).reverse := by simp [T, not_lt.mpr h.le]
      have e2 : T v u = t v u := by simp [T, h]
      obtain ⟨h1, h2, h3⟩ := htr v u h
      refine ⟨by rw [e1]; exact isTrackIn_reverse h1, by rw [e1, List.head?_reverse]; exact h3,
        by rw [e1, List.getLast?_reverse]; exact h2, by rw [e1, e2, List.reverse_reverse], ?_⟩
      rw [e1, interior_reverse]; rintro z hz ⟨k, rfl⟩
      exact hint v u h _ (List.mem_reverse.mp hz) k rfl
  · obtain ⟨i, j, hij, e, m1, i1⟩ := norm u v huv
    obtain ⟨k, l, hkl, e', m2, i2⟩ := norm w y hwy
    have hz1 := (i1 z).mp hz
    have hz2 := (m2 z).mp hz'
    have hpair : i ≠ k ∨ j ≠ l := by
      by_contra hc; push Not at hc; obtain ⟨rfl, rfl⟩ := hc; exact hne (e.trans e'.symm)
    rcases mem_trichotomy hz2 with h | h | h
    · rw [(htr k l hkl).2.1] at h; exact hint i j hij z hz1 k (Option.some_inj.mp h).symm
    · rw [(htr k l hkl).2.2] at h; exact hint i j hij z hz1 l (Option.some_inj.mp h).symm
    · exact hdis i j k l hij hkl hpair z hz1 h

theorem mkK4pos {J : SimpleGraph W} (pos : W → ℕ) (x : Fin 4 → W) (t : Fin 4 → Fin 4 → List W)
    (lo hi : Fin 4 → Fin 4 → ℕ) (hx : Function.Injective x)
    (htr : ∀ i j : Fin 4, i < j → IsTrackIn J (t i j) ∧ (t i j).head? = some (x i) ∧
      (t i j).getLast? = some (x j))
    (hI : ∀ i j : Fin 4, i < j → ∀ z ∈ (t i j).tail.dropLast, lo i j < pos z ∧ pos z < hi i j)
    (hX : ∀ i j k : Fin 4, i < j → ¬ (lo i j < pos (x k) ∧ pos (x k) < hi i j))
    (hD : ∀ i j k l : Fin 4, i < j → k < l → (i ≠ k ∨ j ≠ l) → ∀ n : ℕ,
      ¬ (lo i j < n ∧ n < hi i j ∧ lo k l < n ∧ n < hi k l)) :
    IsK4Sub J x (fun i j => if i < j then t i j else (t j i).reverse) := by
  refine mkK4 x t hx htr (fun i j hij z hz k hzk => ?_) (fun i j k l hij hkl hne z h1 h2 => ?_)
  · have := hI i j hij z hz; rw [hzk] at this; exact hX i j k hij this
  · have a1 := hI i j hij z h1; have a2 := hI k l hkl z h2
    exact hD i j k l hij hkl hne (pos z) ⟨a1.1, a1.2, a2.1, a2.2⟩

/-- in a degenerate subdivision, the four short tracks form one of the three 4-cycles of `K₄` -/
theorem degen_cases (f : Fin 4 → Fin 4 → Prop) (hf : ∀ i j, f i j → f j i)
    (h : ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      f a b ∧ f b c ∧ f c d ∧ f d a) :
    (f 0 1 ∧ f 1 2 ∧ f 2 3 ∧ f 0 3) ∨ (f 0 1 ∧ f 1 3 ∧ f 2 3 ∧ f 0 2) ∨
      (f 0 2 ∧ f 1 2 ∧ f 1 3 ∧ f 0 3) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩ := h
  have s1 := hf _ _ h1; have s2 := hf _ _ h2; have s3 := hf _ _ h3; have s4 := hf _ _ h4
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (try simp at hab hac had hbc hbd hcd) <;>
    first
    | exact Or.inl ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    | exact Or.inr (Or.inl ⟨‹_›, ‹_›, ‹_›, ‹_›⟩)
    | exact Or.inr (Or.inr ⟨‹_›, ‹_›, ‹_›, ‹_›⟩)



/-- the segment `L[a..b]` -/
def seg (L : List W) (a b : ℕ) : List W := (L.take (b + 1)).drop a

theorem seg_length {L : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    (seg L a b).length = b - a + 1 := by
  simp [seg]; omega

theorem seg_getElem {L : List W} {a b m : ℕ} (h : m < (seg L a b).length) :
    (seg L a b)[m] = L[a + m]'(by simp [seg] at h; omega) := by
  simp [seg]

theorem seg_head {L : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    (seg L a b).head? = some L[a] := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [seg_length hab hb]; omega),
    seg_getElem]; simp

theorem seg_last {L : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    (seg L a b).getLast? = some L[b] := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [seg_length hab hb]; omega),
    seg_getElem]
  congr 2; rw [seg_length hab hb]; omega

theorem seg_mem {L : List W} {a b : ℕ} {z : W} (hz : z ∈ seg L a b) :
    ∃ k, ∃ hk : k < L.length, L[k] = z ∧ a ≤ k ∧ k ≤ b := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hz
  have hm' := hm
  simp [seg] at hm'
  exact ⟨a + m, by omega, (seg_getElem hm).symm, by omega, by omega⟩

theorem seg_interior {L : List W} {a b : ℕ} {z : W} (hz : z ∈ (seg L a b).tail.dropLast) :
    ∃ k, ∃ hk : k < L.length, L[k] = z ∧ a < k ∧ k < b := by
  obtain ⟨m, hm, hm0, rfl⟩ := mem_interior_iff.mp hz
  have hm' := hm
  simp [seg] at hm'
  exact ⟨a + m, by omega, (seg_getElem _).symm, by omega, by omega⟩

theorem seg_nodup {L : List W} (h : L.Nodup) (a b : ℕ) : (seg L a b).Nodup :=
  (h.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)

theorem seg_chain {L : List W} {R : W → W → Prop} (h : L.IsChain R) (a b : ℕ) :
    (seg L a b).IsChain R := (h.take _).drop _

end S58aLib


open SPGT StrongPerfectGraph.Main SPGT.S58a S58aLib

namespace S58aEK
variable {W : Type*}

theorem three_nbrs [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J) (v : W) :
    ∃ a b c, J.Adj v a ∧ J.Adj v b ∧ J.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  by_contra hcon
  have hN : (J.neighborFinset v).card ≤ 2 := by
    by_contra h; push Not at h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
    simp only [SimpleGraph.mem_neighborFinset] at ha hb hc
    exact hcon ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  have : ∃ w, w ∉ J.neighborFinset v ∧ w ≠ v := by
    by_contra h; push Not at h
    have hsub : (Finset.univ : Finset W) ⊆ insert v (J.neighborFinset v) := by
      intro w _
      by_cases hw : w = v
      · simp [hw]
      · exact Finset.mem_insert_of_mem (by by_contra h'; exact hw (h w h'))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le v (J.neighborFinset v)
    have h3 := hJ.1
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨w, hw, hwv⟩ := this
  have hconn := hJ.2 (J.neighborFinset v) hN
  have hvX : v ∈ ((↑(J.neighborFinset v) : Set W)ᶜ) := by simp
  have hwX : w ∈ ((↑(J.neighborFinset v) : Set W)ᶜ) := by simpa using hw
  obtain ⟨S, hh, hl, -, hc, hX⟩ := list_of_reach (hconn.preconnected ⟨v, hvX⟩ ⟨w, hwX⟩)
  match S, hh, hl, hc, hX with
  | [], hh, _, _, _ => simp at hh
  | [x], hh, hl, _, _ =>
    simp at hh hl
    exact hwv (hl.symm.trans hh)
  | x :: y :: r, hh, _, hc, hX =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hxy : J.Adj x y := (List.isChain_cons_cons.mp hc).1
    have := hX y (by simp)
    simp at this
    exact this hxy

theorem longest [Fintype W] (J : SimpleGraph W) (hne : Nonempty W) :
    ∃ L : List W, L ≠ [] ∧ L.Nodup ∧ L.IsChain J.Adj ∧
      ∀ L' : List W, L'.Nodup → L'.IsChain J.Adj → L'.length ≤ L.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ L : List W, L.length = n ∧ L.Nodup ∧ L.IsChain J.Adj
  have hP1 : P 1 := ⟨[hne.some], rfl, by simp, List.isChain_singleton _⟩
  have hbound : ∀ L : List W, L.Nodup → L.length ≤ Fintype.card W := fun L h => h.length_le_card
  have h1c : 1 ≤ Fintype.card W := by
    have := hbound [hne.some] (by simp); simpa using this
  have hn : P (Nat.findGreatest P (Fintype.card W)) := Nat.findGreatest_spec h1c hP1
  have hge : 1 ≤ Nat.findGreatest P (Fintype.card W) := Nat.le_findGreatest h1c hP1
  obtain ⟨L, hlen, hnd, hc⟩ := hn
  refine ⟨L, ?_, hnd, hc, fun L' h1 h2 => ?_⟩
  · intro h; rw [h] at hlen; simp at hlen; omega
  · rw [hlen]; exact Nat.le_findGreatest (hbound L' h1) ⟨L', rfl, h1, h2⟩

def ekLo (α i β j : ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![0, 0, 0, β], ![0, 0, α, i], ![0, 0, 0, j], ![0, 0, 0, 0]]

def ekHi (α i β j len : ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![0, 1, α, j + 1], ![0, 0, i, β], ![0, 0, 0, len + 1], ![0, 0, 0, 0]]

theorem ek_arith (α i β j len : ℕ) (h1 : 1 ≤ α) (h2 : α < i) (h3 : i < β) (h4 : β ≤ j) :
    (∀ p q k : Fin 4, p < q → ¬ (ekLo α i β j p q < ![0, i, α, β] k ∧
      ![0, i, α, β] k < ekHi α i β j len p q)) ∧
    (∀ p q r u : Fin 4, p < q → r < u → (p ≠ r ∨ q ≠ u) → ∀ n : ℕ,
      ¬ (ekLo α i β j p q < n ∧ n < ekHi α i β j len p q ∧ ekLo α i β j r u < n ∧
        n < ekHi α i β j len r u)) := by
  constructor
  · intro p q k hpq
    fin_cases p <;> fin_cases q <;> fin_cases k <;> simp [ekLo, ekHi] at hpq ⊢ <;> omega
  · intro p q r u hpq hru hne n
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases u <;>
      simp [ekLo, ekHi] at hpq hru hne ⊢ <;> omega

end S58aEK

open S58aEK in
theorem solution {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W)
    (hJ : IsThreeConn J) : ∃ (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W), IsK4Sub J φ T := by
  classical
  have hne : Nonempty W := by
    have := hJ.1; exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨L, hL0, hnd, hc, hmax⟩ := longest J hne
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL0
  have inj : ∀ k1 k2 (h1 : k1 < L.length) (h2 : k2 < L.length), L[k1] = L[k2] → k1 = k2 :=
    fun k1 k2 h1 h2 h => hnd.getElem_inj_iff.mp h
  have hnb : ∀ u, J.Adj L[0] u → ∃ k, ∃ hk : k < L.length, L[k] = u ∧ 0 < k := by
    intro u hu
    by_cases hm : u ∈ L
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
      refine ⟨k, hk, rfl, Nat.pos_of_ne_zero (fun h => ?_)⟩
      subst h; exact hu.ne rfl
    · exfalso
      have := hmax (u :: L) (List.nodup_cons.mpr ⟨hm, hnd⟩) (by
        refine List.isChain_cons.mpr ⟨fun y hy => ?_, hc⟩
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hy
        rw [← Option.some_inj.mp hy]; exact hu.symm)
      simp at this
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := three_nbrs hJ L[0]
  obtain ⟨ka, hka, rfl, ka0⟩ := hnb a ha
  obtain ⟨kb, hkb, rfl, kb0⟩ := hnb b hb
  obtain ⟨kc, hkc, rfl, kc0⟩ := hnb c hc'
  have hab' : ka ≠ kb := fun h => hab (by subst h; rfl)
  have hac' : ka ≠ kc := fun h => hac (by subst h; rfl)
  have hbc' : kb ≠ kc := fun h => hbc (by subst h; rfl)
  obtain ⟨i, j, hi, hij, hi', hj, hvi, hvj⟩ : ∃ i j, 2 ≤ i ∧ i < j ∧ ∃ hi' : i < L.length,
      ∃ hj : j < L.length, J.Adj L[0] L[i] ∧ J.Adj L[0] L[j] := by
    have key : ∀ p q (hp : p < L.length) (hq : q < L.length), 2 ≤ p → p < q →
        J.Adj L[0] L[p] → J.Adj L[0] L[q] → ∃ i j, 2 ≤ i ∧ i < j ∧ ∃ hi' : i < L.length,
          ∃ hj : j < L.length, J.Adj L[0] L[i] ∧ J.Adj L[0] L[j] :=
      fun p q hp hq h2 hpq h3 h4 => ⟨p, q, h2, hpq, hp, hq, h3, h4⟩
    rcases lt_trichotomy ka kb with h1 | h1 | h1 <;>
    rcases lt_trichotomy ka kc with h2 | h2 | h2 <;>
    rcases lt_trichotomy kb kc with h3 | h3 | h3 <;>
    first
    | omega
    | exact key _ _ hkb hkc (by omega) (by omega) hb hc'
    | exact key _ _ hkc hkb (by omega) (by omega) hc' hb
    | exact key _ _ hka hkc (by omega) (by omega) ha hc'
    | exact key _ _ hkc hka (by omega) (by omega) hc' ha
    | exact key _ _ hka hkb (by omega) (by omega) ha hb
    | exact key _ _ hkb hka (by omega) (by omega) hb ha
  -- connectivity after removing L[0], L[i]
  have hS2 : ({L[0], L[i]} : Finset W).card ≤ 2 := Finset.card_le_two
  have hconn := hJ.2 _ hS2
  have h1X : L[1] ∈ ((↑({L[0], L[i]} : Finset W) : Set W)ᶜ) := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact ⟨fun h => by have := inj _ _ _ _ h; omega, fun h => by have := inj _ _ _ _ h; omega⟩
  have hjX : L[j] ∈ ((↑({L[0], L[i]} : Finset W) : Set W)ᶜ) := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact ⟨fun h => by have := inj _ _ _ _ h; omega, fun h => by have := inj _ _ _ _ h; omega⟩
  obtain ⟨S0, hh0, hl0, hnd0, hc0, hX0⟩ :=
    list_of_reach (hconn.preconnected ⟨L[1], h1X⟩ ⟨L[j], hjX⟩)
  let A : Set W := {z | ∃ k, ∃ hk : k < L.length, L[k] = z ∧ 1 ≤ k ∧ k < i}
  let B : Set W := {z | ∃ k, ∃ hk : k < L.length, L[k] = z ∧ i < k ∧ k ≤ j}
  obtain ⟨S', a', b', hh', hl', ha', hb', hnd', hcS, hX', -, hint'⟩ :=
    first_hit (G := J) _ A B S0.length S0 L[1] L[j] rfl hh0 hl0
      ⟨1, by omega, rfl, le_rfl, by omega⟩ ⟨j, hj, rfl, hij, le_rfl⟩ hnd0 hc0 hX0
  obtain ⟨α, hα, rfl, hα1, hαi⟩ := ha'
  obtain ⟨β, hβ, rfl, hβi, hβj⟩ := hb'
  have pos_get : ∀ k (hk : k < L.length), L.idxOf L[k] = k := fun k hk => hnd.idxOf_getElem k hk
  -- the six tracks
  let t01 : List W := [L[0], L[i]]
  let t02 : List W := seg L 0 α
  let t03 : List W := L[0] :: (seg L β j).reverse
  let t12 : List W := (seg L α i).reverse
  let t13 : List W := seg L i β
  let x : Fin 4 → W := ![L[0], L[i], L[α], L[β]]
  let t : Fin 4 → Fin 4 → List W :=
    ![![[], t01, t02, t03], ![[], [], t12, t13], ![[], [], [], S'], ![[], [], [], []]]
  let lo : Fin 4 → Fin 4 → ℕ := ekLo α i β j
  let hi : Fin 4 → Fin 4 → ℕ := ekHi α i β j L.length
  have segne : ∀ a b, a ≤ b → b < L.length → seg L a b ≠ [] := by
    intro a b hab hb h
    have := seg_length hab hb; rw [h] at this; simp at this
  -- interval facts
  have I02 : ∀ z ∈ t02.tail.dropLast, 0 < L.idxOf z ∧ L.idxOf z < α := by
    intro z hz
    obtain ⟨k, hk, rfl, h1, h2⟩ := seg_interior hz
    rw [pos_get]; omega
  have I03 : ∀ z ∈ t03.tail.dropLast, β < L.idxOf z ∧ L.idxOf z < j + 1 := by
    intro z hz
    simp only [t03, List.tail_cons, List.dropLast_reverse, List.mem_reverse] at hz
    have hz' : z ∈ seg L (β + 1) j := by
      simp only [seg, List.tail_drop] at hz ⊢; exact hz
    obtain ⟨k, hk, rfl, h1, h2⟩ := seg_mem hz'
    rw [pos_get]; omega
  have I12 : ∀ z ∈ t12.tail.dropLast, α < L.idxOf z ∧ L.idxOf z < i := by
    intro z hz
    simp only [t12, interior_reverse, List.mem_reverse] at hz
    obtain ⟨k, hk, rfl, h1, h2⟩ := seg_interior hz
    rw [pos_get]; omega
  have I13 : ∀ z ∈ t13.tail.dropLast, i < L.idxOf z ∧ L.idxOf z < β := by
    intro z hz
    obtain ⟨k, hk, rfl, h1, h2⟩ := seg_interior hz
    rw [pos_get]; omega
  have I23 : ∀ z ∈ S'.tail.dropLast, j < L.idxOf z ∧ L.idxOf z < L.length + 1 := by
    intro z hz
    have hle : L.idxOf z ≤ L.length := List.idxOf_le_length
    refine ⟨?_, by omega⟩
    by_contra hcon
    have hzL : z ∈ L := by
      by_contra hn; rw [List.idxOf_eq_length hn] at hcon; omega
    have hk := List.idxOf_lt_length_of_mem hzL
    have hzk : L[L.idxOf z] = z := List.getElem_idxOf hk
    obtain ⟨nA, nB⟩ := hint' z hz
    have hzX := hX' z (List.mem_of_mem_tail (List.mem_of_mem_dropLast hz))
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hzX
    rcases Nat.lt_or_ge (L.idxOf z) 1 with h0 | h0
    · exact hzX.1 (by rw [← hzk]; congr 1; omega)
    · rcases Nat.lt_or_ge (L.idxOf z) i with h1 | h1
      · exact nA ⟨_, hk, hzk, h0, h1⟩
      · rcases Nat.lt_or_ge i (L.idxOf z) with h2 | h2
        · exact nB ⟨_, hk, hzk, h2, by omega⟩
        · exact hzX.2 (by rw [← hzk]; congr 1; omega)
  have hI : ∀ p q : Fin 4, p < q → ∀ z ∈ (t p q).tail.dropLast,
      lo p q < L.idxOf z ∧ L.idxOf z < hi p q := by
    intro p q hpq z hz
    fin_cases p <;> fin_cases q <;> simp at hpq <;> simp only [lo, hi, ekLo, ekHi] <;> simp
    · simp [t, t01] at hz
    · exact I02 z hz
    · have := I03 z hz; omega
    · exact I12 z hz
    · exact I13 z hz
    · have := I23 z hz; omega
  have hxpos : ∀ k : Fin 4, L.idxOf (x k) = ![0, i, α, β] k := by
    intro k; fin_cases k <;> simp [x, pos_get]
  have hx : Function.Injective x := by
    intro p q hpq
    have := congrArg L.idxOf hpq
    rw [hxpos, hxpos] at this
    fin_cases p <;> fin_cases q <;> simp at this ⊢ <;> omega
  -- track facts
  have f01 : IsTrackIn J t01 ∧ t01.head? = some (x 0) ∧ t01.getLast? = some (x 1) := by
    refine ⟨⟨by simp [t01], ?_, ?_⟩, rfl, rfl⟩
    · simp only [t01, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      intro h; have := inj _ _ _ _ h; omega
    · exact List.isChain_pair.mpr hvi
  have f02 : IsTrackIn J t02 ∧ t02.head? = some (x 0) ∧ t02.getLast? = some (x 2) :=
    ⟨⟨segne _ _ (by omega) hα, seg_nodup hnd _ _, seg_chain hc _ _⟩,
      seg_head (by omega) hα, seg_last (by omega) hα⟩
  have f03 : IsTrackIn J t03 ∧ t03.head? = some (x 0) ∧ t03.getLast? = some (x 3) := by
    have hr : (seg L β j).reverse.head? = some L[j] := by
      rw [List.head?_reverse, seg_last (by omega) hj]
    refine ⟨⟨by simp [t03], ?_, ?_⟩, rfl, ?_⟩
    · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_reverse.mpr (seg_nodup hnd _ _)⟩
      obtain ⟨k, hk, hk', h1, -⟩ := seg_mem (List.mem_reverse.mp h)
      have := inj _ _ _ _ hk'; omega
    · refine List.isChain_cons.mpr ⟨fun y hy => ?_, ?_⟩
      · rw [hr] at hy; rw [← Option.some_inj.mp hy]; exact hvj
      · rw [List.isChain_reverse]; exact (seg_chain hc _ _).imp (fun a b h => h.symm)
    · have hne : (seg L β j).reverse ≠ [] := by simpa using segne _ _ hβj hj
      rw [List.getLast?_cons, List.getLast?_reverse, seg_head hβj hj]
      rfl
  have f12 : IsTrackIn J t12 ∧ t12.head? = some (x 1) ∧ t12.getLast? = some (x 2) :=
    ⟨isTrackIn_reverse ⟨segne _ _ (by omega) hi', seg_nodup hnd _ _, seg_chain hc _ _⟩,
      by rw [List.head?_reverse, seg_last (by omega) hi']; rfl, by
        rw [List.getLast?_reverse, seg_head (by omega) hi']; rfl⟩
  have f13 : IsTrackIn J t13 ∧ t13.head? = some (x 1) ∧ t13.getLast? = some (x 3) :=
    ⟨⟨segne _ _ (by omega) hβ, seg_nodup hnd _ _, seg_chain hc _ _⟩,
      seg_head (by omega) hβ, seg_last (by omega) hβ⟩
  have f23 : IsTrackIn J S' ∧ S'.head? = some (x 2) ∧ S'.getLast? = some (x 3) :=
    ⟨⟨fun h => by simp [h] at hh', hnd', hcS⟩, hh', hl'⟩
  obtain ⟨ar1, ar2⟩ := ek_arith α i β j L.length hα1 hαi hβi hβj
  refine ⟨x, _, mkK4pos L.idxOf x t lo hi hx ?_ hI ?_ ar2⟩
  · intro p q hpq
    fin_cases p <;> fin_cases q <;> simp at hpq
    · exact f01
    · exact f02
    · exact f03
    · exact f12
    · exact f13
    · exact f23
  · intro p q k hpq
    rw [hxpos]; exact ar1 p q k hpq
