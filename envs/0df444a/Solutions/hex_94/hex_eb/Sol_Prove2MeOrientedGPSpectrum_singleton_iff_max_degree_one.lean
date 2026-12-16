-- Prove2me | solution 1 for Prove2MeOrientedGPSpectrum.singleton_iff_max_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T19:53:51.123361+00:00
-- url     : https://prove2.me/submissions/69df0f32-a1c4-406d-b20a-377a2d2cca60

import Definitions.hex_9d.hex_a7.Def_Prove2MeOrientedGPSpectrum
import Mathlib

set_option linter.unusedSectionVars false

namespace OGPSol

open Prove2MeOrientedGPSpectrum Finset

variable {V : Type*}

/-! ### Inductive walks with length -/

inductive WN (E : V → V → Prop) : V → V → ℕ → Prop
  | nil (u : V) : WN E u u 0
  | cons {u x v : V} {n : ℕ} : E u x → WN E x v n → WN E u v (n + 1)

theorem walk_to_WN (E : V → V → Prop) :
    ∀ (n : ℕ) (u v : V), Walk E u v n → WN E u v n := by
  intro n
  induction n with
  | zero =>
    rintro u v ⟨w, h0, hl, -⟩
    have : u = v := by rw [← h0, ← hl]; rfl
    subst this
    exact WN.nil u
  | succ n ih =>
    rintro u v ⟨w, h0, hl, hs⟩
    refine WN.cons (x := w 1) ?_ ?_
    · have := hs 0
      rw [← h0]
      simpa using this
    · apply ih
      refine ⟨fun i => w i.succ, by simp, ?_, ?_⟩
      · show w (Fin.last n).succ = v
        rw [Fin.succ_last]; exact hl
      · intro i
        have := hs i.succ
        rw [← Fin.succ_castSucc] at this
        exact this

theorem WN_to_walk (E : V → V → Prop) {u v : V} {n : ℕ} (h : WN E u v n) : Walk E u v n := by
  induction h with
  | nil u => exact ⟨fun _ => u, rfl, rfl, fun i => i.elim0⟩
  | @cons u x v n hux _ ih =>
    obtain ⟨w, h0, hl, hs⟩ := ih
    refine ⟨Fin.cons u w, rfl, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hl
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one]
        rw [show (1 : Fin (n + 2)) = Fin.succ 0 from rfl, Fin.cons_succ, h0]
        exact hux
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hs j

theorem walk_iff (E : V → V → Prop) (u v : V) (n : ℕ) : Walk E u v n ↔ WN E u v n :=
  ⟨walk_to_WN E n u v, WN_to_walk E⟩

theorem WN.append {E : V → V → Prop} {a b c : V} {m n : ℕ} (h1 : WN E a b m) (h2 : WN E b c n) :
    WN E a c (m + n) := by
  induction h1 with
  | nil u => simpa using h2
  | @cons u x v k hux _ ih =>
    have := WN.cons hux (ih h2)
    rwa [show k + n + 1 = k + 1 + n by omega] at this

theorem WN.zero_eq {E : V → V → Prop} {a b : V} (h : WN E a b 0) : a = b := by
  cases h; rfl

theorem WN.snoc_inv {E : V → V → Prop} :
    ∀ {m : ℕ} {a b : V}, WN E a b (m + 1) → ∃ p, WN E a p m ∧ E p b := by
  intro m
  induction m with
  | zero =>
    intro a b h
    cases h with
    | cons hax hxb =>
      have := hxb.zero_eq
      subst this
      exact ⟨a, WN.nil a, hax⟩
  | succ m ih =>
    intro a b h
    cases h with
    | cons hax hxb =>
      obtain ⟨p, hp, hpb⟩ := ih hxb
      exact ⟨p, WN.cons hax hp, hpb⟩

theorem WN.first_inv {E : V → V → Prop} {n : ℕ} {a b : V} (h : WN E a b (n + 1)) :
    ∃ q, E a q ∧ WN E q b n := by
  cases h with
  | cons hax hxb => exact ⟨_, hax, hxb⟩

theorem WN.pos_of_ne {E : V → V → Prop} {n : ℕ} {a b : V} (h : WN E a b n) (hab : a ≠ b) :
    ∃ k, n = k + 1 := by
  cases n with
  | zero => exact absurd h.zero_eq hab
  | succ k => exact ⟨k, rfl⟩

/-! ### The easy direction -/

theorem gp_eq_card [Fintype V] (E : V → V → Prop) (h : IsGP E univ) : gp E = Fintype.card V := by
  unfold gp
  apply IsGreatest.csSup_eq
  refine ⟨⟨univ, h, card_univ.symm⟩, ?_⟩
  rintro n ⟨S, -, rfl⟩
  exact card_le_univ S

theorem all_gp [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v u w : V, G.Adj v u → G.Adj v w → u = w)
    (E : V → V → Prop) (hE : Orientation G E) : IsGP E univ := by
  intro u _ v _ w _ huv huw hvw hex
  obtain ⟨m, n, h1, h2, -⟩ := hex
  rw [walk_iff] at h1 h2
  obtain ⟨m', rfl⟩ := h1.pos_of_ne huv
  obtain ⟨n', rfl⟩ := h2.pos_of_ne hvw
  obtain ⟨p, -, hpv⟩ := h1.snoc_inv
  obtain ⟨q, hvq, -⟩ := h2.first_inv
  have hadj1 : G.Adj v p := G.adj_symm ((hE p v).1.2 (Or.inl hpv))
  have hadj2 : G.Adj v q := (hE v q).1.2 (Or.inl hvq)
  have hpq := hdeg v p q hadj1 hadj2
  subst hpq
  exact (hE p v).2 ⟨hpv, hvq⟩

/-! ### Path partitions -/

section Paths

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Path-partition data on `R`: blocks are paths listed by position; an endpoint of a block
only sees vertices of blocks with larger or equal number. -/
structure PD (R : Finset V) where
  blk : V → ℕ
  pos : V → ℕ
  blk_le : ∀ x ∈ R, blk x ≤ R.card
  inj : ∀ x ∈ R, ∀ y ∈ R, blk x = blk y → pos x = pos y → x = y
  pred : ∀ x ∈ R, 0 < pos x → ∃ y ∈ R, blk y = blk x ∧ pos y + 1 = pos x ∧ G.Adj y x
  endpt : ∀ x ∈ R, (pos x = 0 ∨ ¬ ∃ y ∈ R, blk y = blk x ∧ pos y = pos x + 1) →
    ∀ y ∈ R, G.Adj x y → blk x ≤ blk y

def MaxPath (R : Finset V) (P : List V) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj ∧ (∀ x ∈ P, x ∈ R) ∧
  ∀ x, (P.head? = some x ∨ P.getLast? = some x) → ∀ y ∈ R, G.Adj x y → y ∈ P

omit [Fintype V] [DecidableEq V] in
theorem get_of_idx {P : List V} [DecidableEq V] {x : V} {j : ℕ} (hj : P.idxOf x = j)
    (hjl : j < P.length) : P[j] = x := by
  subst hj
  exact List.getElem_idxOf hjl

theorem exists_maxPath (R : Finset V) (Q : List V → Prop)
    (hQ : ∀ P x, Q P → P ≠ [] → x ∉ P → Q (x :: P) ∧ Q (P ++ [x])) :
    ∀ k (P : List V), Fintype.card V - P.length = k → P ≠ [] → P.Nodup → P.IsChain G.Adj →
      (∀ x ∈ P, x ∈ R) → Q P → ∃ P', MaxPath G R P' ∧ Q P' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P hk hne hnd hch hR hq
  by_cases hmax : ∀ x, (P.head? = some x ∨ P.getLast? = some x) → ∀ y ∈ R, G.Adj x y → y ∈ P
  · exact ⟨P, ⟨hne, hnd, hch, hR, hmax⟩, hq⟩
  · push Not at hmax
    obtain ⟨x, hx, y, hyR, hxy, hyP⟩ := hmax
    have hlen : P.length < Fintype.card V := by
      have hsub : P.toFinset ⊂ univ :=
        ⟨subset_univ _, fun h => hyP (List.mem_toFinset.1 (h (mem_univ y)))⟩
      have := card_lt_card hsub
      rwa [card_univ, List.toFinset_card_of_nodup hnd] at this
    obtain ⟨hq1, hq2⟩ := hQ P y hq hne hyP
    rcases hx with hx | hx
    · refine ih _ (by simp only [List.length_cons]; omega) (y :: P) rfl (List.cons_ne_nil _ _)
        (List.nodup_cons.2 ⟨hyP, hnd⟩) ?_ ?_ hq1
      · rw [List.isChain_cons]
        refine ⟨fun z hz => ?_, hch⟩
        rw [hx] at hz
        simp only [Option.mem_def, Option.some.injEq] at hz
        subst hz
        exact G.adj_symm hxy
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hyR
        · exact hR z hz
    · refine ih _ (by simp only [List.length_append, List.length_singleton]; omega) (P ++ [y]) rfl
        (by simp) ?_ ?_ ?_ hq2
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton y, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        rintro rfl
        exact hyP ha
      · refine List.IsChain.append hch (List.isChain_singleton y) (fun a ha b hb => ?_)
        rw [hx] at ha
        simp only [Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb
        exact hxy
      · intro z hz
        rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hR z hz
        · exact hyR

theorem combine (R : Finset V) (P : List V) (hP : MaxPath G R P)
    (D : PD G (R \ P.toFinset)) :
    ∃ D' : PD G R, ∀ x ∈ P, D'.blk x = R.card ∧ D'.pos x = P.idxOf x := by
  obtain ⟨hne, hnd, hch, hPR, hmax⟩ := hP
  have hDlt : ∀ x ∈ R, x ∉ P → D.blk x < R.card := by
    intro x hx hxP
    have h1 := D.blk_le x (by simp [hx, hxP])
    have h2 : (R \ P.toFinset).card < R.card := by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil P hne
      apply card_lt_card
      refine ⟨sdiff_subset, fun h => ?_⟩
      have := h (hPR p hp)
      simp [hp] at this
    omega
  let blk : V → ℕ := fun x => if x ∈ P then R.card else D.blk x
  let pos : V → ℕ := fun x => if x ∈ P then P.idxOf x else D.pos x
  refine ⟨⟨blk, pos, ?_, ?_, ?_, ?_⟩, fun x hx => by simp [blk, pos, hx]⟩
  · intro x hx
    by_cases hxP : x ∈ P
    · simp [blk, hxP]
    · simp only [blk, hxP, if_false]; exact (hDlt x hx hxP).le
  · intro x hx y hy hb hp
    by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
    · simp only [pos, hxP, hyP, if_true] at hp
      have h1 := get_of_idx (P := P) (x := x) rfl (List.idxOf_lt_length_of_mem hxP)
      have h2 := get_of_idx (P := P) (x := y) hp.symm (List.idxOf_lt_length_of_mem hxP)
      rw [← h1, ← h2]
    · simp only [blk, hxP, hyP, if_true, if_false] at hb
      exact absurd hb (ne_of_gt (hDlt y hy hyP))
    · simp only [blk, hxP, hyP, if_true, if_false] at hb
      exact absurd hb.symm (ne_of_gt (hDlt x hx hxP))
    · simp only [blk, pos, hxP, hyP, if_false] at hb hp
      exact D.inj x (by simp [hx, hxP]) y (by simp [hy, hyP]) hb hp
  · intro x hx hpos
    by_cases hxP : x ∈ P
    · simp only [pos, hxP, if_true] at hpos
      obtain ⟨j, hj⟩ : ∃ j, P.idxOf x = j + 1 := ⟨P.idxOf x - 1, by omega⟩
      have hlt : P.idxOf x < P.length := List.idxOf_lt_length_of_mem hxP
      have hjl : j < P.length := by omega
      have hmem : P[j] ∈ P := List.getElem_mem _
      refine ⟨P[j], hPR _ hmem, ?_, ?_, ?_⟩
      · simp [blk, hxP, hmem]
      · simp only [pos, hmem, hxP, if_true]
        rw [List.Nodup.idxOf_getElem hnd]
        exact hj.symm
      · have hc := hch.getElem j (by omega)
        rw [get_of_idx hj (by omega)] at hc
        exact hc
    · simp only [pos, hxP, if_false] at hpos
      obtain ⟨y, hy, hb, hp, hadj⟩ := D.pred x (by simp [hx, hxP]) hpos
      rw [mem_sdiff, List.mem_toFinset] at hy
      refine ⟨y, hy.1, ?_, ?_, hadj⟩
      · simp only [blk, hy.2, hxP, if_false]; exact hb
      · simp only [pos, hy.2, hxP, if_false]; exact hp
  · intro x hx hend y hy hadj
    by_cases hxP : x ∈ P
    · have hlt : P.idxOf x < P.length := List.idxOf_lt_length_of_mem hxP
      have hxe : P.head? = some x ∨ P.getLast? = some x := by
        rcases hend with h0 | hno
        · left
          simp only [pos, hxP, if_true] at h0
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), get_of_idx h0]
        · right
          have hlast : P.idxOf x + 1 = P.length := by
            by_contra hne'
            have hl2 : P.idxOf x + 1 < P.length := by omega
            have hmem : P[P.idxOf x + 1] ∈ P := List.getElem_mem _
            apply hno
            refine ⟨P[P.idxOf x + 1], hPR _ hmem, ?_, ?_⟩
            · simp [blk, hxP, hmem]
            · simp only [pos, hxP, hmem, if_true]
              rw [List.Nodup.idxOf_getElem hnd]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
            get_of_idx (show P.idxOf x = P.length - 1 by omega)]
      have hyP := hmax x hxe y hy hadj
      simp [blk, hxP, hyP]
    · by_cases hyP : y ∈ P
      · simp only [blk, hxP, hyP, if_true, if_false]; exact (hDlt x hx hxP).le
      · simp only [blk, hxP, hyP, if_false]
        refine D.endpt x (by simp [hx, hxP]) ?_ y (by simp [hy, hyP]) hadj
        rcases hend with h0 | hno
        · left; simpa [pos, hxP] using h0
        · right
          rintro ⟨z, hz, hzb, hzp⟩
          rw [mem_sdiff, List.mem_toFinset] at hz
          apply hno
          refine ⟨z, hz.1, ?_, ?_⟩
          · simp only [blk, hz.2, hxP, if_false]; exact hzb
          · simp only [pos, hz.2, hxP, if_false]; exact hzp

theorem build : ∀ (k : ℕ) (R : Finset V), R.card = k → Nonempty (PD G R) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro R hk
  rcases R.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · exact ⟨⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp, by simp⟩⟩
  · obtain ⟨P, hP, -⟩ := exists_maxPath G R (fun _ => True) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
      _ [r] rfl (by simp) (by simp) (List.isChain_singleton r) (by simpa using hr) trivial
    have hcard : (R \ P.toFinset).card < k := by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil P hP.1
      rw [← hk]
      apply card_lt_card
      refine ⟨sdiff_subset, fun h => ?_⟩
      have := h (hP.2.2.2.1 p hp)
      simp [hp] at this
    obtain ⟨D⟩ := ih _ hcard (R \ P.toFinset) rfl
    obtain ⟨D', -⟩ := combine G R P hP D
    exact ⟨D'⟩

theorem exists_good (v u w : V) (hu : G.Adj v u) (hw : G.Adj v w) (huw : u ≠ w) :
    ∃ D : PD G (univ : Finset V), D.pos v ≠ 0 ∧
      ∃ z, D.blk z = D.blk v ∧ D.pos z = D.pos v + 1 := by
  let Q : List V → Prop := fun P => v ∈ P ∧ P.head? ≠ some v ∧ P.getLast? ≠ some v
  have hQ : ∀ P x, Q P → P ≠ [] → x ∉ P → Q (x :: P) ∧ Q (P ++ [x]) := by
    rintro P x ⟨hv, hh, hl⟩ hne hx
    have hxv : x ≠ v := fun h => hx (h ▸ hv)
    obtain ⟨a, P', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hlast : ((a :: P') ++ [x]).getLast? = some x := List.getLast?_concat
    refine ⟨⟨List.mem_cons_of_mem _ hv, by simp [hxv], ?_⟩,
      ⟨List.mem_append_left _ hv, ?_, ?_⟩⟩
    · rw [List.getLast?_cons_cons]; exact hl
    · simpa using hh
    · rw [hlast]; simpa using hxv
  have huv : u ≠ v := (G.ne_of_adj hu).symm
  have hvw : v ≠ w := G.ne_of_adj hw
  obtain ⟨P, hP, hvP, hh, hl⟩ := exists_maxPath G univ Q hQ _ [u, v, w] rfl (by simp)
    (by simp [huv, huw, hvw]) (by simp [List.isChain_cons_cons, G.adj_symm hu, hw])
    (by simp) ⟨by simp, by simp [huv], by simp [hvw.symm]⟩
  obtain ⟨D0⟩ := build G _ (univ \ P.toFinset) rfl
  obtain ⟨D, hD⟩ := combine G univ P hP D0
  have hlt : P.idxOf v < P.length := List.idxOf_lt_length_of_mem hvP
  refine ⟨D, ?_, ?_⟩
  · rw [(hD v hvP).2]
    intro h0
    apply hh
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), get_of_idx h0]
  · have hl2 : P.idxOf v + 1 < P.length := by
      by_contra hc
      apply hl
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
        get_of_idx (show P.idxOf v = P.length - 1 by omega)]
    have hmem : P[P.idxOf v + 1] ∈ P := List.getElem_mem _
    refine ⟨P[P.idxOf v + 1], ?_, ?_⟩
    · rw [(hD _ hmem).1, (hD v hvP).1]
    · rw [(hD _ hmem).2, (hD v hvP).2, List.Nodup.idxOf_getElem hP.2.1]

end Paths

/-! ### The two orientations -/

section Main

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : PD G (univ : Finset V))

theorem down : ∀ n (x : V) j, D.pos x = j + n → ∃ y, D.blk y = D.blk x ∧ D.pos y = j := by
  intro n
  induction n with
  | zero => intro x j h; exact ⟨x, rfl, h⟩
  | succ n ih =>
    intro x j h
    obtain ⟨y, -, hb, hp, -⟩ := D.pred x (mem_univ x) (by omega)
    obtain ⟨z, hz, hzp⟩ := ih y j (by omega)
    exact ⟨z, hz.trans hb, hzp⟩

/-- The low orientation: blocks forward along their paths, chords backward, cross edges from
larger to smaller block number. -/
def lowE (x y : V) : Prop :=
  G.Adj x y ∧ (D.blk y < D.blk x ∨
    (D.blk y = D.blk x ∧ (D.pos y = D.pos x + 1 ∨ D.pos y + 1 < D.pos x)))

theorem lowE_orient : Orientation G (lowE D) := by
  intro x y
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · have hne : x ≠ y := G.ne_of_adj h
    rcases lt_trichotomy (D.blk x) (D.blk y) with hb | hb | hb
    · right; exact ⟨G.adj_symm h, Or.inl hb⟩
    · have hp : D.pos x ≠ D.pos y := fun hp => hne (D.inj x (mem_univ _) y (mem_univ _) hb hp)
      rcases Nat.lt_or_gt_of_ne hp with hp | hp
      · by_cases h1 : D.pos y = D.pos x + 1
        · left; exact ⟨h, Or.inr ⟨hb.symm, Or.inl h1⟩⟩
        · right; exact ⟨G.adj_symm h, Or.inr ⟨hb, Or.inr (by omega)⟩⟩
      · by_cases h1 : D.pos x = D.pos y + 1
        · right; exact ⟨G.adj_symm h, Or.inr ⟨hb, Or.inl h1⟩⟩
        · left; exact ⟨h, Or.inr ⟨hb.symm, Or.inr (by omega)⟩⟩
    · left; exact ⟨h, Or.inl hb⟩
  · rcases h with h | h
    · exact h.1
    · exact G.adj_symm h.1
  · obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    omega

theorem low_bound {a b : V} {l : ℕ} (h : WN (lowE D) a b l) :
    D.blk b ≤ D.blk a ∧ (D.blk b = D.blk a → D.pos b ≤ D.pos a + l) := by
  induction h with
  | nil u => exact ⟨le_rfl, fun _ => by omega⟩
  | @cons u x v n hux _ ih =>
    obtain ⟨-, hux⟩ := hux
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · omega
    · intro hb
      have hb' : D.blk v = D.blk x := by omega
      have := ih2 hb'
      omega

theorem forward : ∀ n (x z : V), D.blk z = D.blk x → D.pos z = D.pos x + n →
    WN (lowE D) x z n := by
  intro n
  induction n with
  | zero =>
    intro x z hb hp
    have := D.inj z (mem_univ _) x (mem_univ _) hb (by omega)
    subst this
    exact WN.nil _
  | succ n ih =>
    intro x z hb hp
    obtain ⟨y, -, hyb, hyp, hadj⟩ := D.pred z (mem_univ z) (by omega)
    have h1 := ih x y (hyb.trans hb) (by omega)
    have h2 : lowE D y z := ⟨hadj, Or.inr ⟨hyb.symm, Or.inl hyp.symm⟩⟩
    exact h1.append (WN.cons h2 (WN.nil z))

theorem no_three {S : Finset V} (hS : IsGP (lowE D) S) {a b c : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (h1 : D.blk b = D.blk a) (h2 : D.blk c = D.blk a)
    (p1 : D.pos a < D.pos b) (p2 : D.pos b < D.pos c) : False := by
  have hab : a ≠ b := by rintro rfl; omega
  have hac : a ≠ c := by rintro rfl; omega
  have hbc : b ≠ c := by rintro rfl; omega
  apply hS a ha b hb c hc hab hac hbc
  refine ⟨D.pos b - D.pos a, D.pos c - D.pos b, ?_, ?_, ?_⟩
  · exact WN_to_walk _ (forward D _ a b h1 (by omega))
  · exact WN_to_walk _ (forward D _ b c (h2.trans h1.symm) (by omega))
  · intro l hl
    have := (low_bound D (walk_to_WN _ l a c hl)).2 h2
    omega

theorem block_card_le {S : Finset V} (hS : IsGP (lowE D) S) (k : ℕ) :
    (S.filter (fun x => D.blk x = k)).card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.1 hc
  simp only [mem_filter] at ha hb hc'
  have pab : D.pos a ≠ D.pos b := fun h =>
    hab (D.inj a (mem_univ _) b (mem_univ _) (ha.2.trans hb.2.symm) h)
  have pac : D.pos a ≠ D.pos c := fun h =>
    hac (D.inj a (mem_univ _) c (mem_univ _) (ha.2.trans hc'.2.symm) h)
  have pbc : D.pos b ≠ D.pos c := fun h =>
    hbc (D.inj b (mem_univ _) c (mem_univ _) (hb.2.trans hc'.2.symm) h)
  have key : ∀ {x y z : V}, (x ∈ S ∧ D.blk x = k) → (y ∈ S ∧ D.blk y = k) →
      (z ∈ S ∧ D.blk z = k) → D.pos x < D.pos y → D.pos y < D.pos z → False :=
    fun hx hy hz p1 p2 =>
      no_three D hS hx.1 hy.1 hz.1 (hy.2.trans hx.2.symm) (hz.2.trans hx.2.symm) p1 p2
  rcases Nat.lt_or_gt_of_ne pab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne pac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne pbc with h3 | h3
  all_goals first
    | exact key ha hb hc' (by omega) (by omega)
    | exact key ha hc' hb (by omega) (by omega)
    | exact key hb ha hc' (by omega) (by omega)
    | exact key hb hc' ha (by omega) (by omega)
    | exact key hc' ha hb (by omega) (by omega)
    | exact key hc' hb ha (by omega) (by omega)

/-- Endpoints of the blocks. -/
def IsEnd (x : V) : Prop := D.pos x = 0 ∨ ¬ ∃ y, D.blk y = D.blk x ∧ D.pos y = D.pos x + 1

instance (x : V) : Decidable (IsEnd D x) := by unfold IsEnd; infer_instance

def Send : Finset V := univ.filter (IsEnd D)

theorem mem_Send (x : V) : x ∈ Send D ↔ IsEnd D x := by simp [Send]

theorem endpt' {x y : V} (hx : IsEnd D x) (hadj : G.Adj x y) : D.blk x ≤ D.blk y :=
  D.endpt x (mem_univ _) (by simpa [IsEnd] using hx) y (mem_univ _) hadj

theorem block_count {S : Finset V} (hS : IsGP (lowE D) S) (k : ℕ) :
    (S.filter (fun x => D.blk x = k)).card ≤ ((Send D).filter (fun x => D.blk x = k)).card := by
  have h2 := block_card_le D hS k
  set A := S.filter (fun x => D.blk x = k) with hA
  rcases Nat.lt_or_ge A.card 1 with h0 | h1
  · omega
  · obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < A.card)
    rw [hA, mem_filter] at ha
    obtain ⟨h, hhb, hhp⟩ := down D (D.pos a) a 0 (by omega)
    have hhS : h ∈ (Send D).filter (fun x => D.blk x = k) := by
      rw [mem_filter, mem_Send]; exact ⟨Or.inl hhp, hhb.trans ha.2⟩
    rcases Nat.lt_or_ge A.card 2 with h1' | h2'
    · have := card_pos.2 ⟨h, hhS⟩; omega
    · have hA2 : A.card = 2 := by omega
      obtain ⟨a1, a2, h12, hA12⟩ := card_eq_two.1 hA2
      have ha1 : a1 ∈ A := by rw [hA12]; simp
      have ha2 : a2 ∈ A := by rw [hA12]; simp
      rw [hA, mem_filter] at ha1 ha2
      have hpos : 0 < D.pos a1 ∨ 0 < D.pos a2 := by
        by_contra hc
        push Not at hc
        exact h12 (D.inj a1 (mem_univ _) a2 (mem_univ _) (ha1.2.trans ha2.2.symm) (by omega))
      set B := univ.filter (fun x => D.blk x = k) with hB
      have hBne : B.Nonempty := ⟨a1, by rw [hB, mem_filter]; exact ⟨mem_univ _, ha1.2⟩⟩
      obtain ⟨M, hMB, hMmax⟩ := exists_max_image B D.pos hBne
      rw [hB, mem_filter] at hMB
      have hMend : IsEnd D M := by
        right
        rintro ⟨y, hyb, hyp⟩
        have := hMmax y (by rw [hB, mem_filter]; exact ⟨mem_univ _, hyb.trans hMB.2⟩)
        omega
      have hM1 := hMmax a1 (by rw [hB, mem_filter]; exact ⟨mem_univ _, ha1.2⟩)
      have hM2 := hMmax a2 (by rw [hB, mem_filter]; exact ⟨mem_univ _, ha2.2⟩)
      have hMh : h ≠ M := by
        rintro rfl
        omega
      have hMS : M ∈ (Send D).filter (fun x => D.blk x = k) := by
        rw [mem_filter, mem_Send]; exact ⟨hMend, hMB.2⟩
      have hsub : ({h, M} : Finset V) ⊆ (Send D).filter (fun x => D.blk x = k) := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hhS
        · exact hMS
      have := card_le_card hsub
      rw [card_pair hMh] at this
      omega

theorem gp_set_le {S : Finset V} (hS : IsGP (lowE D) S) : S.card ≤ (Send D).card := by
  rw [card_eq_sum_card_fiberwise (f := D.blk) (t := univ.image D.blk)
      (fun x _ => mem_image_of_mem _ (mem_univ x)),
    card_eq_sum_card_fiberwise (s := Send D) (f := D.blk) (t := univ.image D.blk)
      (fun x _ => mem_image_of_mem _ (mem_univ x))]
  exact sum_le_sum (fun k _ => block_count D hS k)

theorem gp_low : gp (lowE D) ≤ (Send D).card := by
  unfold gp
  refine csSup_le ?_ ?_
  · exact ⟨0, ∅, fun u hu => by simp at hu, rfl⟩
  · rintro n ⟨S, hS, rfl⟩
    exact gp_set_le D hS

theorem last_unique {a b : V} (hb : D.blk b = D.blk a) (ha : IsEnd D a) (hb' : IsEnd D b)
    (pa : D.pos a ≠ 0) (pb : D.pos b ≠ 0) : a = b := by
  rcases ha with h | ha
  · exact absurd h pa
  rcases hb' with h | hb'
  · exact absurd h pb
  by_contra hne
  have hp : D.pos a ≠ D.pos b := fun h => hne (D.inj a (mem_univ _) b (mem_univ _) hb.symm h)
  rcases Nat.lt_or_gt_of_ne hp with h | h
  · obtain ⟨y, hy, hyp⟩ := down D (D.pos b - (D.pos a + 1)) b (D.pos a + 1) (by omega)
    exact ha ⟨y, hy.trans hb, hyp⟩
  · obtain ⟨y, hy, hyp⟩ := down D (D.pos a - (D.pos b + 1)) a (D.pos b + 1) (by omega)
    exact hb' ⟨y, hy.trans hb.symm, hyp⟩

theorem deg1 {x y z : V} (hx : IsEnd D x) (hy : IsEnd D y) (hz : IsEnd D z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  have bxy : D.blk y = D.blk x := le_antisymm (endpt' D hy (G.adj_symm hxy)) (endpt' D hx hxy)
  have bxz : D.blk z = D.blk x := le_antisymm (endpt' D hz (G.adj_symm hxz)) (endpt' D hx hxz)
  have nxy : x ≠ y := G.ne_of_adj hxy
  have nxz : x ≠ z := G.ne_of_adj hxz
  by_contra nyz
  by_cases px : D.pos x = 0
  · have py : D.pos y ≠ 0 := fun h =>
      nxy (D.inj x (mem_univ _) y (mem_univ _) bxy.symm (by omega))
    have pz : D.pos z ≠ 0 := fun h =>
      nxz (D.inj x (mem_univ _) z (mem_univ _) bxz.symm (by omega))
    exact nyz (last_unique D (bxz.trans bxy.symm) hy hz py pz)
  · by_cases py : D.pos y = 0
    · have pz : D.pos z ≠ 0 := fun h =>
        nyz (D.inj y (mem_univ _) z (mem_univ _) (bxy.trans bxz.symm) (by omega))
      exact nxz (last_unique D bxz hx hz px pz)
    · exact nxy (last_unique D bxy hx hy px py)

variable (v : V)

def T : Finset V := insert v (Send D)

open Classical in
noncomputable def rk (x : V) : ℕ :=
  if x ∉ T D v then 0 else if x = v then 1 else if G.Adj x v then 3 else 2

theorem rk_notT {x : V} (hx : x ∉ T D v) : rk D v x = 0 := by simp [rk, hx]

theorem rk_v : rk D v v = 1 := by simp [rk, T]

theorem rk_adj {x : V} (hx : x ∈ T D v) (hxv : x ≠ v) (hadj : G.Adj x v) : rk D v x = 3 := by
  simp [rk, hx, hxv, hadj]

theorem rk_nadj {x : V} (hx : x ∈ T D v) (hxv : x ≠ v) (hn : ¬ G.Adj x v) : rk D v x = 2 := by
  simp [rk, hx, hxv, hn]

theorem rk_ge2 {x : V} (hx : x ∈ T D v) (hxv : x ≠ v) : 2 ≤ rk D v x := by
  by_cases hadj : G.Adj x v
  · rw [rk_adj D v hx hxv hadj]; omega
  · rw [rk_nadj D v hx hxv hadj]

theorem rk_pos {x : V} (hx : x ∈ T D v) : 1 ≤ rk D v x := by
  by_cases hxv : x = v
  · rw [hxv, rk_v]
  · have := rk_ge2 D v hx hxv; omega

noncomputable def idxV (x : V) : ℕ := (Fintype.equivFin V x).val

theorem idxV_inj {x y : V} (h : idxV x = idxV y) : x = y :=
  (Fintype.equivFin V).injective (Fin.ext h)

/-- The high orientation: into `T`, away from `v`, toward neighbours of `v`. -/
def highF (x y : V) : Prop :=
  G.Adj x y ∧ (rk D v x < rk D v y ∨ (rk D v x = rk D v y ∧ idxV x < idxV y))

theorem highF_orient : Orientation G (highF D v) := by
  intro x y
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · have hne : idxV x ≠ idxV y := fun h' => G.ne_of_adj h (idxV_inj h')
    rcases lt_trichotomy (rk D v x) (rk D v y) with hb | hb | hb
    · left; exact ⟨h, Or.inl hb⟩
    · rcases Nat.lt_or_gt_of_ne hne with hp | hp
      · left; exact ⟨h, Or.inr ⟨hb, hp⟩⟩
      · right; exact ⟨G.adj_symm h, Or.inr ⟨hb.symm, hp⟩⟩
    · right; exact ⟨G.adj_symm h, Or.inl hb⟩
  · rcases h with h | h
    · exact h.1
    · exact G.adj_symm h.1
  · obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    omega

theorem walk_T {a b : V} {l : ℕ} (h : WN (highF D v) a b l) (ha : a ∈ T D v) : b ∈ T D v := by
  induction h with
  | nil u => exact ha
  | @cons u x w n hux _ ih =>
    apply ih
    by_contra hx
    have h1 := rk_notT D v hx
    have h2 := rk_pos D v ha
    obtain ⟨-, hux⟩ := hux
    omega

theorem twopath {p y q : V} (hp : p ∈ T D v) (hy : y ∈ T D v) (hq : q ∈ T D v)
    (hpy : highF D v p y) (hyq : highF D v y q) : p = v ∧ highF D v v q := by
  have r1 : rk D v p ≤ rk D v y := by obtain ⟨-, h⟩ := hpy; omega
  have r2 : rk D v y ≤ rk D v q := by obtain ⟨-, h⟩ := hyq; omega
  have hp1 := rk_pos D v hp
  have hpy' : p ≠ y := G.ne_of_adj hpy.1
  have hyv : y ≠ v := by
    intro hyv
    rw [hyv, rk_v] at r1
    have hpv : p = v := by
      by_contra hpv
      have := rk_ge2 D v hp hpv
      omega
    exact hpy' (hpv.trans hyv.symm)
  have hy2 : 2 ≤ rk D v y := rk_ge2 D v hy hyv
  have hqv : q ≠ v := by
    intro hqv
    rw [hqv, rk_v] at r2
    omega
  have hyS : y ∈ Send D := by
    rcases mem_insert.1 hy with h | h
    · exact absurd h hyv
    · exact h
  have hqS : q ∈ Send D := by
    rcases mem_insert.1 hq with h | h
    · exact absurd h hqv
    · exact h
  have hpv : p = v := by
    by_contra hpv
    have hpS : p ∈ Send D := by
      rcases mem_insert.1 hp with h | h
      · exact absurd h hpv
      · exact h
    have hpq : p = q := deg1 D ((mem_Send D y).1 hyS) ((mem_Send D p).1 hpS)
      ((mem_Send D q).1 hqS) (G.adj_symm hpy.1) hyq.1
    rw [hpq] at hpy
    exact (highF_orient D v q y).2 ⟨hpy, hyq⟩
  refine ⟨hpv, ?_⟩
  rw [hpv] at hpy
  have hyadj : G.Adj y v := G.adj_symm hpy.1
  have hy3 : rk D v y = 3 := rk_adj D v hy hyv hyadj
  have hqadj : G.Adj q v := by
    by_contra hn
    have := rk_nadj D v hq hqv hn
    omega
  have hq3 : rk D v q = 3 := rk_adj D v hq hqv hqadj
  refine ⟨G.adj_symm hqadj, Or.inl ?_⟩
  rw [rk_v, hq3]
  omega

theorem T_gp : IsGP (highF D v) (T D v) := by
  intro x hx y hy z hz hxy hxz hyz hex
  obtain ⟨m, n, h1, h2, h3⟩ := hex
  rw [walk_iff] at h1 h2
  obtain ⟨m', rfl⟩ := h1.pos_of_ne hxy
  obtain ⟨n', rfl⟩ := h2.pos_of_ne hyz
  obtain ⟨p, hxp, hpy⟩ := h1.snoc_inv
  obtain ⟨q, hyq, hqz⟩ := h2.first_inv
  have hpT := walk_T D v hxp hx
  have hqT := walk_T D v (WN.cons hyq (WN.nil q)) hy
  obtain ⟨hpv, hvq⟩ := twopath D v hpT hy hqT hpy hyq
  rw [hpv] at hxp
  have hw : WN (highF D v) x z (m' + (n' + 1)) := hxp.append (WN.cons hvq hqz)
  have := h3 _ (WN_to_walk _ hw)
  omega

theorem gp_high : (T D v).card ≤ gp (highF D v) := by
  unfold gp
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨S, -, rfl⟩
    exact card_le_univ S
  · exact ⟨T D v, T_gp D v, rfl⟩

end Main

end OGPSol

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∀ E F : V → V → Prop, Prove2MeOrientedGPSpectrum.Orientation G E →
      Prove2MeOrientedGPSpectrum.Orientation G F →
        Prove2MeOrientedGPSpectrum.gp E = Prove2MeOrientedGPSpectrum.gp F) ↔
    ∀ v u w : V, G.Adj v u → G.Adj v w → u = w := by
  classical
  constructor
  · intro h v u w hu hw
    by_contra huw
    obtain ⟨D, hv0, z, hzb, hzp⟩ := OGPSol.exists_good G v u w hu hw huw
    have hvS : v ∉ OGPSol.Send D := by
      rw [OGPSol.mem_Send]
      rintro (h0 | hno)
      · exact hv0 h0
      · exact hno ⟨z, hzb, hzp⟩
    have h1 := OGPSol.gp_low D
    have h2 := OGPSol.gp_high D v
    have hT : (OGPSol.T D v).card = (OGPSol.Send D).card + 1 := Finset.card_insert_of_notMem hvS
    have := h _ _ (OGPSol.lowE_orient D) (OGPSol.highF_orient D v)
    omega
  · intro hdeg E F hE hF
    rw [OGPSol.gp_eq_card E (OGPSol.all_gp G hdeg E hE),
      OGPSol.gp_eq_card F (OGPSol.all_gp G hdeg F hF)]
