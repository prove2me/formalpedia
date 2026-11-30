-- Prove2me | solution 1 for SPGT.S13.lemma_13_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:11:07.538458+00:00
-- url     : https://prove2.me/submissions/91a945d5-d55e-44dc-893c-0de0f7f57ca7

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_75.hex_84.Def_SPGT_OddPrism
import Definitions.hex_ee.hex_a6.Def_SPGT_S13ELib2
import Theorems.hex_13.hex_81.Thm_SPGT_Tools_lemma_2_8
import Theorems.hex_4e.hex_cb.Thm_SPGT_Tools_lemma_3_2
import Theorems.hex_e5.hex_db.Thm_StrongPerfectGraph_OddPrism_banister_rung_odd
open StrongPerfectGraph.OddPrism SPGT.S13E
namespace S13E31
variable {V : Type*}
structure Hyp (G : SimpleGraph V) (A C B : Set V) (r₀ xs : List V) (b : V) (R : List V) (a : V)
    (ws : List V) (h : ℕ) : Prop where
  berge : IsBerge G
  prism : ¬ ContainsEvenPrism G
  hK : IsStronglyMaximalStaircase G A C B r₀
  hxs : SPGT.IsRightSequence G A C B xs
  hb : IsRightStar G A C B b
  hR : IsBanister G A C B R
  hRa : R.head? = some a
  hRb : R.getLast? = some b
  hopt : ¬ ∃ (R' : List V) (a' : V) (h' : ℕ), IsBanister G A C B R' ∧ R'.head? = some a' ∧
    R'.getLast? = some b ∧ SPGT.IsEarliestNonnbr G xs xs.length a' h' ∧ h' < h
  hbirth : SPGT.IsEarliestNonnbr G xs xs.length a h
  hws : SPGT.IsTrajectory G A xs a ws
def Goal (G : SimpleGraph V) (b : V) (R : List V) (a : V) (ws : List V) : Prop :=
  Odd ws.length ∧ ((∀ x ∈ R, (∀ w ∈ ws, G.Adj x w) ↔ x = b) ∨
    (R.length = 2 ∧ ∃ m : ℕ, Even m ∧ 1 ≤ m ∧ m < ws.length ∧
      IsInducedPath Gᶜ (a :: ws.take m ++ [b])))
section facts
variable {G : SimpleGraph V} {A C B : Set V} {r₀ xs : List V} {b : V} {R : List V} {a : V}
  {ws : List V} {h : ℕ}
theorem Hyp.S (H : Hyp G A C B r₀ xs b R a ws h) : IsStepConnected G A C B := H.hK.1.1.1
theorem Hyp.Ane (H : Hyp G A C B r₀ xs b R a ws h) : A.Nonempty := H.S.1.2.2.2.1
theorem Hyp.Bne (H : Hyp G A C B r₀ xs b R a ws h) : B.Nonempty := H.S.1.2.2.2.2.1
theorem Hyp.aL (H : Hyp G A C B r₀ xs b R a ws h) : IsLeftStar G A C B a :=
  (banister_ends H.hR H.hRa H.hRb).1
theorem Hyp.int (H : Hyp G A C B r₀ xs b R a ws h) :
    ∀ x ∈ R, x ≠ a → x ≠ b → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s :=
  (banister_ends H.hR H.hRa H.hRb).2.2
theorem Hyp.nd (H : Hyp G A C B r₀ xs b R a ws h) : xs.Nodup := H.hxs.1
theorem Hyp.ax (H : Hyp G A C B r₀ xs b R a ws h) : a ∉ xs := H.hws.1
theorem Hyp.wsx (H : Hyp G A C B r₀ xs b R a ws h) : ∀ w ∈ ws, w ∈ xs :=
  H.hws.2.2.choose_spec.choose_spec.2.2.2.2.1
theorem Hyp.mt (H : Hyp G A C B r₀ xs b R a ws h) : SPGT.IsMemberTrajectory G A xs ws :=
  H.hws.2.2.choose_spec.choose_spec.2.2.2
theorem Hyp.wsB (H : Hyp G A C B r₀ xs b R a ws h) : ∀ w ∈ ws, ∀ b' ∈ B, G.Adj w b' :=
  fun w hw => H.hxs.2.1 w (H.wsx w hw)
theorem Hyp.wsS (H : Hyp G A C B r₀ xs b R a ws h) : ∀ w ∈ ws, w ∉ A ∪ B ∪ C :=
  fun w hw => Bcomplete_notin H.S (H.wsB w hw)
theorem Hyp.AP (H : Hyp G A C B r₀ xs b R a ws h) : IsInducedPath Gᶜ (a :: ws) :=
  traj_antipath H.nd H.hws
theorem Hyp.wsne (H : Hyp G A C B r₀ xs b R a ws h) : ws ≠ [] := H.mt.1
theorem Hyp.aS (H : Hyp G A C B r₀ xs b R a ws h) : a ∉ A ∪ B ∪ C := H.aL.1
theorem Hyp.aA (H : Hyp G A C B r₀ xs b R a ws h) : ∀ a' ∈ A, G.Adj a a' := H.aL.2.1
theorem Hyp.xs_notin (H : Hyp G A C B r₀ xs b R a ws h) : ∀ x ∈ xs, x ∉ A ∪ B ∪ C :=
  fun x hx => Bcomplete_notin H.S (H.hxs.2.1 x hx)
theorem Hyp.w1 (H : Hyp G A C B r₀ xs b R a ws h) :
    ∃ w1, ws.head? = some w1 ∧ xs[h]? = some w1 ∧ ¬ G.Adj a w1 := by
  obtain ⟨-, -, h', w1, he, hw1, hws1, -⟩ := H.hws
  have : h' = h := by
    have := earliest_le he (H.hbirth.2.1.choose_spec.1) H.hbirth.2.1.choose_spec.2
    have := earliest_le H.hbirth (he.2.1.choose_spec.1) he.2.1.choose_spec.2
    omega
  subst this
  obtain ⟨y, hy, hny⟩ := he.2.1
  have hyw : y = w1 := Option.some.inj (hy.symm.trans hw1)
  rw [hyw] at hny
  exact ⟨w1, hws1, hw1, hny⟩
theorem Hyp.wn (H : Hyp G A C B r₀ xs b R a ws h) :
    ∃ wn, ws.getLast? = some wn ∧ ∃ a' ∈ A, ¬ G.Adj wn a' := by
  obtain ⟨wn, hwn⟩ : ∃ wn, ws.getLast? = some wn := by
    cases hh : ws.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hh) H.wsne
    | some w => exact ⟨w, rfl⟩
  exact ⟨wn, hwn, H.mt.2.2.1 wn hwn⟩
theorem Hyp.Rx (H : Hyp G A C B r₀ xs b R a ws h) : ∀ x ∈ R, x ≠ b → x ∉ xs := by
  intro x hx hxb hxx
  obtain ⟨b', hb'⟩ := H.Bne
  have hB := H.hxs.2.1 x hxx b' hb'
  by_cases hxa : x = a
  · subst hxa; exact H.aL.2.2 b' (by simp [hb']) hB
  · exact H.int x hx hxa hxb b' (by simp [hb']) hB
theorem Hyp.Rout (H : Hyp G A C B r₀ xs b R a ws h) : ∀ x ∈ R, x ∉ A ∪ B ∪ C := H.hR.2.1
theorem Hyp.a_adj (H : Hyp G A C B r₀ xs b R a ws h) {w1 : V} (hw1 : ws.head? = some w1) :
    ∀ w ∈ ws, (G.Adj a w ↔ w ≠ w1) := by
  intro w hw
  obtain ⟨j, hj, hjw⟩ := mem_getElem? hw
  have hAP := H.AP
  have h0 : (a :: ws)[0]? = some a := rfl
  have h1 : (a :: ws)[j + 1]? = some w := by simpa using hjw
  have hne : a ≠ w := fun he => H.ax (he ▸ H.wsx w hw)
  have := isInducedPath_adj_iff hAP h0 h1
  rw [cadj] at this
  have hw10 : ws[0]? = some w1 := by rw [← List.head?_eq_getElem?]; exact hw1
  constructor
  · intro hadj hw'
    subst hw'
    have : j = 0 := nodup_idx (H.AP.2.1.sublist (List.sublist_cons_self _ _)) hjw hw10
    subst this
    exact ((isInducedPath_adj_iff hAP h0 h1).mpr (Or.inl rfl)).2 hadj
  · intro hw'
    by_contra hna
    have := (isInducedPath_adj_iff hAP h0 h1).mp ⟨hne, hna⟩
    have : j = 0 := by omega
    subst this
    rw [hw10] at hjw; cases hjw; exact hw' rfl
end facts
section claims
variable {G : SimpleGraph V} {A C B : Set V} {r₀ xs : List V} {b : V} {R : List V} {a : V}
  {ws : List V} {h : ℕ}
theorem last_cons {l : List V} {x y : V} (hl : l.getLast? = some y) : (x :: l).getLast? = some y := by
  rw [List.getLast?_cons, hl]; rfl
theorem Hyp.aws_out (H : Hyp G A C B r₀ xs b R a ws h) : ∀ x ∈ a :: ws, x ∉ A ∪ B ∪ C := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact H.aS
  · exact H.wsS x hx
theorem Hyp.wn_ne_a (H : Hyp G A C B r₀ xs b R a ws h) {wn : V} (hwn : ws.getLast? = some wn) :
    wn ≠ a := fun he => H.ax (he ▸ H.wsx wn (List.mem_of_getLast? hwn))
theorem claim1 (H : Hyp G A C B r₀ xs b R a ws h) : Odd ws.length := by
  obtain ⟨wn, hwn, a2, ha2, hna2⟩ := H.wn
  obtain ⟨b1, hb1, hnb1⟩ := exists_nonnbr_B H.S (v := a2) (by simp [ha2])
  have hAB := H.S.1.1
  have ha2b1 : a2 ≠ b1 := fun he => Set.disjoint_left.mp hAB ha2 (he ▸ hb1)
  have hq : IsInducedPath Gᶜ [a2, b1] := ip2 (cadj.mpr ⟨ha2b1, hnb1⟩)
  have hout := H.aws_out
  have := hole_even3 H.berge.2 H.AP hq (p0 := a) (pk := wn) (q0 := a2) (ql := b1) rfl
    (last_cons hwn) rfl (by simp)
    (by
      intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl
      · exact hout x hx (by simp [ha2])
      · exact hout x hx (by simp [hb1]))
    (by
      intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      have hxa2 : x ≠ a2 := fun he => hout x hx (by simp [he, ha2])
      have hxb1 : x ≠ b1 := fun he => hout x hx (by simp [he, hb1])
      rw [cadj]
      rcases hy with hy | hy <;> subst hy
      · rcases List.mem_cons.mp hx with hxa | hxw
        · subst hxa
          have h1 : G.Adj x y := H.aA y ha2
          have h2 : x ≠ wn := (H.wn_ne_a hwn).symm
          constructor
          · rintro ⟨-, hn⟩; exact absurd h1 hn
          · rintro (⟨he, -⟩ | ⟨-, he⟩)
            · exact absurd he h2
            · exact absurd he ha2b1
        · constructor
          · rintro ⟨-, hn⟩
            left
            refine ⟨?_, rfl⟩
            by_contra hne
            exact hn (mtraj_Acomplete H.mt hwn x hxw hne _ ha2)
          · rintro (⟨he, -⟩ | ⟨-, he⟩)
            · subst he; exact ⟨hxa2, hna2⟩
            · exact absurd he ha2b1
      · rcases List.mem_cons.mp hx with hxa | hxw
        · subst hxa
          have h1 : ¬ G.Adj x y := H.aL.2.2 y (by simp [hb1])
          exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => ⟨hxb1, h1⟩⟩
        · have h1 : G.Adj x y := H.wsB x hxw y hb1
          constructor
          · rintro ⟨-, hn⟩; exact absurd h1 hn
          · rintro (⟨-, he⟩ | ⟨he, -⟩)
            · exact absurd he.symm ha2b1
            · subst he; exact absurd (H.wsx _ hxw) H.ax)
    (by simp; exact List.length_pos_iff.mpr H.wsne)
  simp only [List.length_cons, List.length_cons, List.length_nil] at this
  rcases Nat.even_or_odd ws.length with he | ho
  · exfalso
    have : Even (ws.length + 1 + 2) := this
    rw [show ws.length + 1 + 2 = ws.length + 3 by omega, Nat.even_add] at this
    exact (Nat.not_even_iff_odd.mpr (by decide : Odd 3)) (this.mp he)
  · exact ho
theorem Hyp.wsAP (H : Hyp G A C B r₀ xs b R a ws h) : IsInducedPath Gᶜ ws := by
  have := lp_drop H.AP (t := 1) (by simp; exact List.length_pos_iff.mpr H.wsne)
  simpa using this
theorem Hyp.Rws (H : Hyp G A C B r₀ xs b R a ws h) : ∀ x ∈ R, x ∈ ws → x = b := by
  intro x hx hxw
  by_contra hne
  exact H.Rx x hx hne (H.wsx x hxw)
theorem Hyp.b_ws (H : Hyp G A C B r₀ xs b R a ws h) {wn : V} (hwn : ws.getLast? = some wn) :
    b ∈ ws → b = wn := by
  intro hbw
  by_contra hne
  obtain ⟨a', ha'⟩ := H.Ane
  exact H.hb.2.2 a' (by simp [ha']) (mtraj_Acomplete H.mt hwn b hbw hne a' ha')
theorem Hyp.Rodd (H : Hyp G A C B r₀ xs b R a ws h) [Fintype V] [DecidableEq V] :
    Odd (R.length - 1) :=
  (banister_rung_odd G H.berge H.prism A C B H.S R H.hR).2
theorem Hyp.ab (H : Hyp G A C B r₀ xs b R a ws h) : a ≠ b :=
  leftStar_ne_rightStar H.Ane H.aL H.hb
theorem Hyp.R2 (H : Hyp G A C B r₀ xs b R a ws h) : 2 ≤ R.length := by
  have hR0 : R[0]? = some a := by rw [← List.head?_eq_getElem?]; exact H.hRa
  have hRl : R[R.length - 1]? = some b := by rw [← List.getLast?_eq_getElem?]; exact H.hRb
  by_contra hc
  have hpos : 0 < R.length := List.length_pos_iff.mpr H.hR.1.1
  have : R.length - 1 = 0 := by omega
  rw [this, hR0] at hRl
  exact H.ab (Option.some.inj hRl)
theorem Hyp.Rl (H : Hyp G A C B r₀ xs b R a ws h) : R[R.length - 1]? = some b := by
  rw [← List.getLast?_eq_getElem?]; exact H.hRb
theorem Hyp.R0 (H : Hyp G A C B r₀ xs b R a ws h) : R[0]? = some a := by
  rw [← List.head?_eq_getElem?]; exact H.hRa
theorem Hyp.a_S (H : Hyp G A C B r₀ xs b R a ws h) : ∀ s ∈ A ∪ B ∪ C, (G.Adj a s ↔ s ∈ A) := by
  intro s hs
  constructor
  · intro hadj
    by_contra hsA
    have : s ∈ B ∪ C := by
      rcases hs with (h1 | h1) | h1
      · exact absurd h1 hsA
      · exact Or.inl h1
      · exact Or.inr h1
    exact H.aL.2.2 s this hadj
  · exact H.aA s
theorem Hyp.b_S (H : Hyp G A C B r₀ xs b R a ws h) : ∀ s ∈ A ∪ B ∪ C, (G.Adj b s ↔ s ∈ B) := by
  intro s hs
  constructor
  · intro hadj
    by_contra hsB
    have : s ∈ A ∪ C := by
      rcases hs with (h1 | h1) | h1
      · exact Or.inl h1
      · exact absurd h1 hsB
      · exact Or.inr h1
    exact H.hb.2.2 s this hadj
  · exact H.hb.2.1 s
theorem Hyp.R_S (H : Hyp G A C B r₀ xs b R a ws h) : ∀ x ∈ R, ∀ s ∈ A ∪ B ∪ C,
    G.Adj x s ↔ (x = a ∧ s ∈ A) ∨ (x = b ∧ s ∈ B) := by
  intro x hx s hs
  by_cases hxa : x = a
  · subst hxa; rw [H.a_S s hs]
    constructor
    · exact fun h => Or.inl ⟨rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨h1, h2⟩)
      · exact h
      · exact absurd h1 H.ab
  · by_cases hxb : x = b
    · subst hxb; rw [H.b_S s hs]
      constructor
      · exact fun h => Or.inr ⟨rfl, h⟩
      · rintro (⟨h1, -⟩ | ⟨-, h⟩)
        · exact absurd h1 hxa
        · exact h
    · refine iff_of_false (H.int x hx hxa hxb s hs) ?_
      rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hxa h1
      · exact hxb h1
theorem step_a1b2 {A C B : Set V} (hAB : Disjoint A B) {R1 R2 : List V} {a1 a2 b1 b2 : V}
    (hst : IsStep G A C B R1 R2) (ha1 : R1.head? = some a1) (ha2 : R2.head? = some a2)
    (hb1 : R1.getLast? = some b1) (hb2 : R2.getLast? = some b2) (ha1A : a1 ∈ A) (ha2A : a2 ∈ A)
    (hb1B : b1 ∈ B) (hb2B : b2 ∈ B) : ¬ G.Adj a1 b2 ∧ ¬ G.Adj a2 b1 := by
  constructor
  · intro hadj
    rcases (hst.2.2.2 a1 (List.mem_of_mem_head? ha1) b2 (List.mem_of_getLast? hb2)).mp hadj with
      ⟨-, h⟩ | ⟨h, -⟩
    · rw [ha2] at h; cases h; exact Set.disjoint_left.mp hAB ha2A hb2B
    · rw [hb1] at h; cases h; exact Set.disjoint_left.mp hAB ha1A hb1B
  · intro hadj
    rcases (hst.2.2.2 b1 (List.mem_of_getLast? hb1) a2 (List.mem_of_mem_head? ha2)).mp hadj.symm with
      ⟨h, -⟩ | ⟨-, h⟩
    · rw [ha1] at h; cases h; exact Set.disjoint_left.mp hAB ha1A hb1B
    · rw [hb2] at h; cases h; exact Set.disjoint_left.mp hAB ha2A hb2B
theorem getElem?_cons_app {x y : V} {l : List V} {j : ℕ} (hj : j < l.length) :
    (x :: (l ++ [y]))[j + 1]? = l[j]? := by
  rw [List.getElem?_cons_succ, List.getElem?_append_left hj]
theorem odd_succ_ne_even {m n : ℕ} (hm : Even m) (hn : Odd n) : m ≠ n := by
  rintro rfl; exact (Nat.not_even_iff_odd.mpr hn) hm
theorem noWc_gen [Fintype V] [DecidableEq V] (H : Hyp G A C B r₀ xs b R a ws h) {wn : V}
    (hwn : ws.getLast? = some wn) (hbwn : b ≠ wn)
    {R1 R2 : List V} {a1 a2 b1 b2 : V} (hst : IsStep G A C B R1 R2) (ha1 : R1.head? = some a1)
    (ha2 : R2.head? = some a2) (hb1 : R1.getLast? = some b1) (hb2 : R2.getLast? = some b2)
    (ha1A : a1 ∈ A) (ha2A : a2 ∈ A) (hb1B : b1 ∈ B) (hb2B : b2 ∈ B)
    {Xs : List V} (hXw : ∀ x ∈ Xs, x ∈ ws) (hXAP : IsInducedPath Gᶜ Xs)
    (ha1W : ∀ w ∈ Xs, G.Adj a1 w) (hb2W : ∀ w ∈ Xs, G.Adj b2 w)
    (haX : ¬ ∀ w ∈ Xs, G.Adj a w) (hbX : ¬ ∀ w ∈ Xs, G.Adj b w)
    (hno : ∀ u ∈ R, ∀ w ∈ R, G.Adj u w → (∀ x ∈ Xs, G.Adj u x) → (∀ x ∈ Xs, G.Adj w x) → False)
    (hleap : ∀ x ∈ Xs, ∀ y ∈ Xs, x ≠ y → ¬ G.Adj x y → G.Adj a x → ¬ G.Adj a y →
      (∀ s ∈ A ∪ B, G.Adj x s) ∧ (∀ s ∈ A ∪ B, G.Adj y s)) : Goal G b R a ws := by
  classical
  have hAB := H.S.1.1
  obtain ⟨hna1b2, -⟩ := step_a1b2 hAB hst ha1 ha2 hb1 hb2 ha1A ha2A hb1B hb2B
  have ha1S : a1 ∈ A ∪ B ∪ C := by simp [ha1A]
  have hb2S : b2 ∈ A ∪ B ∪ C := by simp [hb2B]
  have hbws : b ∉ ws := fun hb => hbwn (H.b_ws hwn hb)
  have hRws : ∀ x ∈ R, x ∉ ws := fun x hx hxw => hbws (H.Rws x hx hxw ▸ hxw)
  have hRout := H.Rout
  have hP1 : IsInducedPath G (R ++ [b2]) := by
    refine lp_snoc H.hR.1 (fun h' => hRout b2 h' hb2S) (fun x hx => ?_)
    rw [H.R_S x hx b2 hb2S, H.hRb]
    simp only [Option.some.injEq]
    constructor
    · rintro (⟨-, h'⟩ | ⟨h', -⟩)
      · exact absurd hb2B (Set.disjoint_left.mp hAB h')
      · exact h'.symm
    · intro h'; exact Or.inr ⟨h'.symm, hb2B⟩
  have hP : IsInducedPath G (a1 :: (R ++ [b2])) := by
    refine lp_cons hP1 ?_ (fun x hx => ?_)
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h' => hRout a1 h' ha1S, fun he => Set.disjoint_left.mp hAB ha1A (he ▸ hb2B)⟩
    · have hhead : (R ++ [b2]).head? = some a := by
        rw [List.head?_append, H.hRa]; rfl
      rw [hhead]
      simp only [Option.some.injEq]
      rcases List.mem_append.mp hx with hx | hx
      · rw [G.adj_comm, H.R_S x hx a1 ha1S]
        constructor
        · rintro (⟨h', -⟩ | ⟨-, h'⟩)
          · exact h'.symm
          · exact absurd h' (fun he => Set.disjoint_left.mp hAB ha1A he)
        · intro h'; exact Or.inl ⟨h'.symm, ha1A⟩
      · simp only [List.mem_singleton] at hx
        subst hx
        exact iff_of_false hna1b2 (fun he => hRout x (he ▸ List.mem_of_mem_head? H.hRa) hb2S)
  set P := a1 :: (R ++ [b2]) with hPdef
  have hRodd := H.Rodd
  have hR2 := H.R2
  have hPlen : P.length = R.length + 2 := by simp [hPdef]
  have hPeven : Even P.length := by
    rw [hPlen]; obtain ⟨k, hk⟩ := hRodd; exact ⟨k + 2, by omega⟩
  have hX := lp_finset_connected hXAP
  have hmemP : ∀ v ∈ P, v = a1 ∨ v ∈ R ∨ v = b2 := by
    intro v hv
    simp only [hPdef, List.mem_cons, List.mem_append, List.mem_singleton] at hv
    tauto
  have hdisj : ∀ v ∈ P, v ∉ Xs.toFinset := by
    intro v hv
    rw [List.mem_toFinset]
    rcases hmemP v hv with rfl | hv | rfl
    · exact fun h' => H.wsS v (hXw v h') ha1S
    · exact fun h' => hRws v hv (hXw v h')
    · exact fun h' => H.wsS v (hXw v h') hb2S
  have hP1a : P[1]? = some a := by
    rw [hPdef, getElem?_cons_app (by omega), H.R0]
  have hPRidx : ∀ (j : ℕ) (v : V), R[j]? = some v → P[j + 1]? = some v := by
    intro j v hj
    rw [hPdef, getElem?_cons_app (List.getElem?_eq_some_iff.mp hj).1, hj]
  rcases SPGT.RR.wonderful_lists H.berge hX hP hPeven hdisj rfl (last_cons (by simp))
      (fun x hx => ha1W x (List.mem_toFinset.mp hx))
      (fun x hx => hb2W x (List.mem_toFinset.mp hx)) with
    ⟨i, u, w, hu, hw, hcu, hcw⟩ | ⟨h6, x, hxX, y, hyX, hxy, hnxy, hxP, hyP⟩ |
      ⟨h4, Q, hQ, hQe, ⟨v1, v2, hv1, hv2, hQ1, hQ2⟩, hQX⟩
  · 
    exfalso
    have hcu' : ∀ w' ∈ Xs, G.Adj u w' := fun w' hw' => hcu w' (List.mem_toFinset.mpr hw')
    have hcw' : ∀ w' ∈ Xs, G.Adj w w' := fun w' hw' => hcw w' (List.mem_toFinset.mpr hw')
    have hadj : G.Adj u w := (isInducedPath_adj_iff hP hu hw).mpr (Or.inl rfl)
    have huP := List.mem_of_getElem? hu
    have hwP := List.mem_of_getElem? hw
    have hRa1 : ∀ x ∈ R, G.Adj x a1 → x = a := fun x hx h1 => by
      rcases (H.R_S x hx a1 ha1S).mp h1 with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact h2
      · exact absurd h2 (Set.disjoint_left.mp hAB ha1A)
    have hRb2 : ∀ x ∈ R, G.Adj x b2 → x = b := fun x hx h1 => by
      rcases (H.R_S x hx b2 hb2S).mp h1 with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact absurd hb2B (Set.disjoint_left.mp hAB h2)
      · exact h2
    rcases hmemP u huP with rfl | huR | rfl <;> rcases hmemP w hwP with rfl | hwR | rfl
    · exact G.loopless.irrefl _ hadj
    · exact haX (hRa1 w hwR hadj.symm ▸ hcw')
    · exact hna1b2 hadj
    · exact haX (hRa1 u huR hadj ▸ hcu')
    · exact hno u huR w hwR hadj hcu' hcw'
    · exact hbX (hRb2 u huR hadj ▸ hcu')
    · exact hna1b2 hadj.symm
    · exact hbX (hRb2 w hwR hadj.symm ▸ hcw')
    · exact G.loopless.irrefl _ hadj
  · 
    exfalso
    have hxX' : x ∈ Xs := List.mem_toFinset.mp hxX
    have hyX' : y ∈ Xs := List.mem_toFinset.mp hyX
    have hxw : x ∈ ws := hXw x hxX'
    have hyw : y ∈ ws := hXw y hyX'
    have hya : ¬ G.Adj y a := by
      rw [hyP 1 a hP1a]; omega
    have hxa' : G.Adj a x := (hxP 1 a hP1a).mpr (by omega) |>.symm
    obtain ⟨hxAB, hyAB⟩ := hleap x hxX' y hyX' hxy hnxy hxa' (fun h1 => hya h1.symm)
    have haw1 : ¬ G.Adj a y := fun h1 => hya h1.symm
    have hstrip := extend_AB H.S (H.wsS x hxw) (H.wsS y hyw) hnxy hxy hxAB hyAB
    have hPb : P[P.length - 2]? = some b := by
      rw [hPlen, show R.length + 2 - 2 = (R.length - 1) + 1 by omega]
      exact hPRidx _ _ H.Rl
    have hxa : G.Adj a x := (hxP 1 a hP1a).mpr (by omega) |>.symm
    have hxb : ¬ G.Adj b x := fun h' => by
      have := (hxP _ b hPb).mp h'.symm; omega
    have hyb : G.Adj b y := ((hyP _ b hPb).mpr (by omega)).symm
    have hint : ∀ v ∈ R, v ≠ a → v ≠ b → ¬ G.Adj v x ∧ ¬ G.Adj v y := by
      intro v hv hva hvb
      obtain ⟨j, hj, hjv⟩ := mem_getElem? hv
      have hj0 : j ≠ 0 := by rintro rfl; rw [H.R0] at hjv; exact hva (Option.some.inj hjv).symm
      have hjl : j ≠ R.length - 1 := by
        rintro rfl; rw [H.Rl] at hjv; exact hvb (Option.some.inj hjv).symm
      have hPv := hPRidx j v hjv
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := (hxP _ v hPv).mp h'.symm; omega
      · have := (hyP _ v hPv).mp h'.symm; omega
    have hban : IsBanister G (A ∪ {x}) C (B ∪ {y}) R := by
      refine ⟨H.hR.1, fun v hv => ?_, a, b, H.hRa, H.hRb, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · have h1 := hRout v hv
        have h2 : v ≠ x := fun he => hRws v hv (he ▸ hxw)
        have h3 : v ≠ y := fun he => hRws v hv (he ▸ hyw)
        simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at h1 ⊢
        tauto
      · have h1 := H.aS
        have h2 : a ≠ x := fun he => H.ax (he ▸ H.wsx x hxw)
        have h3 : a ≠ y := fun he => H.ax (he ▸ H.wsx y hyw)
        simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at h1 ⊢
        tauto
      · intro s hs
        rcases mem_pair_cases hs with hs | rfl
        · exact H.aA s hs
        · exact hxa
      · intro s hs
        rcases hs with hs | hs
        · rcases mem_pair_cases hs with hs | rfl
          · exact H.aL.2.2 s (Or.inl hs)
          · exact haw1
        · exact H.aL.2.2 s (Or.inr hs)
      · have h1 := H.hb.1
        have h2 : b ≠ x := fun he => hbws (he ▸ hxw)
        have h3 : b ≠ y := fun he => hbws (he ▸ hyw)
        simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at h1 ⊢
        tauto
      · intro s hs
        rcases mem_pair_cases hs with hs | rfl
        · exact H.hb.2.1 s hs
        · exact hyb
      · intro s hs
        rcases hs with hs | hs
        · rcases mem_pair_cases hs with hs | rfl
          · exact H.hb.2.2 s (Or.inl hs)
          · exact hxb
        · exact H.hb.2.2 s (Or.inr hs)
      · intro v hv hva hvb s hs
        rcases hs with (hs | hs) | hs
        · rcases mem_pair_cases hs with hs | rfl
          · exact H.int v hv hva hvb s (by simp [hs])
          · exact (hint v hv hva hvb).1
        · rcases mem_pair_cases hs with hs | rfl
          · exact H.int v hv hva hvb s (by simp [hs])
          · exact (hint v hv hva hvb).2
        · exact H.int v hv hva hvb s (by simp [hs])
    exact max_contra H.hK.1 ⟨hstrip, hban, by omega⟩ Set.subset_union_left
      Set.subset_union_left subset_rfl (x := x) (by simp) (H.wsS x hxw)
  · 
    have hRlen : R.length = 2 := by omega
    have hv1a : v1 = a := Option.some.inj (hv1.symm.trans hP1a)
    have hP2b : P[2]? = some b := by
      have := hPRidx 1 b (by have := H.Rl; rwa [show R.length - 1 = 1 by omega] at this)
      simpa using this
    have hv2b : v2 = b := Option.some.inj (hv2.symm.trans hP2b)
    subst hv1a; subst hv2b
    have hbL : v2 ∉ v1 :: ws := by
      simp only [List.mem_cons, not_or]; exact ⟨H.ab.symm, hbws⟩
    have hQl : Q[Q.length - 1]? = some v2 := by rw [← List.getLast?_eq_getElem?]; exact hQ2
    have hQ0 : Q[0]? = some v1 := by rw [← List.head?_eq_getElem?]; exact hQ1
    have heq := mono_path_eq H.AP hQ (by rw [hQ1]; rfl) hQ2 hbL (by
      intro v hv hvb
      obtain ⟨i, hi, hiv⟩ := mem_getElem? hv
      by_cases hi0 : i = 0
      · subst hi0; rw [hQ0] at hiv; cases hiv; exact List.mem_cons_self
      · have hil : i + 1 < Q.length := by
          by_contra hc
          have : i = Q.length - 1 := by omega
          rw [this, hQl] at hiv; exact hvb (Option.some.inj hiv).symm
        exact List.mem_cons_of_mem _ (hXw v (List.mem_toFinset.mp (hQX i v hiv (by omega) hil))))
    have hab : G.Adj v1 v2 := by
      have := (isInducedPath_adj_iff H.hR.1 H.R0
        (by have := H.Rl; rwa [show R.length - 1 = 1 by omega] at this))
      exact this.mpr (by omega)
    have hQ3 : 3 ≤ Q.length := by
      by_contra hc
      have hpos : 0 < Q.length := List.length_pos_iff.mpr hQ.1
      have hQ2' : Q.length = 2 := by
        rcases (show Q.length = 1 ∨ Q.length = 2 by omega) with h1 | h1
        · rw [h1] at hQl; rw [hQl] at hQ0; exact absurd (Option.some.inj hQ0) H.ab.symm
        · exact h1
      have := (isInducedPath_adj_iff hQ hQ0 (by rw [hQ2'] at hQl; exact hQl)).mpr (by omega)
      exact (cadj.mp this).2 hab
    set m := Q.length - 2 with hm
    have hQeq : Q = v1 :: ws.take m ++ [v2] := by
      rw [heq, show Q.length - 1 = m + 1 by omega, List.take_succ_cons]
    have hmn : m ≤ ws.length := by
      have := congrArg List.length hQeq
      simp only [List.length_append, List.length_cons, List.length_take, List.length_nil] at this
      omega
    have hme : Even m := by
      obtain ⟨k, hk⟩ := hQe; exact ⟨k - 1, by omega⟩
    have hn := claim1 H
    refine ⟨hn, Or.inr ⟨hRlen, m, hme, by omega, ?_, by rw [← hQeq]; exact hQ⟩⟩
    exact lt_of_le_of_ne hmn (odd_succ_ne_even hme hn)
theorem claim2_noWc [Fintype V] [DecidableEq V] (H : Hyp G A C B r₀ xs b R a ws h) {wn : V}
    (hwn : ws.getLast? = some wn) (hbwn : b ≠ wn)
    {R1 R2 : List V} {a1 a2 b1 b2 : V} (hst : IsStep G A C B R1 R2) (ha1 : R1.head? = some a1)
    (ha2 : R2.head? = some a2) (hb1 : R1.getLast? = some b1) (hb2 : R2.getLast? = some b2)
    (ha1A : a1 ∈ A) (ha2A : a2 ∈ A) (hb1B : b1 ∈ B) (hb2B : b2 ∈ B) (hwa1 : G.Adj wn a1)
    (hno : ∀ x ∈ R, ¬ ∀ w ∈ ws, G.Adj x w) : Goal G b R a ws := by
  have ha1W : ∀ w ∈ ws, G.Adj a1 w := by
    intro w hw
    by_cases hw' : w = wn
    · subst hw'; exact hwa1.symm
    · exact (mtraj_Acomplete H.mt hwn w hw hw' a1 ha1A).symm
  have hb2W : ∀ w ∈ ws, G.Adj b2 w := fun w hw => (H.wsB w hw b2 hb2B).symm
  refine noWc_gen H hwn hbwn hst ha1 ha2 hb1 hb2 ha1A ha2A hb1B hb2B (fun x hx => hx) H.wsAP
    ha1W hb2W (hno a (List.mem_of_mem_head? H.hRa)) (hno b (List.mem_of_getLast? H.hRb))
    (fun u hu _ _ _ hcu _ => hno u hu hcu) ?_
  intro x hxw y hyw hxy hnxy hxa hya
  obtain ⟨w1, hw1, -, haw1⟩ := H.w1
  have hyw1 : y = w1 := by
    by_contra hne
    exact hya ((H.a_adj hw1 y hyw).mpr hne)
  subst hyw1
  have hws0 : ws[0]? = some y := by rw [← List.head?_eq_getElem?]; exact hw1
  obtain ⟨jx, -, hjx⟩ := mem_getElem? hxw
  have hxadj := isInducedPath_adj_iff H.wsAP hws0 hjx
  rw [cadj] at hxadj
  have hjx1 : jx = 1 := by
    have := hxadj.mp ⟨hxy.symm, fun h' => hnxy h'.symm⟩
    omega
  subst hjx1
  have hn := claim1 H
  have hlen3 : 3 ≤ ws.length := by
    have := (List.getElem?_eq_some_iff.mp hjx).1
    obtain ⟨k, hk⟩ := hn; omega
  have hwsl : ws[ws.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact hwn
  have hxwn : x ≠ wn := by
    intro he; rw [he] at hjx; have := nodup_idx H.wsAP.2.1 hjx hwsl; omega
  have hywn : y ≠ wn := by
    intro he; rw [he] at hws0; have := nodup_idx H.wsAP.2.1 hws0 hwsl; omega
  constructor
  · rintro s (hs | hs)
    · exact mtraj_Acomplete H.mt hwn x hxw hxwn s hs
    · exact H.wsB x hxw s hs
  · rintro s (hs | hs)
    · exact mtraj_Acomplete H.mt hwn y hyw hywn s hs
    · exact H.wsB y hyw s hs
theorem claim2_link [Fintype V] [DecidableEq V] (H : Hyp G A C B r₀ xs b R a ws h) {wn : V}
    (hwn : ws.getLast? = some wn) (hbwn : b ≠ wn)
    {R1 R2 : List V} {a1 a2 b1 b2 : V} (hst : IsStep G A C B R1 R2) (ha1 : R1.head? = some a1)
    (ha2 : R2.head? = some a2) (hb1 : R1.getLast? = some b1) (hb2 : R2.getLast? = some b2)
    (ha1A : a1 ∈ A) (ha2A : a2 ∈ A) (hb1B : b1 ∈ B) (hb2B : b2 ∈ B) (hwa1 : G.Adj wn a1)
    (hwa2 : ¬ G.Adj wn a2) {v : V} (hvR : v ∈ R) (hvb : v ≠ b) (hvW : ∀ w ∈ ws, G.Adj v w) :
    False := by
  classical
  have hAB := H.S.1.1
  have hAC := H.S.1.2.1
  have hBC := H.S.1.2.2.1
  obtain ⟨-, hna2b1⟩ := step_a1b2 hAB hst ha1 ha2 hb1 hb2 ha1A ha2A hb1B hb2B
  set Wc : V → Prop := fun x => ∀ w ∈ ws, G.Adj x w with hWc
  have hbws : b ∉ ws := fun hb => hbwn (H.b_ws hwn hb)
  obtain ⟨w1, hw1, -, haw1⟩ := H.w1
  have hw1m : w1 ∈ ws := List.mem_of_mem_head? hw1
  have hwnm : wn ∈ ws := List.mem_of_getLast? hwn
  obtain ⟨i, p, hip, hpW, hmin⟩ := exists_first Wc ⟨v, hvR, hvW⟩
  have hRnd := H.hR.1.2.1
  have hi0 : i ≠ 0 := by
    rintro rfl; rw [H.R0] at hip; cases hip; exact haw1 (hpW w1 hw1m)
  have hiR : i + 1 < R.length := by
    obtain ⟨iv, -, hiv⟩ := mem_getElem? hvR
    have hle : i ≤ iv := by
      by_contra hc; exact hmin iv (by omega) v hiv hvW
    have hivl : iv ≠ R.length - 1 := by
      rintro rfl; rw [H.Rl] at hiv; exact hvb (Option.some.inj hiv).symm
    have := (List.getElem?_eq_some_iff.mp hiv).1
    omega
  set P0 := R.take (i + 1) with hP0
  have hP0m : ∀ x ∈ P0, x ∈ R := fun x hx => List.mem_of_mem_take hx
  have hP0b : ∀ x ∈ P0, x ≠ b := by
    intro x hx hxb
    obtain ⟨j, hj, hjx⟩ := mem_take_idx hx
    rw [hxb] at hjx
    have := nodup_idx hRnd hjx H.Rl
    omega
  have hP0W := first_prefix Wc hRnd hip hpW hmin
  have hb2W : Wc b2 := fun w hw => H.wsB w hw b2 hb2B |>.symm
  obtain ⟨j2, q, hjq, hqW, hmin2⟩ := exists_first (L := R2) Wc ⟨b2, List.mem_of_getLast? hb2, hb2W⟩
  have hR2nd := hst.2.1.1.2.1
  have hj0 : j2 ≠ 0 := by
    rintro rfl
    rw [← List.head?_eq_getElem?, ha2] at hjq; cases hjq; exact hwa2 (hqW wn hwnm).symm
  set P2 := R2.take (j2 + 1) with hP2
  have hP2m : ∀ x ∈ P2, x ∈ R2 := fun x hx => List.mem_of_mem_take hx
  have hP2W := first_prefix Wc hR2nd hjq hqW hmin2
  have hR2S : ∀ y ∈ R2, y ∈ A ∪ B ∪ C := fun y hy => by
    have := rung_mem hst.2.1 hy; exact this
  have hR2A : ∀ y ∈ R2, (y ∈ A ↔ y = a2) :=
    (rung_head_last hAB hAC hBC hst.2.1 ha2 hb2).1
  have ha1S : a1 ∈ A ∪ B ∪ C := by simp [ha1A]
  have ha1R2 : a1 ∉ R2 := hst.2.2.1 a1 (List.mem_of_mem_head? ha1)
  have E01 : ∀ x ∈ P0, (G.Adj x a1 ↔ x = a) := by
    intro x hx
    rw [H.R_S x (hP0m x hx) a1 ha1S]
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact h1
      · exact absurd h1 (hP0b x hx)
    · intro h1; exact Or.inl ⟨h1, ha1A⟩
  have E02 : ∀ x ∈ P0, ∀ y ∈ P2, (G.Adj x y ↔ x = a ∧ y = a2) := by
    intro x hx y hy
    rw [H.R_S x (hP0m x hx) y (hR2S y (hP2m y hy)), ← hR2A y (hP2m y hy)]
    constructor
    · rintro (h1 | ⟨h1, -⟩)
      · exact h1
      · exact absurd h1 (hP0b x hx)
    · intro h1; exact Or.inl h1
  have E12 : ∀ y ∈ P2, (G.Adj a1 y ↔ y = a2) := by
    intro y hy
    rw [hst.2.2.2 a1 (List.mem_of_mem_head? ha1) y (hP2m y hy), ha1, ha2, hb1, hb2]
    simp only [Option.some.injEq, true_and]
    constructor
    · rintro (h1 | ⟨h1, -⟩)
      · exact h1.symm
      · exact absurd (h1 ▸ hb1B) (Set.disjoint_left.mp hAB ha1A)
    · intro h1; exact Or.inl h1.symm
  have hlen0 : P0.length = i + 1 := take_len hip
  have hlen2 : P2.length = j2 + 1 := take_len hjq
  have hX := isConnectedSet_of_path H.wsAP
  have h28 := SPGT.Tools.lemma_2_8 G H.berge {w | w ∈ ws} hX ![a, a1, a2] ![p, a1, q]
    ![P0, [a1], P2]
    (by
      intro t; fin_cases t
      · exact isInducedPath_take H.hR.1 (by omega)
      · exact lp_single G a1
      · exact isInducedPath_take hst.2.1.1 (by omega))
    (by
      intro t; fin_cases t
      · exact take_head H.hRa
      · rfl
      · exact take_head ha2)
    (by
      intro t; fin_cases t
      · exact take_last hip
      · rfl
      · exact take_last hjq)
    (by
      intro s t hst' x hx hx'
      fin_cases s <;> fin_cases t <;> simp at hst' hx hx'
      · exact H.Rout x (hP0m x hx) (hx' ▸ ha1S)
      · exact H.Rout x (hP0m x hx) (hR2S x (hP2m x hx'))
      · exact H.Rout x (hP0m x hx') (hx ▸ ha1S)
      · exact ha1R2 (hx ▸ hP2m x hx')
      · exact H.Rout x (hP0m x hx') (hR2S x (hP2m x hx))
      · exact ha1R2 (hx' ▸ hP2m x hx))
    (by
      intro s t hst' x hx y hy
      fin_cases s <;> fin_cases t <;> simp at hst' hx hy ⊢
      · subst hy; rw [E01 x hx]; simp
      · exact E02 x hx y hy
      · subst hx; rw [G.adj_comm, E01 y hy]; simp
      · subst hx; rw [E12 y hy]; simp
      · rw [G.adj_comm, E02 y hy x hx]; tauto
      · subst hy; rw [G.adj_comm, E12 x hx]; simp)
    (by
      intro t x hx hxX
      fin_cases t <;> simp at hx
      · exact hbws (H.Rws x (hP0m x hx) hxX ▸ hxX)
      · exact H.wsS x hxX (hx ▸ ha1S)
      · exact H.wsS x hxX (hR2S x (hP2m x hx)))
    (by
      intro t x hx
      fin_cases t <;> simp at hx ⊢
      · exact hP0W x hx
      · rw [hx]
        refine ⟨fun _ => rfl, fun _ w hw => ?_⟩
        by_cases hw' : w = wn
        · subst hw'; exact hwa1.symm
        · exact (mtraj_Acomplete H.mt hwn w hw hw' a1 ha1A).symm
      · exact hP2W x hx)
  rcases h28 with ⟨s, t, hst', hs1, ht1⟩ | ⟨k, s, t, hst', hsk, htk, hk1, hs2, ht2, hall⟩
  · fin_cases s <;> fin_cases t <;> simp at hst' hs1 ht1 <;> omega
  · have hb1W : StrongPerfectGraph.Main.IsCompleteTo G b1 {w | w ∈ ws} :=
      fun w hw => (H.wsB w hw b1 hb1B).symm
    have hb1a : ¬ G.Adj b1 a := fun h' => H.aL.2.2 b1 (by simp [hb1B]) h'.symm
    have := hall b1 hb1W
    fin_cases k <;> fin_cases s <;> fin_cases t <;> simp at hst' hsk htk hk1 hs2 ht2 this <;>
      first | omega | (rcases this with h' | h' <;> first | exact hb1a h' | exact hna2b1 h'.symm)
theorem claim2 [Fintype V] [DecidableEq V] (H : Hyp G A C B r₀ xs b R a ws h) {wn : V}
    (hwn : ws.getLast? = some wn) (hA1 : ∃ a' ∈ A, G.Adj wn a') : Goal G b R a ws := by
  have hA2 := H.mt.2.2.1 wn hwn
  have hbwn : b ≠ wn := by
    rintro rfl
    obtain ⟨a', ha', hadj⟩ := hA1
    exact H.hb.2.2 a' (by simp [ha']) hadj
  obtain ⟨R1, R2, a1, a2, hst, ha1, ha2, hwa1, hwa2⟩ :=
    step_split H.S (G.Adj wn) hA1 hA2
  obtain ⟨a1', b1, a2', b2, ha1', hb1, ha2', hb2, ha1A, hb1B, ha2A, hb2B⟩ := step_ends hst
  rw [ha1] at ha1'; cases ha1'
  rw [ha2] at ha2'; cases ha2'
  by_cases hno : ∀ x ∈ R, ¬ ∀ w ∈ ws, G.Adj x w
  · exact claim2_noWc H hwn hbwn hst ha1 ha2 hb1 hb2 ha1A ha2A hb1B hb2B hwa1 hno
  by_cases hv : ∃ v ∈ R, v ≠ b ∧ ∀ w ∈ ws, G.Adj v w
  · obtain ⟨v, hvR, hvb, hvW⟩ := hv
    exact (claim2_link H hwn hbwn hst ha1 ha2 hb1 hb2 ha1A ha2A hb1B hb2B hwa1 hwa2 hvR hvb
      hvW).elim
  push Not at hno hv
  obtain ⟨x0, hx0, hx0W⟩ := hno
  refine ⟨claim1 H, Or.inl fun x hx => ⟨fun hW => ?_, ?_⟩⟩
  · by_contra hxb; exact (hv x hx hxb) |>.elim (fun w ⟨hw, hn⟩ => hn (hW w hw))
  · rintro rfl
    by_cases hx0b : x0 = x
    · rw [← hx0b]; exact hx0W
    · obtain ⟨w, hw, hn⟩ := hv x0 hx0 hx0b; exact absurd (hx0W w hw) hn
theorem claim3 [Fintype V] [DecidableEq V] (H : Hyp G A C B r₀ xs b R a ws h) {wn : V}
    (hwn : ws.getLast? = some wn) (hA0 : ∀ a' ∈ A, ¬ G.Adj wn a') {s : ℕ}
    (hs : xs[s]? = some wn) :
    ∃ R' r' h', SPGT.IsOptimalBanister G A C B xs wn R' ∧ R'.head? = some r' ∧
      SPGT.IsEarliestNonnbr G xs xs.length r' h' ∧ h' < s ∧
      (∀ x ∈ R, x ≠ a → ∀ y ∈ R', y ≠ wn → x ≠ y ∧ ¬ G.Adj x y) ∧ r' ≠ a ∧ b ≠ wn ∧
      (∀ x ∈ R, x ∉ R') := by
  obtain ⟨R0, r0, hR0, hr0, hw0, h'', y, hlt, hy, hny⟩ := H.hxs.2.2.2 s wn hs hA0
  obtain ⟨R', r', h', hopt, hr', he, hle⟩ := exists_optimal hR0 hr0 hw0 hy hny
  have hsh : s ≤ h := traj_birth_ge H.nd H.hws H.hbirth (List.mem_of_getLast? hwn) hs
  have hh' : h' < h := by omega
  obtain ⟨y', hy', hny'⟩ := he.2.1
  have hsep := banister_sep H.Ane H.hopt H.hR H.hRa H.hRb hopt.1 hr' hopt.2.1 hh' hy' hny'
  have hr'a : r' ≠ a := by
    rintro rfl; exact hny' (H.hbirth.2.2 h' hh' y' hy')
  have hbwn : b ≠ wn := by
    rintro rfl
    exact H.hopt ⟨R', r', h', hopt.1, hr', hopt.2.1, he, hh'⟩
  refine ⟨R', r', h', hopt, hr', he, by omega, hsep, hr'a, hbwn, ?_⟩
  intro x hx hxR'
  by_cases hxa : x = a
  · subst hxa
    exact hr'a (banister_mem_Acomplete hopt.1 hr' H.Ane hxR' H.aA).symm
  · by_cases hxw : x = wn
    · subst hxw
      exact hbwn (banister_mem_Bcomplete H.hR H.hRb H.Bne hx
        (H.wsB x (List.mem_of_getLast? hwn))).symm
    · exact (hsep x hx hxa x hxR' hxw).1 rfl
structure H4 (G : SimpleGraph V) (A C B : Set V) (r₀ xs : List V) (b : V) (R : List V) (a : V)
    (ws : List V) (h : ℕ) (wn : V) (R' : List V) (r' : V) (h' : ℕ) (vs R1 R2 : List V)
    (a1 b1 a2 b2 : V) : Prop where
  H : Hyp G A C B r₀ xs b R a ws h
  hwn : ws.getLast? = some wn
  hn1 : ws = [wn]
  hA0 : ∀ a' ∈ A, ¬ G.Adj wn a'
  hopt' : SPGT.IsOptimalBanister G A C B xs wn R'
  hr' : R'.head? = some r'
  he' : SPGT.IsEarliestNonnbr G xs xs.length r' h'
  hh' : h' < h
  hsep : ∀ x ∈ R, x ≠ a → ∀ y ∈ R', y ≠ wn → x ≠ y ∧ ¬ G.Adj x y
  hr'a : r' ≠ a
  hbwn : b ≠ wn
  hdis : ∀ x ∈ R, x ∉ R'
  hV : SPGT.IsTrajectory G A xs r' vs
  hIH : Goal G wn R' r' vs
  hst : IsStep G A C B R1 R2
  ha1 : R1.head? = some a1
  hb1 : R1.getLast? = some b1
  ha2 : R2.head? = some a2
  hb2 : R2.getLast? = some b2
  ha1A : a1 ∈ A
  hb1B : b1 ∈ B
  ha2A : a2 ∈ A
  hb2B : b2 ∈ B
  hvm : ∃ vm, vs.getLast? = some vm ∧ ¬ G.Adj vm a1
section c4
variable {wn : V} {R' : List V} {r' : V} {h' : ℕ} {vs R1 R2 : List V} {a1 b1 a2 b2 : V}
theorem H4.aw (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    ¬ G.Adj a wn := by
  obtain ⟨w1, hw1, -, haw1⟩ := D.H.w1
  rw [D.hn1] at hw1; simp at hw1; subst hw1; exact haw1
theorem H4.wnR' (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    R'.getLast? = some wn := D.hopt'.2.1
theorem H4.ban (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    IsBanister G A C B R' := D.hopt'.1
theorem H4.R'S (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    ∀ x ∈ R', ∀ s ∈ A ∪ B ∪ C, G.Adj x s ↔ (x = r' ∧ s ∈ A) ∨ (x = wn ∧ s ∈ B) :=
  ban_S D.H.Ane D.ban D.hr' D.wnR'
theorem H4.r'wn (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) : r' ≠ wn := by
  obtain ⟨hL, hRs, -⟩ := banister_ends D.ban D.hr' D.wnR'
  exact leftStar_ne_rightStar D.H.Ane hL hRs
theorem H4.vs_a (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    ∀ v ∈ vs, G.Adj a v := by
  intro v hv
  have hvx := D.hV.2.2.choose_spec.choose_spec.2.2.2.2.1 v hv
  obtain ⟨iv, -, hiv⟩ := mem_getElem? hvx
  have := traj_birth_ge D.H.nd D.hV D.he' hv hiv
  exact D.H.hbirth.2.2 iv (by have := D.hh'; omega) v hiv
theorem H4.vs_x (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    ∀ v ∈ vs, v ∈ xs := D.hV.2.2.choose_spec.choose_spec.2.2.2.2.1
theorem H4.wn_vs (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    wn ∉ vs := by
  intro hv
  obtain ⟨w1, hw1, hxh, -⟩ := D.H.w1
  rw [D.hn1] at hw1; simp at hw1; rw [← hw1] at hxh
  obtain ⟨iv, -, hiv⟩ := mem_getElem? (D.vs_x wn hv)
  have := traj_birth_ge D.H.nd D.hV D.he' hv hiv
  have := nodup_idx D.H.nd hiv hxh
  have := D.hh'
  omega
theorem H4.vsAP (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    IsInducedPath Gᶜ vs := by
  have hne : vs ≠ [] := D.hV.2.2.choose_spec.choose_spec.2.2.2.1
  have := lp_drop (traj_antipath D.H.nd D.hV) (t := 1)
    (by simp; exact List.length_pos_iff.mpr hne)
  simpa using this
theorem H4.R'even [Fintype V] [DecidableEq V]
    (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) : Even R'.length := by
  have := (banister_rung_odd G D.H.berge D.H.prism A C B D.H.S R' D.ban).2
  have h2 := ban_len D.H.Ane D.ban D.hr' D.wnR'
  obtain ⟨k, hk⟩ := this; exact ⟨k + 1, by omega⟩
theorem H4.Reven [Fintype V] [DecidableEq V]
    (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) : Even R.length := by
  have := D.H.Rodd
  have h2 := D.H.R2
  obtain ⟨k, hk⟩ := this; exact ⟨k + 1, by omega⟩
theorem H4.R1even [Fintype V] [DecidableEq V]
    (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) : Even R1.length := by
  have := (banister_rung_odd G D.H.berge D.H.prism A C B D.H.S R' D.ban).1 R1 D.hst.1
  have h2 := rung_len D.H.S D.hst.1
  obtain ⟨k, hk⟩ := this; exact ⟨k + 1, by omega⟩
theorem H4.R1ends (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    ∀ v ∈ R1, (v ∈ A ↔ v = a1) ∧ (v ∈ B ↔ v = b1) := by
  have hS := D.H.S
  have h1 := rung_head_last hS.1.1 hS.1.2.1 hS.1.2.2.1 D.hst.1 D.ha1 D.hb1
  exact fun v hv => ⟨h1.1 v hv, h1.2 v hv⟩
theorem H4.R1S (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    ∀ v ∈ R1, v ∈ A ∪ B ∪ C := fun v hv => rung_mem D.hst.1 hv
theorem H4.wn_S (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    ∀ s ∈ A ∪ B ∪ C, G.Adj wn s ↔ s ∈ B := by
  intro s hs
  rw [D.R'S wn (List.mem_of_getLast? D.wnR') s hs]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
    · exact absurd h1.symm D.r'wn
    · exact h1
  · intro h1; exact Or.inr ⟨rfl, h1⟩
theorem H4.wnR (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) : wn ∉ R := by
  intro hw
  have := banister_mem_Bcomplete D.H.hR D.H.hRb D.H.Bne hw
    (D.H.wsB wn (List.mem_of_getLast? D.hwn))
  exact D.hbwn this.symm
theorem claim4a [Fintype V] [DecidableEq V]
    (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    ∃ y ∈ R', G.Adj a y := by
  classical
  by_contra hnone
  push Not at hnone
  have H := D.H
  have hAB := H.S.1.1
  obtain ⟨vm, hvm, hvma1⟩ := D.hvm
  have ha1S : a1 ∈ A ∪ B ∪ C := by simp [D.ha1A]
  have hb2S : b2 ∈ A ∪ B ∪ C := by simp [D.hb2B]
  have hwnR' : wn ∈ R' := List.mem_of_getLast? D.wnR'
  have hr'R' : r' ∈ R' := List.mem_of_mem_head? D.hr'
  have haR' : a ∉ R' := fun h' => hnone a h' |> fun h'' => by
    exact D.hdis a (List.mem_of_mem_head? H.hRa) h'
  rcases D.hIH.2 with hb1' | ⟨hlen2, m, hme, hm1, hmlt, hQ⟩
  · 
    have hP1 : IsInducedPath G (a1 :: R') := by
      refine lp_cons D.ban.1 (fun h' => D.ban.2.1 a1 h' ha1S) (fun x hx => ?_)
      rw [G.adj_comm, D.R'S x hx a1 ha1S, D.hr']
      simp only [Option.some.injEq]
      constructor
      · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
        · exact h1.symm
        · exact absurd h1 (Set.disjoint_left.mp hAB D.ha1A)
      · intro h1; exact Or.inl ⟨h1.symm, D.ha1A⟩
    have hP : IsInducedPath G (a :: a1 :: R') := by
      refine lp_cons hP1 ?_ (fun x hx => ?_)
      · simp only [List.mem_cons, not_or]
        exact ⟨fun he => H.aS (he ▸ ha1S), haR'⟩
      · simp only [List.head?_cons, Option.some.injEq]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact iff_of_true (H.aA x D.ha1A) rfl
        · refine iff_of_false (hnone x hx) ?_
          rintro rfl; exact D.ban.2.1 a1 hx ha1S
    have hvsX := lp_finset_connected D.vsAP
    have hPlen : Even (a :: a1 :: R').length := by
      obtain ⟨k, hk⟩ := D.R'even; exact ⟨k + 1, by simp; omega⟩
    have hwnV : ∀ x ∈ vs.toFinset, G.Adj wn x := by
      intro x hx
      exact ((hb1' wn hwnR').mpr rfl) x (List.mem_toFinset.mp hx)
    have hmemP : ∀ v ∈ a :: a1 :: R', v = a ∨ v = a1 ∨ v ∈ R' := by
      intro v hv; simp only [List.mem_cons] at hv; tauto
    have hVc : ∀ u ∈ a :: a1 :: R', (∀ x ∈ vs.toFinset, G.Adj u x) → u = a ∨ u = wn := by
      intro u hu hc
      rcases hmemP u hu with rfl | rfl | hu
      · exact Or.inl rfl
      · exact absurd (hc vm (List.mem_toFinset.mpr (List.mem_of_getLast? hvm))) (fun h' => hvma1 h'.symm)
      · exact Or.inr ((hb1' u hu).mp (fun w hw => hc w (List.mem_toFinset.mpr hw)))
    obtain ⟨i, u, hi0, hil, hiu, hadj⟩ := cor21_lists H.berge hvsX hP hPlen
      (by
        intro v hv hvX
        have hvX' := List.mem_toFinset.mp hvX
        rcases hmemP v hv with rfl | rfl | hv
        · exact H.ax (D.vs_x _ hvX')
        · exact H.xs_notin _ (D.vs_x _ hvX') ha1S
        · by_cases hvw : v = wn
          · subst hvw; exact D.wn_vs hvX'
          · have := D.vs_x v hvX'
            have hB := H.hxs.2.1 v this
            obtain ⟨b', hb'⟩ := H.Bne
            have := (D.R'S v hv b' (by simp [hb'])).mp (hB b' hb')
            rcases this with ⟨h1, h2⟩ | ⟨h1, -⟩
            · exact Set.disjoint_left.mp hAB h2 hb'
            · exact hvw h1)
      rfl (last_cons (last_cons D.wnR'))
      (fun x hx => D.vs_a x (List.mem_toFinset.mp hx)) hwnV
      (by
        intro i' u w hu hw hcu hcw
        have hadj : G.Adj u w := (isInducedPath_adj_iff hP hu hw).mpr (Or.inl rfl)
        rcases hVc u (List.mem_of_getElem? hu) hcu with rfl | rfl <;>
          rcases hVc w (List.mem_of_getElem? hw) hcw with rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact D.aw hadj
        · exact D.aw hadj.symm
        · exact G.loopless.irrefl _ hadj)
      (v := b2) (fun h' => H.xs_notin _ (D.vs_x _ (List.mem_toFinset.mp h')) hb2S)
      (fun x hx => (H.hxs.2.1 x (D.vs_x x (List.mem_toFinset.mp hx)) b2 D.hb2B).symm)
    · 
      have hu0 : u ≠ a := by
        intro he; rw [he] at hiu
        have := nodup_idx hP.2.1 hiu (rfl : (a :: a1 :: R')[0]? = some a); omega
      have hlast : (a :: a1 :: R')[(a :: a1 :: R').length - 1]? = some wn := by
        rw [← List.getLast?_eq_getElem?]; exact last_cons (last_cons D.wnR')
      have huwn : u ≠ wn := by
        intro he; rw [he] at hiu
        have := nodup_idx hP.2.1 hiu hlast; omega
      rcases hmemP u (List.mem_of_getElem? hiu) with rfl | rfl | hu
      · exact hu0 rfl
      · obtain ⟨hn, -⟩ := step_a1b2 hAB D.hst D.ha1 D.ha2 D.hb1 D.hb2 D.ha1A D.ha2A D.hb1B D.hb2B
        exact hn hadj.symm
      · rw [G.adj_comm, D.R'S u hu b2 hb2S] at hadj
        rcases hadj with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact Set.disjoint_left.mp hAB h1 D.hb2B
        · exact huwn h1
  · 
    have hr'x : r' ∉ xs := by
      intro hx
      have := banister_mem_Bcomplete D.ban D.wnR' H.Bne hr'R' (H.hxs.2.1 r' hx)
      exact D.r'wn this
    have hlenQ : (r' :: vs.take m ++ [wn]).length = m + 2 := by
      simp only [List.length_append, List.length_cons, List.length_take, List.length_nil]
      omega
    have hodd := apex_odd2 (H := Gᶜ) H.berge.2 hQ (by omega) (u := r') (w := wn) (z := a) rfl
      (by rw [List.getLast?_append]; simp)
      (by
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false, not_or]
        exact ⟨D.hr'a.symm, fun h' => H.ax (D.vs_x a (List.mem_of_mem_take h')),
          (H.wn_ne_a D.hwn).symm⟩)
      (by
        intro x hx
        rw [cadj]
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | hx | rfl
        · exact iff_of_true ⟨D.hr'a, fun h' => hnone x hr'R' h'.symm⟩ (Or.inl rfl)
        · have hxv := List.mem_of_mem_take hx
          refine iff_of_false (fun h' => h'.2 (D.vs_a x hxv).symm) ?_
          rintro (rfl | rfl)
          · exact hr'x (D.vs_x x hxv)
          · exact D.wn_vs hxv
        · exact iff_of_true ⟨H.wn_ne_a D.hwn, fun h' => D.aw h'.symm⟩ (Or.inr rfl))
    rw [hlenQ] at hodd
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨k', hk'⟩ := hme
    omega
theorem H4.R'vs (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    ∀ v ∈ R', v ∉ vs := by
  intro v hv hvX
  have hAB := D.H.S.1.1
  by_cases hvw : v = wn
  · subst hvw; exact D.wn_vs hvX
  · have hB := D.H.hxs.2.1 v (D.vs_x v hvX)
    obtain ⟨b', hb'⟩ := D.H.Bne
    rcases (D.R'S v hv b' (by simp [hb'])).mp (hB b' hb') with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Set.disjoint_left.mp hAB h2 hb'
    · exact hvw h1
theorem H4.aR' (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) : a ∉ R' :=
  D.hdis a (List.mem_of_mem_head? D.H.hRa)
theorem claim4b [Fintype V] [DecidableEq V]
    (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    ∀ y ∈ R', G.Adj a y ↔ y = r' := by
  classical
  have H := D.H
  have hAB := H.S.1.1
  obtain ⟨y0, hy0, hay0⟩ := claim4a D
  have hR'nd := D.ban.1.2.1
  have hR'0 : R'[0]? = some r' := by rw [← List.head?_eq_getElem?]; exact D.hr'
  have hR'l : R'[R'.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact D.wnR'
  have key : ∀ y ∈ R', y ≠ r' → ¬ G.Adj a y := by
    intro y hy hyr hay
    obtain ⟨iy, -, hiy⟩ := mem_getElem? hy
    have hiy0 : iy ≠ 0 := by rintro rfl; rw [hR'0] at hiy; exact hyr (Option.some.inj hiy).symm
    obtain ⟨i, z, hiz, haz, hmax⟩ := exists_last (G.Adj a) ⟨y, hy, hay⟩
    have hiyi : iy ≤ i := by
      by_contra hc; exact hmax iy (by omega) y hiy hay
    have hil : i + 1 < R'.length := by
      have := (List.getElem?_eq_some_iff.mp hiz).1
      by_contra hc
      have : i = R'.length - 1 := by omega
      rw [this, hR'l] at hiz; cases hiz; exact D.aw haz
    have hlen3 : 3 ≤ R'.length := by omega
    have hb1' : ∀ x ∈ R', (∀ w ∈ vs, G.Adj x w) ↔ x = wn := by
      rcases D.hIH.2 with h1 | ⟨h2, -⟩
      · exact h1
      · omega
    set T := R'.drop i with hT
    have hTi : IsInducedPath G T := lp_drop D.ban.1 (by omega)
    have hTm : ∀ x ∈ T, ∃ j, i ≤ j ∧ R'[j]? = some x := fun x hx => mem_drop_idx hx
    have hTr' : ∀ x ∈ T, x ≠ r' := by
      intro x hx he
      obtain ⟨j, hj, hjx⟩ := hTm x hx
      rw [he] at hjx; have := nodup_idx hR'nd hjx hR'0; omega
    have hP : IsInducedPath G (a :: T) := by
      refine lp_cons hTi (fun h' => D.aR' (List.mem_of_mem_drop h')) (fun x hx => ?_)
      rw [drop_head hiz]
      simp only [Option.some.injEq]
      obtain ⟨j, hj, hjx⟩ := hTm x hx
      constructor
      · intro hax
        by_cases hji : j = i
        · subst hji; rw [hiz] at hjx; exact (Option.some.inj hjx)
        · exact absurd hax (hmax j (by omega) x hjx)
      · rintro rfl; exact haz
    have hPlen : (a :: T).length = R'.length - i + 1 := by simp [hT]
    have hb1S : b1 ∈ A ∪ B ∪ C := by simp [D.hb1B]
    have hodd : ¬ Even (a :: T).length := by
      intro hev
      have hVc : ∀ u ∈ a :: T, (∀ x ∈ vs.toFinset, G.Adj u x) → u = a ∨ u = wn := by
        intro u hu hc
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Or.inl rfl
        · exact Or.inr ((hb1' u (List.mem_of_mem_drop hu)).mp
            (fun w hw => hc w (List.mem_toFinset.mpr hw)))
      obtain ⟨i', u, hi0, hil', hiu, hadj⟩ := cor21_lists H.berge (lp_finset_connected D.vsAP) hP
        hev
        (by
          intro v hv hvX
          have hvX' := List.mem_toFinset.mp hvX
          rcases List.mem_cons.mp hv with rfl | hv
          · exact H.ax (D.vs_x _ hvX')
          · exact D.R'vs v (List.mem_of_mem_drop hv) hvX')
        rfl (last_cons (drop_last (by omega) D.wnR'))
        (fun x hx => D.vs_a x (List.mem_toFinset.mp hx))
        (fun x hx => ((hb1' wn (List.mem_of_getLast? D.wnR')).mpr rfl) x (List.mem_toFinset.mp hx))
        (by
          intro i'' u w hu hw hcu hcw
          have hadj : G.Adj u w := (isInducedPath_adj_iff hP hu hw).mpr (Or.inl rfl)
          rcases hVc u (List.mem_of_getElem? hu) hcu with rfl | rfl <;>
            rcases hVc w (List.mem_of_getElem? hw) hcw with rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact D.aw hadj
          · exact D.aw hadj.symm
          · exact G.loopless.irrefl _ hadj)
        (v := b1) (fun h' => H.xs_notin _ (D.vs_x _ (List.mem_toFinset.mp h')) hb1S)
        (fun x hx => (H.hxs.2.1 x (D.vs_x x (List.mem_toFinset.mp hx)) b1 D.hb1B).symm)
      have hu0 : u ≠ a := by
        intro he; rw [he] at hiu
        have := nodup_idx hP.2.1 hiu (rfl : (a :: T)[0]? = some a); omega
      have hlast : (a :: T)[(a :: T).length - 1]? = some wn := by
        rw [← List.getLast?_eq_getElem?]; exact last_cons (drop_last (by omega) D.wnR')
      have huwn : u ≠ wn := by
        intro he; rw [he] at hiu
        have := nodup_idx hP.2.1 hiu hlast; omega
      rcases List.mem_cons.mp (List.mem_of_getElem? hiu) with he | hu
      · exact hu0 he
      · rw [G.adj_comm, D.R'S u (List.mem_of_mem_drop hu) b1 hb1S] at hadj
        rcases hadj with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact Set.disjoint_left.mp hAB h1 D.hb1B
        · exact huwn h1
    have hR1 := D.R1ends
    have hev := hole_even3 H.berge.1 hP (lp_reverse D.hst.1.1) (p0 := a) (pk := wn) (q0 := b1)
      (ql := a1) rfl (last_cons (drop_last (by omega) D.wnR'))
      (by rw [List.head?_reverse]; exact D.hb1) (by rw [List.getLast?_reverse]; exact D.ha1)
      (by
        intro x hx hx'
        have hx1 := D.R1S x (List.mem_reverse.mp hx')
        rcases List.mem_cons.mp hx with rfl | hx
        · exact H.aS hx1
        · exact D.ban.2.1 x (List.mem_of_mem_drop hx) hx1)
      (by
        intro x hx y hy
        have hy1 := List.mem_reverse.mp hy
        have hyS := D.R1S y hy1
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [H.a_S y hyS, (hR1 y hy1).1]
          constructor
          · intro h1; exact Or.inr ⟨rfl, h1⟩
          · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
            · exact absurd h1 (H.wn_ne_a D.hwn).symm
            · exact h1
        · rw [D.R'S x (List.mem_of_mem_drop hx) y hyS, (hR1 y hy1).2]
          constructor
          · rintro (⟨h1, -⟩ | h1)
            · exact absurd h1 (hTr' x hx)
            · exact Or.inl h1
          · rintro (h1 | ⟨h1, -⟩)
            · exact Or.inr h1
            · exact absurd (h1 ▸ List.mem_of_mem_drop hx) D.aR')
      (by rw [hPlen, List.length_reverse]; have := rung_len H.S D.hst.1; omega)
    have hR1e := D.R1even
    rw [List.length_reverse] at hev
    apply hodd
    obtain ⟨k, hk⟩ := hR1e
    obtain ⟨k', hk'⟩ := hev
    exact ⟨k' - k, by omega⟩
  intro y hy
  constructor
  · intro hay; by_contra hyr; exact key y hy hyr hay
  · rintro rfl
    by_cases h0 : y0 = y
    · rw [← h0]; exact hay0
    · exact absurd hay0 (key y0 hy0 h0)
theorem claim4c [Fintype V] [DecidableEq V]
    (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) :
    ∃ y ∈ R, G.Adj wn y := by
  by_contra hnone
  push Not at hnone
  have H := D.H
  have hAB := H.S.1.1
  have h4b := claim4b D
  have hb1S : b1 ∈ A ∪ B ∪ C := by simp [D.hb1B]
  have hb1a : b1 ≠ a := fun he => H.aS (he ▸ hb1S)
  have hq : IsInducedPath G (b1 :: R.reverse) := by
    refine lp_cons (lp_reverse H.hR.1) (fun h' => H.Rout b1 (List.mem_reverse.mp h') hb1S)
      (fun x hx => ?_)
    have hx' := List.mem_reverse.mp hx
    rw [List.head?_reverse, H.hRb, G.adj_comm, H.R_S x hx' b1 hb1S]
    simp only [Option.some.injEq]
    constructor
    · rintro (⟨-, h1⟩ | ⟨h1, -⟩)
      · exact absurd D.hb1B (Set.disjoint_left.mp hAB h1)
      · exact h1.symm
    · intro h1; exact Or.inr ⟨h1.symm, D.hb1B⟩
  have hev := hole_even3 H.berge.1 D.ban.1 hq (p0 := r') (pk := wn) (q0 := b1) (ql := a) D.hr'
    D.wnR' rfl (last_cons (by rw [List.getLast?_reverse]; exact H.hRa))
    (by
      intro x hx hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact D.ban.2.1 x hx hb1S
      · exact D.hdis x (List.mem_reverse.mp hx') hx)
    (by
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [D.R'S x hx y hb1S]
        constructor
        · rintro (⟨-, h1⟩ | ⟨h1, -⟩)
          · exact absurd D.hb1B (Set.disjoint_left.mp hAB h1)
          · exact Or.inl ⟨h1, rfl⟩
        · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
          · exact Or.inr ⟨h1, D.hb1B⟩
          · exact absurd h1 hb1a
      · have hy' := List.mem_reverse.mp hy
        by_cases hxw : x = wn
        · subst hxw
          refine iff_of_false (hnone y hy') ?_
          rintro (⟨-, h1⟩ | ⟨h1, -⟩)
          · exact H.Rout y hy' (h1 ▸ hb1S)
          · exact D.r'wn h1.symm
        · by_cases hya : y = a
          · subst hya
            rw [G.adj_comm, h4b x hx]
            constructor
            · intro h1; exact Or.inr ⟨h1, rfl⟩
            · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
              · exact absurd h1 hxw
              · exact h1
          · refine iff_of_false (fun h1 => (D.hsep y hy' hya x hx hxw).2 h1.symm) ?_
            rintro (⟨h1, -⟩ | ⟨-, h1⟩)
            · exact hxw h1
            · exact hya h1)
    (by have := ban_len H.Ane D.ban D.hr' D.wnR'; have := H.R2; simp; omega)
  obtain ⟨k1, hk1⟩ := D.R'even
  obtain ⟨k2, hk2⟩ := D.Reven
  obtain ⟨k3, hk3⟩ := hev
  simp only [List.length_cons, List.length_reverse] at hk3
  omega
theorem claim4 [Fintype V] [DecidableEq V]
    (D : H4 G A C B r₀ xs b R a ws h wn R' r' h' vs R1 R2 a1 b1 a2 b2) : Goal G b R a ws := by
  classical
  have H := D.H
  have hAB := H.S.1.1
  have h4b := claim4b D
  obtain ⟨y0, hy0, hwy0⟩ := claim4c D
  have hn := claim1 H
  by_cases hu : ∀ y ∈ R, G.Adj wn y → y = b
  · refine ⟨hn, Or.inl fun x hx => ?_⟩
    rw [D.hn1]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    constructor
    · intro h1; exact hu x hx h1.symm
    · rintro rfl; rw [← hu y0 hy0 hwy0]; exact hwy0.symm
  exfalso
  push Not at hu
  obtain ⟨y, hy, hwy, hyb⟩ := hu
  have hRnd := H.hR.1.2.1
  obtain ⟨j, z, hjz, hwz, hmin⟩ := exists_first (G.Adj wn) ⟨y, hy, hwy⟩
  have hjl : j + 1 < R.length := by
    obtain ⟨iy, -, hiy⟩ := mem_getElem? hy
    have hle : j ≤ iy := by by_contra hc; exact hmin iy (by omega) y hiy hwy
    have hne : iy ≠ R.length - 1 := by
      rintro rfl; rw [H.Rl] at hiy; exact hyb (Option.some.inj hiy).symm
    have := (List.getElem?_eq_some_iff.mp hiy).1
    omega
  set T := R.take (j + 1) with hT
  have hTi : IsInducedPath G T := isInducedPath_take H.hR.1 (by omega)
  have hTR : ∀ x ∈ T, x ∈ R := fun x hx => List.mem_of_mem_take hx
  have hTb : ∀ x ∈ T, x ≠ b := by
    intro x hx he
    obtain ⟨k, hk, hkx⟩ := mem_take_idx hx
    rw [he] at hkx; have := nodup_idx hRnd hkx H.Rl; omega
  have hTw : ∀ x ∈ T, (G.Adj wn x ↔ x = z) := by
    intro x hx
    obtain ⟨k, hk, hkx⟩ := mem_take_idx hx
    constructor
    · intro h1
      by_cases hkj : k = j
      · subst hkj; rw [hjz] at hkx; exact (Option.some.inj hkx).symm
      · exact absurd h1 (hmin k (by omega) x hkx)
    · rintro rfl; exact hwz
  have hP : IsInducedPath G (wn :: T.reverse) := by
    refine lp_cons (lp_reverse hTi) (fun h1 => D.wnR (hTR wn (List.mem_reverse.mp h1)))
      (fun x hx => ?_)
    rw [List.head?_reverse, take_last hjz, hTw x (List.mem_reverse.mp hx)]
    simp only [Option.some.injEq]
    exact eq_comm
  have hPl : (wn :: T.reverse).getLast? = some a :=
    last_cons (by rw [List.getLast?_reverse]; exact take_head H.hRa)
  have hPlen : (wn :: T.reverse).length = j + 2 := by
    simp only [List.length_cons, List.length_reverse, hT, take_len hjz]
  have hmemP : ∀ x ∈ wn :: T.reverse, x = wn ∨ x ∈ T := by
    intro x hx
    rcases List.mem_cons.mp hx with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (List.mem_reverse.mp h1)
  have hR'2 := ban_len H.Ane D.ban D.hr' D.wnR'
  have hR'nd := D.ban.1.2.1
  have hR'l : R'[R'.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact D.wnR'
  have hzz : R'[R'.length - 2]? = some (R'[R'.length - 2]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  set zz := R'[R'.length - 2]'(by omega) with hzzdef
  have he1 : R'.length - 1 = (R'.length - 2) + 1 := by omega
  have hq : IsInducedPath G (R'.take (R'.length - 1)) := isInducedPath_take D.ban.1 (by omega)
  have hqm : ∀ x ∈ R'.take (R'.length - 1), x ∈ R' := fun x hx => List.mem_of_mem_take hx
  have hqw : ∀ x ∈ R'.take (R'.length - 1), x ≠ wn := by
    intro x hx he
    obtain ⟨k, hk, hkx⟩ := mem_take_idx hx
    rw [he] at hkx; have := nodup_idx hR'nd hkx hR'l; omega
  have hev1 := hole_even3 H.berge.1 hP hq (p0 := wn) (pk := a) (q0 := r') (ql := zz) rfl hPl
    (by rw [he1]; exact take_head D.hr') (by rw [he1]; exact take_last hzz)
    (by
      intro x hx hx'
      rcases hmemP x hx with rfl | hx
      · exact hqw x hx' rfl
      · exact D.hdis x (hTR x hx) (hqm x hx'))
    (by
      intro x hx w hw
      rcases hmemP x hx with rfl | hx
      · obtain ⟨k, hk, hkw⟩ := mem_take_idx hw
        rw [isInducedPath_adj_iff D.ban.1 hR'l hkw]
        constructor
        · intro h1
          right; refine ⟨rfl, ?_⟩
          have : k = R'.length - 2 := by omega
          rw [this, hzz] at hkw; exact (Option.some.inj hkw).symm
        · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
          · exact absurd h1 (H.wn_ne_a D.hwn)
          · rw [h1] at hkw
            have := nodup_idx hR'nd hkw hzz
            omega
      · by_cases hxa : x = a
        · subst hxa
          rw [h4b w (hqm w hw)]
          constructor
          · intro h1; exact Or.inl ⟨rfl, h1⟩
          · rintro (⟨-, h1⟩ | ⟨h1, -⟩)
            · exact h1
            · exact absurd h1.symm (H.wn_ne_a D.hwn)
        · refine iff_of_false (D.hsep x (hTR x hx) hxa w (hqm w hw) (hqw w hw)).2 ?_
          rintro (⟨h1, -⟩ | ⟨h1, -⟩)
          · exact hxa h1
          · exact D.wnR (h1 ▸ hTR x hx))
    (by
      have hj0 : j ≠ 0 := by
        rintro rfl; rw [H.R0] at hjz; cases hjz; exact D.aw hwz.symm
      rw [hPlen, List.length_take]; omega)
  have hR1 := D.R1ends
  have hev2 := hole_even3 H.berge.1 hP D.hst.1.1 (p0 := wn) (pk := a) (q0 := a1) (ql := b1) rfl
    hPl D.ha1 D.hb1
    (by
      intro x hx hx'
      have hS := D.R1S x hx'
      rcases hmemP x hx with rfl | hx
      · exact H.wsS x (List.mem_of_getLast? D.hwn) hS
      · exact H.Rout x (hTR x hx) hS)
    (by
      intro x hx w hw
      have hwS := D.R1S w hw
      rcases hmemP x hx with rfl | hx
      · rw [D.wn_S w hwS, (hR1 w hw).2]
        constructor
        · intro h1; exact Or.inr ⟨rfl, h1⟩
        · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
          · exact absurd h1 (H.wn_ne_a D.hwn)
          · exact h1
      · rw [H.R_S x (hTR x hx) w hwS, (hR1 w hw).1]
        constructor
        · rintro (h1 | ⟨h1, -⟩)
          · exact Or.inl h1
          · exact absurd h1 (hTb x hx)
        · rintro (h1 | ⟨h1, -⟩)
          · exact Or.inl h1
          · exact absurd (h1 ▸ hTR x hx) D.wnR)
    (by rw [hPlen]; have := rung_len H.S D.hst.1; omega)
  have hR1e := D.R1even
  have hR'e := D.R'even
  rw [hPlen] at hev1 hev2
  simp only [List.length_take] at hev1
  obtain ⟨k1, hk1⟩ := hev1
  obtain ⟨k2, hk2⟩ := hev2
  obtain ⟨k3, hk3⟩ := hR1e
  obtain ⟨k4, hk4⟩ := hR'e
  omega
end c4
structure H5 (G : SimpleGraph V) (A C B : Set V) (r₀ xs : List V) (b : V) (R : List V) (a : V)
    (ws : List V) (h : ℕ) (wn : V) (R' : List V) (r' : V) (l : List V) : Prop where
  H : Hyp G A C B r₀ xs b R a ws h
  hwn : ws.getLast? = some wn
  hA0 : ∀ a' ∈ A, ¬ G.Adj wn a'
  hopt' : SPGT.IsOptimalBanister G A C B xs wn R'
  hr' : R'.head? = some r'
  hsep : ∀ x ∈ R, x ≠ a → ∀ y ∈ R', y ≠ wn → x ≠ y ∧ ¬ G.Adj x y
  hr'a : r' ≠ a
  hbwn : b ≠ wn
  hdis : ∀ x ∈ R, x ∉ R'
  hl : ws = l ++ [wn]
  hn3 : 3 ≤ ws.length
section c5
variable {wn : V} {R' : List V} {r' : V} {l : List V}
theorem H5.ban (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : IsBanister G A C B R' := D.hopt'.1
theorem H5.wnR' (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : R'.getLast? = some wn :=
  D.hopt'.2.1
theorem H5.wnRS (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : IsRightStar G A C B wn :=
  (banister_ends D.ban D.hr' D.wnR').2.1
theorem H5.r'LS (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : IsLeftStar G A C B r' :=
  (banister_ends D.ban D.hr' D.wnR').1
theorem H5.R'S (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) :
    ∀ x ∈ R', ∀ s ∈ A ∪ B ∪ C, G.Adj x s ↔ (x = r' ∧ s ∈ A) ∨ (x = wn ∧ s ∈ B) :=
  ban_S D.H.Ane D.ban D.hr' D.wnR'
theorem H5.lnd (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : wn ∉ l := by
  have := D.H.wsAP.2.1
  rw [D.hl, List.nodup_append] at this
  exact fun hw => this.2.2 wn hw wn (by simp) rfl
theorem H5.lws (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : ∀ x ∈ l, x ∈ ws := by
  intro x hx; rw [D.hl]; exact List.mem_append_left _ hx
theorem H5.lne (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : ∀ x ∈ l, x ≠ wn :=
  fun x hx he => D.lnd (he ▸ hx)
theorem H5.lA (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : ∀ x ∈ l, ∀ a' ∈ A, G.Adj x a' :=
  fun x hx => mtraj_Acomplete D.H.mt D.hwn x (D.lws x hx) (D.lne x hx)
theorem H5.lAB (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : ∀ x ∈ l, ∀ s ∈ A ∪ B, G.Adj x s := by
  rintro x hx s (hs | hs)
  · exact D.lA x hx s hs
  · exact D.H.wsB x (D.lws x hx) s hs
theorem H5.ws_cases (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) :
    ∀ x ∈ ws, x ∈ l ∨ x = wn := by
  intro x hx; rw [D.hl] at hx
  rcases List.mem_append.mp hx with h1 | h1
  · exact Or.inl h1
  · simp at h1; exact Or.inr h1
theorem H5.lAP (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : IsInducedPath Gᶜ l := by
  have hpos : 0 < l.length := by
    have := D.hn3; rw [D.hl] at this; simp at this; omega
  have := isInducedPath_take D.H.wsAP (n := l.length) hpos
  rwa [D.hl, List.take_left] at this
theorem H5.w1l (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) {w1 : V} (hw1 : ws.head? = some w1) :
    w1 ∈ l := by
  have hpos : 0 < l.length := by
    have := D.hn3; rw [D.hl] at this; simp at this; omega
  rw [D.hl, List.head?_append] at hw1
  obtain ⟨x, hx⟩ : ∃ x, l.head? = some x := by
    cases l with
    | nil => simp at hpos
    | cons y t => exact ⟨y, rfl⟩
  rw [hx] at hw1; simp at hw1; subst hw1
  exact List.mem_of_mem_head? hx
theorem H5.a_l (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : ¬ ∀ x ∈ l, G.Adj a x := by
  obtain ⟨w1, hw1, -, haw1⟩ := D.H.w1
  exact fun h1 => haw1 (h1 w1 (D.w1l hw1))
theorem H5.Rws (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) : ∀ x ∈ R, x ∉ ws := by
  intro x hx hxw
  have := D.H.Rws x hx hxw
  subst this
  exact D.hbwn (D.H.b_ws D.hwn hxw)
theorem H5.wn_S (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) :
    ∀ s ∈ A ∪ B ∪ C, G.Adj wn s ↔ s ∈ B := by
  intro s hs
  constructor
  · intro hadj
    by_contra hsB
    have : s ∈ A ∪ C := by
      rcases hs with (h1 | h1) | h1
      · exact Or.inl h1
      · exact absurd h1 hsB
      · exact Or.inr h1
    exact D.wnRS.2.2 s this hadj
  · exact D.wnRS.2.1 s
theorem claim5 [Fintype V] [DecidableEq V] (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) :
    C = ∅ := by
  classical
  have H := D.H
  rw [Set.eq_empty_iff_forall_notMem]
  intro c hc
  obtain ⟨R1, R2, hst, hcR1⟩ := step_through H.S (v := c) (by simp [hc])
  obtain ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, ha1A, hb1B, ha2A, hb2B⟩ := step_ends hst
  have hAB := H.S.1.1
  have hR1i := hst.1.1
  have hR1nd := hR1i.2.1
  have hends := rung_head_last hAB H.S.1.2.1 H.S.1.2.2.1 hst.1 ha1 hb1
  have hR1S : ∀ v ∈ R1, v ∈ A ∪ B ∪ C := fun v hv => rung_mem hst.1 hv
  have hR10 : R1[0]? = some a1 := by rw [← List.head?_eq_getElem?]; exact ha1
  have hR1l : R1[R1.length - 1]? = some b1 := by rw [← List.getLast?_eq_getElem?]; exact hb1
  have hlc : ∃ v ∈ C, ∀ x ∈ l, G.Adj v x := by
    by_contra hnone
    push Not at hnone
    have hev : Even R1.length := by
      have := (banister_rung_odd G H.berge H.prism A C B H.S R' D.ban).1 R1 hst.1
      have h2 := rung_len H.S hst.1
      obtain ⟨k, hk⟩ := this; exact ⟨k + 1, by omega⟩
    have hpair : ∀ (i : ℕ) (u w : V), R1[i]? = some u → R1[i + 1]? = some w →
        (∀ x ∈ l.toFinset, G.Adj u x) → (∀ x ∈ l.toFinset, G.Adj w x) → False := by
      intro i u w hu hw hcu hcw
      have hil : i + 1 < R1.length := (List.getElem?_eq_some_iff.mp hw).1
      have hmid : ∀ (j : ℕ) (v : V), R1[j]? = some v → 0 < j → j + 1 < R1.length → v ∈ C := by
        intro j v hj hj0 hjl
        have hv := List.mem_of_getElem? hj
        have hva : v ≠ a1 := by
          intro he; rw [he] at hj; have := nodup_idx hR1nd hj hR10; omega
        have hvb : v ≠ b1 := by
          intro he; rw [he] at hj; have := nodup_idx hR1nd hj hR1l; omega
        obtain ⟨a', b', h1, h2, -, -, hC'⟩ := hst.1.2
        rw [ha1] at h1; rw [hb1] at h2
        cases h1; cases h2
        exact hC' v hv hva hvb
      obtain ⟨ic, -, hic⟩ := mem_getElem? hcR1
      have hc0 : ic ≠ 0 := by
        intro h0; subst h0; rw [hR10] at hic; cases hic
        exact Set.disjoint_left.mp H.S.1.2.1 ha1A hc
      have hcl : ic + 1 < R1.length := by
        have := (List.getElem?_eq_some_iff.mp hic).1
        by_contra hcc
        have : ic = R1.length - 1 := by omega
        rw [this, hR1l] at hic; cases hic
        exact Set.disjoint_left.mp H.S.1.2.2.1 hb1B hc
      by_cases hi0 : i = 0
      · subst hi0
        obtain ⟨x, hx, hnx⟩ := hnone w (hmid 1 w hw (by omega) (by omega))
        exact hnx (hcw x (List.mem_toFinset.mpr hx))
      · obtain ⟨x, hx, hnx⟩ := hnone u (hmid i u hu (by omega) (by omega))
        exact hnx (hcu x (List.mem_toFinset.mpr hx))
    obtain ⟨i, u, hi0, hil, hiu, hadj⟩ := cor21_lists H.berge (lp_finset_connected D.lAP) hR1i hev
      (fun v hv hvX => H.wsS v (D.lws v (List.mem_toFinset.mp hvX)) (hR1S v hv)) ha1 hb1
      (fun x hx => (D.lA x (List.mem_toFinset.mp hx) a1 ha1A).symm)
      (fun x hx => (H.wsB x (D.lws x (List.mem_toFinset.mp hx)) b1 hb1B).symm)
      hpair (v := b2)
      (fun h1 => H.wsS b2 (D.lws b2 (List.mem_toFinset.mp h1)) (by simp [hb2B]))
      (fun x hx => (H.wsB x (D.lws x (List.mem_toFinset.mp hx)) b2 hb2B).symm)
    have huR1 := List.mem_of_getElem? hiu
    rcases (hst.2.2.2 u huR1 b2 (List.mem_of_getLast? hb2)).mp hadj.symm with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h1' : R1[0]? = some u := by rw [← List.head?_eq_getElem?]; exact h1
      have := nodup_idx hR1nd hiu h1'; omega
    · have h1' : R1[R1.length - 1]? = some u := by rw [← List.getLast?_eq_getElem?]; exact h1
      have := nodup_idx hR1nd hiu h1'; omega
  obtain ⟨v, hvC, hvl⟩ := hlc
  have hvS : v ∈ A ∪ B ∪ C := by simp [hvC]
  have hodd := apex_odd2 (H := Gᶜ) H.berge.2 H.AP (by have := D.hn3; simp; omega)
    (u := a) (w := wn) (z := v) rfl (last_cons D.hwn)
    (by
      intro hv
      rcases List.mem_cons.mp hv with h1 | h1
      · exact H.aS (h1 ▸ hvS)
      · exact H.wsS v h1 hvS)
    (by
      intro x hx
      rw [cadj]
      rcases List.mem_cons.mp hx with hxa | hxw
      · subst hxa
        refine iff_of_true ⟨fun he => H.aS (he ▸ hvS), H.aL.2.2 v (by simp [hvC])⟩ (Or.inl rfl)
      · rcases D.ws_cases x hxw with hxl | hxn
        · refine iff_of_false (fun h1 => h1.2 (hvl x hxl).symm) ?_
          rintro (he | he)
          · exact H.ax (he ▸ H.wsx _ hxw)
          · exact D.lnd (he ▸ hxl)
        · subst hxn
          exact iff_of_true ⟨fun he => H.wsS x hxw (he ▸ hvS), D.wnRS.2.2 v (by simp [hvC])⟩
            (Or.inr rfl))
  have hn := claim1 H
  simp only [List.length_cons] at hodd
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨k', hk'⟩ := hn
  omega
end c5
theorem Hyp.A_nonadj (H : Hyp G A C B r₀ xs b R a ws h) : ∀ a' ∈ A, ∃ b' ∈ B, ¬ G.Adj a' b' := by
  intro a' ha'
  obtain ⟨R1, R2, hst, ha1⟩ := step_at_A H.S ha'
  obtain ⟨a1, b1, a2, b2, ha1', hb1, ha2, hb2, ha1A, hb1B, ha2A, hb2B⟩ := step_ends hst
  rw [ha1] at ha1'; cases ha1'
  exact ⟨b2, hb2B, (step_a1b2 H.S.1.1 hst ha1 ha2 hb1 hb2 ha1A ha2A hb1B hb2B).1⟩
theorem Hyp.B_nonadj (H : Hyp G A C B r₀ xs b R a ws h) : ∀ b' ∈ B, ∃ a' ∈ A, ¬ G.Adj a' b' := by
  intro b' hb'
  obtain ⟨R1, R2, hst, hbR⟩ := step_through H.S (v := b') (by simp [hb'])
  obtain ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, ha1A, hb1B, ha2A, hb2B⟩ := step_ends hst
  have := ((rung_head_last H.S.1.1 H.S.1.2.1 H.S.1.2.2.1 hst.1 ha1 hb1).2 b' hbR).mp hb'
  subst this
  exact ⟨a2, ha2A, (step_a1b2 H.S.1.1 hst ha1 ha2 hb1 hb2 ha1A ha2A hb1B hb2B).2⟩
section c6
variable {wn : V} {R' : List V} {r' : V} {l : List V}
theorem claim6 [Fintype V] [DecidableEq V] (D : H5 G A C B r₀ xs b R a ws h wn R' r' l)
    (hbX : ¬ ∀ x ∈ l, G.Adj b x)
    (hno : ∀ u ∈ R, ∀ w ∈ R, G.Adj u w → (∀ x ∈ l, G.Adj u x) → (∀ x ∈ l, G.Adj w x) → False) :
    Goal G b R a ws := by
  have H := D.H
  obtain ⟨a0, ha0⟩ := H.Ane
  obtain ⟨R1, R2, hst, ha1⟩ := step_at_A H.S ha0
  obtain ⟨a1, b1, a2, b2, ha1', hb1, ha2, hb2, ha1A, hb1B, ha2A, hb2B⟩ := step_ends hst
  exact noWc_gen H D.hwn D.hbwn hst ha1' ha2 hb1 hb2 ha1A ha2A hb1B hb2B D.lws D.lAP
    (fun x hx => (D.lA x hx a1 ha1A).symm) (fun x hx => (H.wsB x (D.lws x hx) b2 hb2B).symm)
    D.a_l hbX hno (fun x hx y hy _ _ _ _ => ⟨D.lAB x hx, D.lAB y hy⟩)
theorem H5.no_apex [Fintype V] [DecidableEq V] (D : H5 G A C B r₀ xs b R a ws h wn R' r' l)
    {v : V} (hvL : v ∉ a :: ws) (hva : ¬ G.Adj v a) (hvw : ¬ G.Adj v wn)
    (hvl : ∀ x ∈ l, G.Adj v x) : False := by
  have H := D.H
  have hodd := apex_odd2 (H := Gᶜ) H.berge.2 H.AP (by have := D.hn3; simp; omega)
    (u := a) (w := wn) (z := v) rfl (last_cons D.hwn) hvL
    (by
      intro x hx
      rw [cadj]
      rcases List.mem_cons.mp hx with hxa | hxw
      · subst hxa
        exact iff_of_true ⟨fun he => hvL (he ▸ List.mem_cons_self), fun h1 => hva h1.symm⟩
          (Or.inl rfl)
      · rcases D.ws_cases x hxw with hxl | hxn
        · refine iff_of_false (fun h1 => h1.2 (hvl x hxl).symm) ?_
          rintro (he | he)
          · exact H.ax (he ▸ H.wsx _ hxw)
          · exact D.lnd (he ▸ hxl)
        · subst hxn
          exact iff_of_true ⟨fun he => hvL (he ▸ List.mem_cons_of_mem _ hxw),
            fun h1 => hvw h1.symm⟩ (Or.inr rfl))
  have hn := claim1 H
  simp only [List.length_cons] at hodd
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨k', hk'⟩ := hn
  omega
theorem H5.kill (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) (hC : C = ∅) {x y : V}
    (hSt : IsStepConnected Gᶜ (B ∪ {x}) ∅ (A ∪ {y})) (hxS : x ∉ A ∪ B ∪ C)
    (hxL : x ∉ a :: ws) (hyL : y ∉ a :: ws) (hax : ¬ G.Adj a x) (hay : G.Adj a y)
    (hwx : G.Adj wn x) (hwy : ¬ G.Adj wn y) (hlx : ∀ w ∈ l, G.Adj w x)
    (hly : ∀ w ∈ l, G.Adj w y) : False := by
  have H := D.H
  have hban : IsBanister Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) (a :: ws) := by
    refine compl_banister H.AP ?_ rfl (last_cons D.hwn) H.aA hay
      (fun b' hb' => H.aL.2.2 b' (Or.inl hb')) hax D.wnRS.2.1 hwx D.hA0 hwy ?_
    · intro v hv
      have h1 := H.aws_out v hv
      refine ⟨fun h2 => h1 (by simp [h2]), fun h2 => h1 (by simp [h2]), ?_, ?_⟩
      · rintro rfl; exact hxL hv
      · rintro rfl; exact hyL hv
    · intro v hv hva hvw
      rcases List.mem_cons.mp hv with h1 | h1
      · exact absurd h1 hva
      rcases D.ws_cases v h1 with h2 | h2
      · exact ⟨D.lA v h2, H.wsB v h1, hlx v h2, hly v h2⟩
      · exact absurd h2 hvw
  have hst : IsStaircase Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) (a :: ws) :=
    ⟨hSt, hban, by have := D.hn3; simp; omega⟩
  exact compl_contra H.hK hC hst (by intro s hs; rcases hs with hs | hs <;> simp [hs])
    (by simp) hxS
theorem H5.R'even [Fintype V] [DecidableEq V] (D : H5 G A C B r₀ xs b R a ws h wn R' r' l) :
    Even R'.length := by
  have := (banister_rung_odd G D.H.berge D.H.prism A C B D.H.S R' D.ban).2
  have h2 := ban_len D.H.Ane D.ban D.hr' D.wnR'
  obtain ⟨k, hk⟩ := this; exact ⟨k + 1, by omega⟩
theorem claim7a [Fintype V] [DecidableEq V] (D : H5 G A C B r₀ xs b R a ws h wn R' r' l)
    (hnoW : ∀ x ∈ R, ¬ ∀ w ∈ ws, G.Adj x w)
    (h6 : ¬ ((¬ ∀ x ∈ l, G.Adj b x) ∧ (∀ u ∈ R, ∀ w ∈ R, G.Adj u w → (∀ x ∈ l, G.Adj u x) →
      (∀ x ∈ l, G.Adj w x) → False))) :
    (∀ x ∈ l, G.Adj b x) ∧ ¬ G.Adj b wn ∧ R.length = 2 ∧ G.Adj a b := by
  have H := D.H
  have huniq : ∀ v ∈ R, (∀ x ∈ l, G.Adj v x) → R[1]? = some v ∧ ¬ G.Adj v wn := by
    intro v hv hvl
    have hvw : ¬ G.Adj v wn := by
      intro hw
      apply hnoW v hv
      intro x hx
      rcases D.ws_cases x hx with h1 | h1
      · exact hvl x h1
      · exact h1 ▸ hw
    have hva : v ≠ a := by rintro rfl; exact D.a_l hvl
    have hadj : G.Adj v a := by
      by_contra hn
      exact D.no_apex (v := v) (by
        intro hm
        rcases List.mem_cons.mp hm with h1 | h1
        · exact hva h1
        · exact D.Rws v hv h1) hn hvw hvl
    obtain ⟨i, -, hi⟩ := mem_getElem? hv
    have := (isInducedPath_adj_iff H.hR.1 hi H.R0).mp hadj
    have hi1 : i = 1 := by omega
    subst hi1
    exact ⟨hi, hvw⟩
  have hbl : ∀ x ∈ l, G.Adj b x := by
    by_contra hbn
    refine h6 ⟨hbn, ?_⟩
    intro u hu w hw huw hul hwl
    have h1 := (huniq u hu hul).1
    have h2 := (huniq w hw hwl).1
    have := Option.some.inj (h1.symm.trans h2)
    subst this
    exact G.irrefl huw
  obtain ⟨hR1b, hbw⟩ := huniq b (List.mem_of_getLast? H.hRb) hbl
  have hRlen : R.length = 2 := by
    have := nodup_idx H.hR.1.2.1 hR1b H.Rl
    have := H.R2; omega
  have hab : G.Adj a b := by
    rw [isInducedPath_adj_iff H.hR.1 H.R0 hR1b]; left; rfl
  exact ⟨hbl, hbw, hRlen, hab⟩
theorem claim7_leap [Fintype V] [DecidableEq V] (D : H5 G A C B r₀ xs b R a ws h wn R' r' l)
    (hC : C = ∅) (hbl : ∀ x ∈ l, G.Adj b x) (hbw : ¬ G.Adj b wn) (hab : G.Adj a b)
    {a2 x y : V} (ha2A : a2 ∈ A) (hxX : x = a2 ∨ x ∈ R'.take (R'.length - 1))
    (hyX : y = a2 ∨ y ∈ R'.take (R'.length - 1)) (hxL : x ∉ a :: ws) (hyL : y ∉ a :: ws)
    (hxy : G.Adj x y) (hxa : ¬ G.Adj a x) (hxw : ∀ w ∈ ws, G.Adj w x) (hya : G.Adj a y)
    (hyl : ∀ w ∈ l, G.Adj w y) (hyw : ¬ G.Adj wn y) : False := by
  have H := D.H
  have hR'S := D.R'S
  have hR'nd := D.ban.1.2.1
  have hm2 : 2 ≤ R'.length := ban_len H.Ane D.ban D.hr' D.wnR'
  have hmev := D.R'even
  have hR'0 : R'[0]? = some r' := by rw [← List.head?_eq_getElem?]; exact D.hr'
  have hR'l : R'[R'.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact D.wnR'
  have hwnx : G.Adj wn x := hxw wn (List.mem_of_getLast? D.hwn)
  have hxT : x ∈ R'.take (R'.length - 1) := by
    rcases hxX with rfl | h1
    · exact absurd hwnx (D.hA0 x ha2A)
    · exact h1
  obtain ⟨k, hk, hkx⟩ := mem_take_idx hxT
  have hk2 : k = R'.length - 2 := by
    have := (isInducedPath_adj_iff D.ban.1 hR'l hkx).mp hwnx; omega
  have hr'wn : r' ≠ wn := leftStar_ne_rightStar H.Ane D.r'LS D.wnRS
  have hbR : b ∈ R := List.mem_of_getLast? H.hRb
  have hlw : ∀ w ∈ l, G.Adj w x := fun w hw => hxw w (D.lws w hw)
  by_cases hm : R'.length = 2
  · 
    have hxr : x = r' := by
      rw [hm] at hk2; subst hk2
      exact Option.some.inj (hkx.symm.trans hR'0)
    subst hxr
    have hsp := D.hsep b hbR H.ab.symm x (List.mem_of_mem_head? D.hr') hr'wn
    have hSt := extend_compl_star H.S.1.1 H.Ane H.Bne H.A_nonadj H.B_nonadj (x := x) (y := b)
      (fun h1 => D.r'LS.1 (by simp [h1])) (fun h1 => D.r'LS.1 (by simp [h1]))
      (fun h1 => H.hb.1 (by simp [h1])) (fun h1 => H.hb.1 (by simp [h1]))
      (fun h1 => hsp.2 h1.symm) (fun h1 => hsp.1 h1.symm) D.r'LS.2.1
      (fun b' hb' => D.r'LS.2.2 b' (Or.inl hb')) H.hb.2.1 (fun a' ha' => H.hb.2.2 a' (Or.inl ha'))
    refine D.kill hC hSt D.r'LS.1 hxL ?_ hxa hab hwnx (fun h1 => hbw h1.symm) hlw
      (fun w hw => (hbl w hw).symm)
    intro h1
    rcases List.mem_cons.mp h1 with h2 | h2
    · exact H.ab h2.symm
    · exact D.Rws b hbR h2
  · have hm4 : 4 ≤ R'.length := by
      obtain ⟨j, hj⟩ := hmev; omega
    have hyT : y ∈ R'.take (R'.length - 1) := by
      rcases hyX with rfl | h1
      · have := (hR'S x (List.mem_of_getElem? hkx) y (by simp [ha2A])).mp hxy
        rcases this with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · have := nodup_idx hR'nd hkx hR'0; omega
        · exact absurd hwnx G.irrefl
      · exact h1
    obtain ⟨k', hk', hky⟩ := mem_take_idx hyT
    have hk3 : k' = R'.length - 3 := by
      have := (isInducedPath_adj_iff D.ban.1 hkx hky).mp hxy; omega
    have hint : ∀ (j : ℕ) (z : V), R'[j]? = some z → 0 < j → j < R'.length - 1 →
        z ∉ A ∪ B ∪ C ∧ ∀ s ∈ A ∪ B, ¬ G.Adj z s := by
      intro j z hj hj0 hjl
      have hz := List.mem_of_getElem? hj
      refine ⟨D.ban.2.1 z hz, fun s hs hadj => ?_⟩
      have hsS : s ∈ A ∪ B ∪ C := by rcases hs with hs | hs <;> simp [hs]
      rcases (hR'S z hz s hsS).mp hadj with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · have := nodup_idx hR'nd hj hR'0; omega
      · have := nodup_idx hR'nd hj hR'l; omega
    obtain ⟨hxS, hxc⟩ := hint k x hkx (by omega) (by omega)
    obtain ⟨hyS, hyc⟩ := hint k' y hky (by omega) (by omega)
    have hSt := extend_compl_adj H.S.1.1 H.Ane H.Bne (fun a' ha' => C_empty_adj H.S hC ha')
      (fun b' hb' => C_empty_adj' H.S hC hb') (x := x) (y := y)
      (fun h1 => hxS (by simp [h1])) (fun h1 => hxS (by simp [h1]))
      (fun h1 => hyS (by simp [h1])) (fun h1 => hyS (by simp [h1])) hxy hxc hyc
    exact D.kill hC hSt hxS hxL hyL hxa hya hwnx hyw hlw hyl
theorem claim7b [Fintype V] [DecidableEq V] (D : H5 G A C B r₀ xs b R a ws h wn R' r' l)
    (hC : C = ∅) (hbl : ∀ x ∈ l, G.Adj b x) (hbw : ¬ G.Adj b wn) (hab : G.Adj a b) : False := by
  classical
  have H := D.H
  obtain ⟨a0, ha0⟩ := H.Ane
  obtain ⟨R1, R2, hst, ha1⟩ := step_at_A H.S ha0
  obtain ⟨a1, b1, a2, b2, ha1', hb1, ha2, hb2, ha1A, hb1B, ha2A, hb2B⟩ := step_ends hst
  have hna2b1 := (step_a1b2 H.S.1.1 hst ha1' ha2 hb1 hb2 ha1A ha2A hb1B hb2B).2
  have hR'S := D.R'S
  have hR'nd := D.ban.1.2.1
  have hm2 : 2 ≤ R'.length := ban_len H.Ane D.ban D.hr' D.wnR'
  have hR'l : R'[R'.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact D.wnR'
  have hbR : b ∈ R := List.mem_of_getLast? H.hRb
  have haR : a ∈ R := List.mem_of_mem_head? H.hRa
  have hAB := H.S.1.1
  set T := R'.take (R'.length - 1) with hT
  have hTpath : IsInducedPath G T := isInducedPath_take D.ban.1 (by omega)
  have hT_mem : ∀ x ∈ T, x ∈ R' := fun x hx => List.mem_of_mem_take hx
  have hT_wn : wn ∉ T := by
    intro hw
    obtain ⟨j, hj, hjx⟩ := mem_take_idx hw
    have := nodup_idx hR'nd hjx hR'l; omega
  have hT_B : ∀ x ∈ T, ∀ s ∈ B, ¬ G.Adj x s := by
    intro x hx s hs hadj
    rcases (hR'S x (hT_mem x hx) s (by simp [hs])).mp hadj with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact Set.disjoint_left.mp hAB h1 hs
    · exact hT_wn (h1 ▸ hx)
  have hT_head : T.head? = some r' := by
    have : R'.length - 1 = (R'.length - 2) + 1 := by omega
    rw [hT, this]; exact take_head D.hr'
  have hT_S : ∀ x ∈ T, x ∉ A ∪ B ∪ C := fun x hx => D.ban.2.1 x (hT_mem x hx)
  have ha2T : a2 ∉ T := fun h1 => hT_S a2 h1 (by simp [ha2A])
  have hXpath : IsInducedPath G (a2 :: T) := by
    refine lp_cons hTpath ha2T (fun x hx => ?_)
    rw [G.adj_comm, hR'S x (hT_mem x hx) a2 (by simp [ha2A]), hT_head]
    constructor
    · rintro (⟨rfl, -⟩ | ⟨-, h2⟩)
      · rfl
      · exact absurd h2 (Set.disjoint_left.mp hAB ha2A)
    · intro h1; exact Or.inl ⟨(Option.some.inj h1).symm, ha2A⟩
  set X : Finset V := (a2 :: T).toFinset with hX
  have hXm : ∀ x, x ∈ X ↔ x = a2 ∨ x ∈ T := by
    intro x; rw [hX, List.mem_toFinset, List.mem_cons]
  have hXc : (Gᶜᶜ.induce (X : Set V)).Connected := by
    rw [compl_compl]; exact lp_finset_connected hXpath
  have hb1L : b1 ∉ a :: ws := fun h1 => H.aws_out b1 h1 (by simp [hb1B])
  have hP1 : IsInducedPath Gᶜ (b1 :: a :: ws) := by
    refine lp_cons H.AP hb1L (fun x hx => ?_)
    rw [cadj]
    rcases List.mem_cons.mp hx with rfl | hxw
    · refine iff_of_true ⟨fun he => H.aS (he ▸ (by simp [hb1B])), fun h1 => ?_⟩ rfl
      exact H.aL.2.2 b1 (Or.inl hb1B) h1.symm
    · refine iff_of_false (fun h1 => h1.2 (H.wsB x hxw b1 hb1B).symm) ?_
      intro h1
      have := Option.some.inj h1
      subst this
      exact H.ax (H.wsx _ hxw)
  have hbL : b ∉ b1 :: a :: ws := by
    intro h1
    rcases List.mem_cons.mp h1 with h2 | h2
    · exact H.hb.1 (by simp [h2, hb1B])
    rcases List.mem_cons.mp h2 with h3 | h3
    · exact H.ab h3.symm
    · exact D.Rws b hbR h3
  have hlast1 : (b1 :: a :: ws).getLast? = some wn := last_cons (last_cons D.hwn)
  have hwnws : wn ∈ ws := List.mem_of_getLast? D.hwn
  have hP : IsInducedPath Gᶜ (b1 :: a :: ws ++ [b]) := by
    refine lp_snoc hP1 hbL (fun x hx => ?_)
    rw [cadj, hlast1]
    rcases List.mem_cons.mp hx with rfl | hx'
    · refine iff_of_false (fun h1 => h1.2 (H.hb.2.1 x hb1B).symm) ?_
      intro h1
      have := Option.some.inj h1
      exact H.wsS wn hwnws (by simp [this, hb1B])
    rcases List.mem_cons.mp hx' with rfl | hxw
    · refine iff_of_false (fun h1 => h1.2 hab) ?_
      intro h1
      have := Option.some.inj h1
      exact H.ax (this ▸ H.wsx _ hwnws)
    rcases D.ws_cases x hxw with hxl | rfl
    · refine iff_of_false (fun h1 => h1.2 (hbl x hxl).symm) ?_
      intro h1
      exact D.lne x hxl (Option.some.inj h1).symm
    · exact iff_of_true ⟨fun h1 => D.hbwn h1.symm, fun h1 => hbw h1.symm⟩ rfl
  have hn := claim1 H
  have hn3 := D.hn3
  have hPlen : (b1 :: a :: ws ++ [b]).length = ws.length + 3 := by simp
  have hPev : Even (b1 :: a :: ws ++ [b]).length := by
    rw [hPlen]; obtain ⟨k, hk⟩ := hn; exact ⟨k + 2, by omega⟩
  have hPmem : ∀ v ∈ b1 :: a :: ws ++ [b], v = b1 ∨ v ∈ R ∨ v ∈ ws := by
    intro v hv
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (h1 ▸ haR))
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl (h1 ▸ hbR))
  have hdisj : ∀ v ∈ b1 :: a :: ws ++ [b], v ∉ X := by
    intro v hv hvX
    rcases (hXm v).mp hvX with rfl | hvT
    · rcases hPmem v hv with h1 | h1 | h1
      · exact Set.disjoint_left.mp hAB ha2A (h1 ▸ hb1B)
      · exact H.Rout v h1 (by simp [ha2A])
      · exact H.wsS v h1 (by simp [ha2A])
    · rcases hPmem v hv with rfl | h1 | h1
      · exact hT_S v hvT (by simp [hb1B])
      · exact D.hdis v h1 (hT_mem v hvT)
      · exact hT_B v hvT b1 hb1B (H.wsB v h1 b1 hb1B)
  have hv0 : ∀ x ∈ X, Gᶜ.Adj b1 x := by
    intro x hx
    rw [cadj]
    rcases (hXm x).mp hx with rfl | hxT
    · exact ⟨fun h1 => Set.disjoint_left.mp hAB ha2A (h1 ▸ hb1B), fun h1 => hna2b1 h1.symm⟩
    · exact ⟨fun h1 => hT_S x hxT (by simp [← h1, hb1B]), fun h1 => hT_B x hxT b1 hb1B h1.symm⟩
  have hvk : ∀ x ∈ X, Gᶜ.Adj b x := by
    intro x hx
    rw [cadj]
    rcases (hXm x).mp hx with rfl | hxT
    · exact ⟨fun h1 => H.hb.1 (by simp [h1, ha2A]), H.hb.2.2 x (Or.inl ha2A)⟩
    · have hxwn : x ≠ wn := fun h1 => hT_wn (h1 ▸ hxT)
      have := D.hsep b hbR H.ab.symm x (hT_mem x hxT) hxwn
      exact ⟨this.1, this.2⟩
  have hW := SPGT.RR.wonderful_lists (G := Gᶜ) (berge_compl H.berge) hXc hP hPev hdisj (by simp)
    (List.getLast?_concat) hv0 hvk
  have hintX : ∀ u ∈ a :: ws, ∃ x ∈ X, G.Adj u x := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | huw
    · exact ⟨a2, (hXm _).mpr (Or.inl rfl), H.aA a2 ha2A⟩
    rcases D.ws_cases u huw with hul | rfl
    · exact ⟨a2, (hXm _).mpr (Or.inl rfl), D.lA u hul a2 ha2A⟩
    · obtain ⟨x, hx⟩ : ∃ x, R'[R'.length - 2]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      refine ⟨x, (hXm x).mpr (Or.inr ?_), ?_⟩
      · have h5 : (R'.take (R'.length - 1))[R'.length - 2]? = some x := by
          rw [List.getElem?_take, if_pos (by omega)]; exact hx
        exact List.mem_of_getElem? h5
      · rw [isInducedPath_adj_iff D.ban.1 hR'l hx]; right; omega
  have hPnd := hP.2.1
  have hPidx : ∀ (i : ℕ) (v : V), (b1 :: a :: ws ++ [b])[i]? = some v → 0 < i →
      i + 1 < (b1 :: a :: ws ++ [b]).length → v ∈ a :: ws := by
    intro i v hi hi0 hil
    have hv := List.mem_of_getElem? hi
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with h1 | h1 | h1 | h1
    · rw [h1] at hi
      have := nodup_idx hPnd hi (i := i) (j := 0) (by simp); omega
    · exact h1 ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ h1
    · rw [h1] at hi
      have h2 : (b1 :: a :: ws ++ [b])[(b1 :: a :: ws ++ [b]).length - 1]? = some b := by
        rw [← List.getLast?_eq_getElem?]; exact List.getLast?_concat
      have := nodup_idx hPnd hi h2; omega
  have hP1a : (b1 :: a :: ws ++ [b])[1]? = some a := by simp
  have hPw : ∀ (j : ℕ) (w : V), ws[j]? = some w → (b1 :: a :: ws ++ [b])[j + 2]? = some w := by
    intro j w hj
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left hjl]; exact hj
  have hXP : ∀ x ∈ X, x ∉ a :: ws := by
    intro x hx h1
    exact hdisj x (by simp only [List.cons_append, List.mem_cons, List.mem_append]
                      rcases List.mem_cons.mp h1 with h2 | h2
                      · exact Or.inr (Or.inl h2)
                      · exact Or.inr (Or.inr (Or.inl h2))) hx
  rcases hW with ⟨i, u, w, hu, hw, hux, hwx⟩ | ⟨-, x, hxX, y, hyX, hxy, hnxy, hxP, hyP⟩ |
      ⟨h4, -⟩
  · have hil := (List.getElem?_eq_some_iff.mp hw).1
    have key : ∀ z ∈ a :: ws, (∀ x ∈ X, Gᶜ.Adj z x) → False := by
      intro z hz hzX
      obtain ⟨x, hx, hzx⟩ := hintX z hz
      exact (cadj.mp (hzX x hx)).2 hzx
    by_cases hi0 : i = 0
    · subst hi0
      exact key w (hPidx 1 w hw (by omega) (by rw [hPlen]; omega)) hwx
    · exact key u (hPidx i u hu (by omega) (by omega)) hux
  · 
    have hxyG : G.Adj x y := by
      by_contra hn'; exact hnxy (cadj.mpr ⟨hxy, hn'⟩)
    have hxL := hXP x hxX
    have hyL := hXP y hyX
    have hxa : ¬ G.Adj a x := fun h1 =>
      (cadj.mp ((hxP 1 a hP1a).mpr (Or.inr (Or.inl rfl)))).2 h1.symm
    have hwsidx : ∀ w ∈ ws, ∃ j, j < ws.length ∧ ws[j]? = some w := fun w hw => mem_getElem? hw
    have hxw : ∀ w ∈ ws, G.Adj w x := by
      intro w hw
      obtain ⟨j, hj, hjw⟩ := hwsidx w hw
      have h1 := hxP (j + 2) w (hPw j w hjw)
      rw [hPlen] at h1
      by_contra hn'
      have : Gᶜ.Adj x w := cadj.mpr ⟨fun he => hxL (he ▸ List.mem_cons_of_mem _ hw),
        fun h2 => hn' h2.symm⟩
      rcases h1.mp this with h2 | h2 | h2 <;> omega
    have hya : G.Adj a y := by
      have h1 := hyP 1 a hP1a
      rw [hPlen] at h1
      by_contra hn'
      have : Gᶜ.Adj y a := cadj.mpr ⟨fun he => hyL (he ▸ List.mem_cons_self),
        fun h2 => hn' h2.symm⟩
      rcases h1.mp this with h2 | h2 | h2 <;> omega
    have hwn_idx : ws[ws.length - 1]? = some wn := by
      rw [← List.getLast?_eq_getElem?]; exact D.hwn
    have hyl : ∀ w ∈ l, G.Adj w y := by
      intro w hw
      have hwws := D.lws w hw
      obtain ⟨j, hj, hjw⟩ := hwsidx w hwws
      have hjn : j ≠ ws.length - 1 := by
        intro he; subst he
        exact D.lne w hw (Option.some.inj (hjw.symm.trans hwn_idx))
      have h1 := hyP (j + 2) w (hPw j w hjw)
      rw [hPlen] at h1
      by_contra hn'
      have : Gᶜ.Adj y w := cadj.mpr ⟨fun he => hyL (he ▸ List.mem_cons_of_mem _ hwws),
        fun h2 => hn' h2.symm⟩
      rcases h1.mp this with h2 | h2 | h2 <;> omega
    have hyw : ¬ G.Adj wn y := by
      have h1 := hyP (ws.length - 1 + 2) wn (hPw _ wn hwn_idx)
      rw [hPlen] at h1
      have := h1.mpr (Or.inr (Or.inl (by omega)))
      exact fun h2 => (cadj.mp this).2 h2.symm
    exact claim7_leap D hC hbl hbw hab ha2A (by
        rcases (hXm x).mp hxX with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1) (by
        rcases (hXm y).mp hyX with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1) hxL hyL hxyG hxa hxw hya hyl hyw
  · rw [hPlen] at h4; omega
theorem claim7 [Fintype V] [DecidableEq V] (D : H5 G A C B r₀ xs b R a ws h wn R' r' l)
    (hC : C = ∅) (hnoW : ∀ x ∈ R, ¬ ∀ w ∈ ws, G.Adj x w) : Goal G b R a ws := by
  by_cases h6 : (¬ ∀ x ∈ l, G.Adj b x) ∧ (∀ u ∈ R, ∀ w ∈ R, G.Adj u w →
      (∀ x ∈ l, G.Adj u x) → (∀ x ∈ l, G.Adj w x) → False)
  · exact claim6 D h6.1 h6.2
  obtain ⟨hbl, hbw, -, hab⟩ := claim7a D hnoW h6
  exact (claim7b D hC hbl hbw hab).elim
theorem claim8 [Fintype V] [DecidableEq V] (D : H5 G A C B r₀ xs b R a ws h wn R' r' l)
    (hC : C = ∅) (hv : ∃ v ∈ R, v ≠ b ∧ ∀ w ∈ ws, G.Adj v w) : False := by
  classical
  have H := D.H
  have hRnd := H.hR.1.2.1
  obtain ⟨i, p, hip, hpW, hmin⟩ := exists_first (L := R) (fun x => ∀ w ∈ ws, G.Adj x w)
    (by obtain ⟨v, hv, -, hvW⟩ := hv; exact ⟨v, hv, hvW⟩)
  have hiR := (List.getElem?_eq_some_iff.mp hip).1
  have hpR : p ∈ R := List.mem_of_getElem? hip
  have hpb : p ≠ b := by
    rintro rfl
    obtain ⟨v, hvR, hvb, hvW⟩ := hv
    obtain ⟨j, hj, hjv⟩ := mem_getElem? hvR
    have hi' := nodup_idx hRnd hip H.Rl
    have hjne : j ≠ R.length - 1 := by
      intro he; subst he; exact hvb (Option.some.inj (hjv.symm.trans H.Rl))
    exact hmin j (by omega) v hjv hvW
  have hil : i < R.length - 1 := by
    have : i ≠ R.length - 1 := by
      intro he; subst he; exact hpb (Option.some.inj (hip.symm.trans H.Rl))
    omega
  obtain ⟨w1, hw1, -, haw1⟩ := H.w1
  have hw1ws : w1 ∈ ws := List.mem_of_mem_head? hw1
  have hi0 : i ≠ 0 := by
    intro he; subst he
    have := Option.some.inj (hip.symm.trans H.R0); subst this
    exact haw1 (hpW w1 hw1ws)
  obtain ⟨a1, ha1A⟩ := H.Ane
  obtain ⟨b1, hb1B, ha1b1⟩ := C_empty_adj H.S hC ha1A
  have hAB := H.S.1.1
  set Lr := (R.take (i + 1)).reverse with hLr
  have hLrlen : Lr.length = i + 1 := by rw [hLr, List.length_reverse, List.length_take]; omega
  have hLrR : ∀ x ∈ Lr, x ∈ R := fun x hx =>
    List.mem_of_mem_take (List.mem_reverse.mp hx)
  have hLridx : ∀ t ≤ i, Lr[t]? = R[i - t]? := by
    intro t ht
    rw [hLr, List.getElem?_reverse (by rw [List.length_take]; omega), List.getElem?_take,
      if_pos (by rw [List.length_take]; omega)]
    congr 1; rw [List.length_take]; omega
  have hLrlast : Lr.getLast? = some a := by
    rw [List.getLast?_eq_getElem?, hLrlen, Nat.add_sub_cancel, hLridx i le_rfl, Nat.sub_self]
    exact H.R0
  have hLrpath : IsInducedPath G Lr := lp_reverse (isInducedPath_take H.hR.1 (by omega))
  have hRS := H.R_S
  have hLrb1 : ∀ x ∈ Lr, ¬ G.Adj x b1 := by
    intro x hx hadj
    rcases (hRS x (hLrR x hx) b1 (by simp [hb1B])).mp hadj with ⟨-, h1⟩ | ⟨rfl, -⟩
    · exact Set.disjoint_left.mp hAB h1 hb1B
    · obtain ⟨t, ht, htx⟩ := mem_getElem? hx
      rw [hLridx t (by omega)] at htx
      have := nodup_idx hRnd htx H.Rl; omega
  have hPpath : IsInducedPath G (Lr ++ [a1, b1]) := by
    refine lp_append hLrpath (ip2 ha1b1) ?_ ?_
    · intro x hx h1
      have hxS := H.Rout x (hLrR x hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · exact hxS (by simp [ha1A])
      · exact hxS (by simp [hb1B])
    · intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rw [hLrlast]
      rcases hy with rfl | rfl
      · rw [hRS x (hLrR x hx) y (by simp [ha1A])]
        constructor
        · rintro (⟨rfl, -⟩ | ⟨-, h2⟩)
          · exact ⟨rfl, rfl⟩
          · exact absurd h2 (Set.disjoint_left.mp hAB ha1A)
        · rintro ⟨h1, -⟩; exact Or.inl ⟨(Option.some.inj h1).symm, ha1A⟩
      · refine iff_of_false (hLrb1 x hx) ?_
        rintro ⟨-, h2⟩
        simp at h2
        exact Set.disjoint_left.mp hAB ha1A (h2 ▸ hb1B)
  have hPt : ∀ t ≤ i, (Lr ++ [a1, b1])[t]? = R[i - t]? := by
    intro t ht
    rw [List.getElem?_append_left (by omega)]; exact hLridx t ht
  have hPk : (Lr ++ [a1, b1])[i]? = some a := by
    rw [hPt i le_rfl, Nat.sub_self]; exact H.R0
  have hPk1 : (Lr ++ [a1, b1])[i + 1]? = some a1 := by
    rw [List.getElem?_append_right (by omega), hLrlen]; simp
  have hPk2 : (Lr ++ [a1, b1])[i + 2]? = some b1 := by
    rw [List.getElem?_append_right (by omega), hLrlen]; simp
  have hPlen : (Lr ++ [a1, b1]).length = i + 3 := by simp [hLrlen]
  have hwsA1 : a1 ∉ a :: ws := fun h1 => H.aws_out a1 h1 (by simp [ha1A])
  have hQ : IsInducedPath Gᶜ (a :: (ws ++ [a1])) := by
    have := lp_snoc H.AP hwsA1 (fun x hx => by
      rw [cadj, last_cons D.hwn]
      rcases List.mem_cons.mp hx with rfl | hxw
      · refine iff_of_false (fun h1 => h1.2 (H.aA a1 ha1A)) ?_
        intro h1
        exact H.ax ((Option.some.inj h1) ▸ H.wsx _ (List.mem_of_getLast? D.hwn))
      rcases D.ws_cases x hxw with hxl | rfl
      · refine iff_of_false (fun h1 => h1.2 (D.lA x hxl a1 ha1A)) ?_
        intro h1; exact D.lne x hxl (Option.some.inj h1).symm
      · exact iff_of_true ⟨fun h1 => hwsA1 (h1 ▸ List.mem_cons_of_mem _ hxw), D.hA0 a1 ha1A⟩
          rfl)
    simpa using this
  have hn := claim1 H
  have hn3 := D.hn3
  have h32 := SPGT.Tools.lemma_3_2 G H.berge (Lr ++ [a1, b1]) ws hPpath i (by omega)
    (by omega) a a1 hPk hPk1 hQ hn (by omega)
    (fun q hq => ⟨0, p, by omega, by rw [hPt 0 (by omega), Nat.sub_zero]; exact hip,
      (hpW q hq).symm⟩)
    (fun q hq => ⟨i + 2, b1, le_rfl, hPk2, H.wsB q hq b1 hb1B⟩)
  rcases h32 with ⟨hk2, h32⟩ | ⟨h4, -⟩
  swap
  · omega
  have hi2 : i = 2 := by
    by_contra hne
    obtain ⟨r2, hr2⟩ : ∃ r2, R[2]? = some r2 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine hmin 2 (by omega) r2 hr2 (fun w hw => ?_)
    obtain ⟨j, -, hjw⟩ := mem_getElem? hw
    have hP : (Lr ++ [a1, b1])[i - 2]? = some r2 := by
      rw [hPt _ (by omega), show i - (i - 2) = 2 by omega]; exact hr2
    by_contra hn'
    rcases (h32 (i - 2) r2 j w (by omega) (by omega) hP hjw).mp hn' with h1 | h1 | h1 <;> omega
  subst hi2
  obtain ⟨q, hq⟩ : ∃ q, R[1]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hPq : (Lr ++ [a1, b1])[1]? = some q := by rw [hPt 1 (by omega)]; exact hq
  have hqR : q ∈ R := List.mem_of_getElem? hq
  have hwn_idx : ws[ws.length - 1]? = some wn := by
    rw [← List.getLast?_eq_getElem?]; exact D.hwn
  have hqwn : ¬ G.Adj q wn := by
    intro h1
    exact (h32 1 q (ws.length - 1) wn (by omega) (by omega) hPq hwn_idx).mpr
      (Or.inl ⟨rfl, by omega⟩) h1
  have hql : ∀ w ∈ l, G.Adj w q := by
    intro w hw
    obtain ⟨j, hj, hjw⟩ := mem_getElem? (D.lws w hw)
    have hjn : j ≠ ws.length - 1 := by
      intro he; subst he
      exact D.lne w hw (Option.some.inj (hjw.symm.trans hwn_idx))
    by_contra hn'
    rcases (h32 1 q j w (by omega) (by omega) hPq hjw).mp (fun h1 => hn' h1.symm) with
      h1 | h1 | h1 <;> omega
  have hqa : q ≠ a := by
    intro he; rw [he] at hq; have := nodup_idx hRnd hq H.R0; omega
  have hqb : q ≠ b := by
    intro he; rw [he] at hq; have := nodup_idx hRnd hq H.Rl; omega
  have hpa : p ≠ a := by
    intro he; rw [he] at hip; have := nodup_idx hRnd hip H.R0; omega
  have hpq : G.Adj p q := by rw [isInducedPath_adj_iff H.hR.1 hip hq]; right; rfl
  have hap : ¬ G.Adj a p := by rw [isInducedPath_adj_iff H.hR.1 H.R0 hip]; omega
  have haq : G.Adj a q := by rw [isInducedPath_adj_iff H.hR.1 H.R0 hq]; left; rfl
  have hpc : ∀ s ∈ A ∪ B, ¬ G.Adj p s := fun s hs =>
    H.int p hpR hpa hpb s (by rcases hs with hs | hs <;> simp [hs])
  have hqc : ∀ s ∈ A ∪ B, ¬ G.Adj q s := fun s hs =>
    H.int q hqR hqa hqb s (by rcases hs with hs | hs <;> simp [hs])
  have hpS := H.Rout p hpR
  have hqS := H.Rout q hqR
  have hSt := extend_compl_adj hAB ⟨a1, ha1A⟩ H.Bne (fun a' ha' => C_empty_adj H.S hC ha')
    (fun b' hb' => C_empty_adj' H.S hC hb') (x := p) (y := q)
    (fun h1 => hpS (by simp [h1])) (fun h1 => hpS (by simp [h1]))
    (fun h1 => hqS (by simp [h1])) (fun h1 => hqS (by simp [h1])) hpq hpc hqc
  have hnotL : ∀ x ∈ R, x ≠ a → x ∉ a :: ws := by
    intro x hx hxa h1
    rcases List.mem_cons.mp h1 with h2 | h2
    · exact hxa h2
    · exact D.Rws x hx h2
  exact D.kill hC hSt hpS (hnotL p hpR hpa) (hnotL q hqR hqa) hap haq
    (hpW wn (List.mem_of_getLast? D.hwn)).symm (fun h1 => hqwn h1.symm)
    (fun w hw => (hpW w (D.lws w hw)).symm) hql
end c6
end claims
theorem main [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r₀ xs : List V}
    (hB : IsBerge G) (hpr : ¬ ContainsEvenPrism G) (hK : IsStronglyMaximalStaircase G A C B r₀)
    (hxs : SPGT.IsRightSequence G A C B xs) :
    ∀ (h : ℕ) (b : V) (R : List V) (a : V) (ws : List V),
      IsRightStar G A C B b → IsBanister G A C B R → R.head? = some a → R.getLast? = some b →
      (¬ ∃ (R' : List V) (a' : V) (h' : ℕ), IsBanister G A C B R' ∧ R'.head? = some a' ∧
        R'.getLast? = some b ∧ SPGT.IsEarliestNonnbr G xs xs.length a' h' ∧ h' < h) →
      SPGT.IsEarliestNonnbr G xs xs.length a h → SPGT.IsTrajectory G A xs a ws →
      Goal G b R a ws := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h IH =>
  intro b R a ws hb hR hRa hRb hopt hbirth hws
  have H : Hyp G A C B r₀ xs b R a ws h :=
    ⟨hB, hpr, hK, hxs, hb, hR, hRa, hRb, hopt, hbirth, hws⟩
  obtain ⟨wn, hwn, -⟩ := H.wn
  by_cases hA1 : ∃ a' ∈ A, G.Adj wn a'
  · exact claim2 H hwn hA1
  push Not at hA1
  obtain ⟨s, -, hs⟩ := mem_getElem? (H.wsx wn (List.mem_of_getLast? hwn))
  obtain ⟨R', r', h', hopt', hr', he', hh's, hsep, hr'a, hbwn, hdis⟩ := claim3 H hwn hA1 hs
  have hsh : s ≤ h := traj_birth_ge H.nd H.hws H.hbirth (List.mem_of_getLast? hwn) hs
  have hh' : h' < h := by omega
  have hr'L := (banister_ends hopt'.1 hr' hopt'.2.1).1
  have hwnRS := (banister_ends hopt'.1 hr' hopt'.2.1).2.1
  have hr'xs : r' ∉ xs := by
    intro h1
    obtain ⟨b0, hb0⟩ := H.Bne
    exact hr'L.2.2 b0 (Or.inl hb0) (hxs.2.1 r' h1 b0 hb0)
  obtain ⟨vs, hV⟩ := traj_exists hxs hr'xs hr'L.2.1
    (by obtain ⟨y, hy, hny⟩ := he'.2.1; exact ⟨y, List.mem_of_getElem? hy, hny⟩)
  have hopt'' : ¬ ∃ (R'' : List V) (a' : V) (h'' : ℕ), IsBanister G A C B R'' ∧
      R''.head? = some a' ∧ R''.getLast? = some wn ∧
      SPGT.IsEarliestNonnbr G xs xs.length a' h'' ∧ h'' < h' := by
    obtain ⟨a'', h'', ha'', he'', hno⟩ := hopt'.2.2
    rw [hr'] at ha''
    have := Option.some.inj ha''; subst this
    obtain ⟨y1, hy1, hn1⟩ := he'.2.1
    obtain ⟨y2, hy2, hn2⟩ := he''.2.1
    have e1 := earliest_le he' hy2 hn2
    have e2 := earliest_le he'' hy1 hn1
    have : h'' = h' := by omega
    subst this
    exact hno
  have H' : Hyp G A C B r₀ xs wn R' r' vs h' :=
    ⟨hB, hpr, hK, hxs, hwnRS, hopt'.1, hr', hopt'.2.1, hopt'', he', hV⟩
  have hn := claim1 H
  by_cases hn1 : ws.length = 1
  · 
    have hws1 : ws = [wn] := by
      match ws, hn1, hwn with
      | [x], _, hx => simp at hx; rw [hx]
    have hIH := IH h' hh' wn R' r' vs hwnRS hopt'.1 hr' hopt'.2.1 hopt'' he' hV
    obtain ⟨vm, hvm, a3, ha3, hna3⟩ := H'.wn
    obtain ⟨R1, R2, hst, ha1⟩ := step_at_A H.S ha3
    obtain ⟨a1, b1, a2, b2, ha1', hb1, ha2, hb2, ha1A, hb1B, ha2A, hb2B⟩ := step_ends hst
    rw [ha1] at ha1'; cases ha1'
    exact claim4 (h' := h') (vs := vs)
      ⟨H, hwn, hws1, hA1, hopt', hr', he', hh', hsep, hr'a, hbwn, hdis, hV, hIH, hst, ha1, hb1,
        ha2, hb2, ha1A, hb1B, ha2A, hb2B, ⟨vm, hvm, hna3⟩⟩
  · have hn3 : 3 ≤ ws.length := by
      obtain ⟨k, hk⟩ := hn
      have : ws.length ≠ 0 := by
        intro h0; rw [List.length_eq_zero_iff] at h0; subst h0; simp at hwn
      omega
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hwn
    have D : H5 G A C B r₀ xs b R a ws h wn R' r' l :=
      ⟨H, hwn, hA1, hopt', hr', hsep, hr'a, hbwn, hdis, hl, hn3⟩
    have hC := claim5 D
    by_cases hcase : ∀ x ∈ R, (∀ w ∈ ws, G.Adj x w) ↔ x = b
    · exact ⟨hn, Or.inl hcase⟩
    by_cases hv : ∃ v ∈ R, v ≠ b ∧ ∀ w ∈ ws, G.Adj v w
    · exact (claim8 D hC hv).elim
    refine claim7 D hC (fun x hx hxW => ?_)
    by_cases hxb : x = b
    · subst hxb
      refine hcase (fun y hy => ⟨fun hyW => ?_, fun hyb => hyb ▸ hxW⟩)
      by_contra hyb
      exact hv ⟨y, hy, hyb, hyW⟩
    · exact hv ⟨x, hx, hxb, hxW⟩
end S13E31
open StrongPerfectGraph.OddPrism
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G) (h2 : ¬ HasTwoBreaker G)
    (A C B : Set V) (r₀ : List V) (hK : IsStronglyMaximalStaircase G A C B r₀)
    (xs : List V) (hxs : SPGT.IsRightSequence G A C B xs)
    (b : V) (hb : IsRightStar G A C B b) (R : List V)
    (hR : SPGT.IsOptimalBanister G A C B xs b R)
    (a : V) (ha : R.head? = some a) (ws : List V) (hws : SPGT.IsTrajectory G A xs a ws) :
    Odd ws.length ∧
      ((∀ x ∈ R, (∀ w ∈ ws, G.Adj x w) ↔ x = b) ∨
        (R.length = 2 ∧ ∃ m : ℕ, Even m ∧ 1 ≤ m ∧ m < ws.length ∧
          IsInducedPath Gᶜ (a :: ws.take m ++ [b]))) := by
  obtain ⟨hban, hlast, a0, h0, ha0, he0, hno⟩ := hR
  rw [ha] at ha0
  have := Option.some.inj ha0; subst this
  exact S13E31.main hG hprism hK hxs h0 b R a ws hb hban ha hlast hno he0 hws
