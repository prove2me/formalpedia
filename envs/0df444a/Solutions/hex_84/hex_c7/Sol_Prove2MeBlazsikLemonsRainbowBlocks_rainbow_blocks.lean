-- Prove2me | solution 1 for Prove2MeBlazsikLemonsRainbowBlocks.rainbow_blocks
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T20:32:17.51306+00:00
-- url     : https://prove2.me/submissions/e59e273b-7429-4929-ae9c-756a37f61699

import Definitions.hex_7d.hex_97.Def_Prove2MeBlazsikLemonsRainbowBlocks
import Mathlib

namespace RBSol

open Finset

variable {V : Type*} [DecidableEq V]

def Mono (c : V → Bool) (e : Finset V) : Prop := ∀ u ∈ e, ∀ v ∈ e, c u = c v

/-- `c0` with the vertices of `R` flipped. -/
def col (c0 : V → Bool) (R : Finset V) (v : V) : Bool := xor (c0 v) (decide (v ∈ R))

section process

variable (H : Finset (Finset V)) (side : Finset V → Bool)

def Inv (c0 : V → Bool) (δ : Bool) (R : Finset V) : Prop :=
  ∀ e ∈ H, Mono (col c0 R) e → ∀ x ∈ e, side e = xor (col c0 R x) δ

theorem claimB {c0 : V → Bool} {δ : Bool} {h0 : Finset V} {x0 : V} (hx0 : x0 ∈ h0)
    (hc0 : ∀ e ∈ H, Mono c0 e → e = h0) (hδ : side h0 = xor (c0 x0) δ)
    {R : Finset V} (hinv : Inv H side c0 δ R) {e : Finset V} (he : e ∈ H)
    (hm : Mono (col c0 R) e) : ∃ v ∈ e, v ∉ R := by
  by_contra hall
  push Not at hall
  have hflip : ∀ x ∈ e, col c0 R x = !c0 x := by
    intro x hx; simp [col, hall x hx]
  have hm0 : Mono c0 e := by
    intro u hu v hv
    have := hm u hu v hv
    rw [hflip u hu, hflip v hv] at this
    simpa using this
  have := hc0 e he hm0
  subst this
  have h1 := hinv e he hm x0 hx0
  rw [hflip x0 hx0, hδ] at h1
  cases c0 x0 <;> cases δ <;> simp at h1

theorem claimC (hadj : ∀ e ∈ H, ∀ f ∈ H, (e ∩ f).card = 1 → side e ≠ side f)
    {c0 : V → Bool} {δ : Bool} {R : Finset V} (hinv : Inv H side c0 δ R) {h : Finset V}
    (hh : h ∈ H) (hmh : Mono (col c0 R) h) {v : V} (hvh : v ∈ h) (hvR : v ∉ R) :
    Inv H side c0 δ (insert v R) := by
  have hcol' : ∀ u, col c0 (insert v R) u = if u = v then !(col c0 R u) else col c0 R u := by
    intro u
    by_cases huv : u = v
    · subst huv; simp [col, hvR]
    · simp [col, huv]
  intro e he hm x hx
  by_cases hve : v ∈ e
  · have hinter : e ∩ h = {v} := by
      ext u
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hue, huh⟩
        by_contra hne
        have h1 := hm u hue v hve
        rw [hcol' u, hcol' v, if_neg hne, if_pos rfl] at h1
        have h2 := hmh u huh v hvh
        rw [h2] at h1
        cases col c0 R v <;> simp at h1
      · rintro rfl; exact ⟨hve, hvh⟩
    have hsd := hadj e he h hh (by rw [hinter, card_singleton])
    have hinvh := hinv h hh hmh v hvh
    have hxv := hm x hx v hve
    rw [hxv, hcol' v, if_pos rfl]
    rw [hinvh] at hsd
    revert hsd
    cases side e <;> cases col c0 R v <;> cases δ <;> simp
  · have hsame : ∀ u ∈ e, col c0 (insert v R) u = col c0 R u := by
      intro u hu
      rw [hcol' u, if_neg (fun e' => hve (by rw [← e']; exact hu))]
    have hm' : Mono (col c0 R) e := by
      intro u hu w hw; rw [← hsame u hu, ← hsame w hw]; exact hm u hu w hw
    rw [hsame x hx]
    exact hinv e he hm' x hx

theorem loop [Fintype V] (hadj : ∀ e ∈ H, ∀ f ∈ H, (e ∩ f).card = 1 → side e ≠ side f)
    {c0 : V → Bool} {δ : Bool} {h0 : Finset V} {x0 : V} (hx0 : x0 ∈ h0)
    (hc0 : ∀ e ∈ H, Mono c0 e → e = h0) (hδ : side h0 = xor (c0 x0) δ) :
    ∀ k, ∀ R : Finset V, (univ \ R).card = k → Inv H side c0 δ R →
      ∃ c : V → Bool, ∀ e ∈ H, ¬ Mono c e := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro R hk hinv
    by_cases hall : ∀ e ∈ H, ¬ Mono (col c0 R) e
    · exact ⟨_, hall⟩
    push Not at hall
    obtain ⟨h, hh, hmh⟩ := hall
    obtain ⟨v, hvh, hvR⟩ := claimB H side hx0 hc0 hδ hinv hh hmh
    have hinv' := claimC H side hadj hinv hh hmh hvh hvR
    have hmem : v ∈ univ \ R := by simp [hvR]
    have hcard : (univ \ insert v R).card < k := by
      have : univ \ insert v R = (univ \ R).erase v := by
        ext u; simp
      rw [this, card_erase_of_mem hmem, ← hk]
      exact Nat.sub_lt (card_pos.2 ⟨v, hmem⟩) one_pos
    exact ih _ hcard _ rfl hinv'

theorem process [Fintype V] (hs : ∀ e ∈ H, 2 ≤ e.card)
    (hadj : ∀ e ∈ H, ∀ f ∈ H, (e ∩ f).card = 1 → side e ≠ side f)
    {h0 : Finset V} (hh0 : h0 ∈ H) (c0 : V → Bool) (hc0 : ∀ e ∈ H, Mono c0 e → e = h0) :
    ∃ c : V → Bool, ∀ e ∈ H, ¬ Mono c e := by
  obtain ⟨x0, hx0⟩ : h0.Nonempty := card_pos.1 (by have := hs h0 hh0; omega)
  set δ := xor (side h0) (c0 x0) with hδdef
  have hδ : side h0 = xor (c0 x0) δ := by
    rw [hδdef]; cases side h0 <;> cases c0 x0 <;> rfl
  have hinv0 : Inv H side c0 δ ∅ := by
    intro e he hm x hx
    have hcol : ∀ u, col c0 ∅ u = c0 u := by intro u; simp [col]
    have hm0 : Mono c0 e := by
      intro u hu w hw; rw [← hcol u, ← hcol w]; exact hm u hu w hw
    have := hc0 e he hm0
    subst this
    rw [hcol x, hm0 x hx x0 hx0]
    exact hδ
  exact loop H side hadj hx0 hc0 hδ _ ∅ rfl hinv0

end process

theorem two_col [Fintype V] (side : Finset V → Bool) :
    ∀ H : Finset (Finset V), (∀ e ∈ H, 2 ≤ e.card) →
      (∀ e ∈ H, ∀ f ∈ H, (e ∩ f).card = 1 → side e ≠ side f) →
      ∃ c : V → Bool, ∀ e ∈ H, ¬ Mono c e := by
  intro H
  induction H using Finset.induction_on with
  | empty => intro _ _; exact ⟨fun _ => true, by simp⟩
  | insert h0 H hnot ih =>
    intro hs hadj
    obtain ⟨c0, hc0⟩ := ih (fun e he => hs e (mem_insert_of_mem he))
      (fun e he f hf => hadj e (mem_insert_of_mem he) f (mem_insert_of_mem hf))
    apply process (insert h0 H) side hs hadj (mem_insert_self h0 H) c0
    intro e he hm
    rcases mem_insert.1 he with rfl | he'
    · rfl
    · exact absurd hm (hc0 e he')

section swap

variable [Fintype V] {b : ℕ} (F P : Finset (Finset V)) (c : V → Bool)

def Good (col : V → Fin b) (i : Fin b) : Prop := ∀ e ∈ F, ¬ ∀ u ∈ e, col u = i

theorem fix_color (hs : ∀ e ∈ F, 2 ≤ e.card)
    (hi : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → (e ∩ f).card ≠ 1)
    (hcov : ∀ v, ∃ B ∈ P, v ∈ B) (hdisj : ∀ B ∈ P, ∀ B' ∈ P, ∀ v, v ∈ B → v ∈ B' → B = B')
    (hcP : ∀ B ∈ P, ¬ Mono c B) (hcF : ∀ e ∈ F, ¬ Mono c e) (i : Fin b) :
    ∀ k, ∀ col : V → Fin b, (∀ B ∈ P, Set.InjOn col B) →
      (univ.filter (fun u => c u = true ∧ col u ≠ i)).card = k →
      ∃ col' : V → Fin b, (∀ B ∈ P, Set.InjOn col' B) ∧ Good F col' i ∧
        ∀ j, j ≠ i → Good F col j → Good F col' j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro col hinj hk
    by_cases hgood : Good F col i
    · exact ⟨col, hinj, hgood, fun j _ hj => hj⟩
    unfold Good at hgood
    push Not at hgood
    obtain ⟨e, heF, hei⟩ := hgood
    -- a vertex of `e` outside `T = {c = true}`
    obtain ⟨v, hve, hcv⟩ : ∃ v ∈ e, c v = false := by
      by_contra hno
      push Not at hno
      apply hcF e heF
      intro u hu w hw
      have h1 := hno u hu; have h2 := hno w hw
      simp only [ne_eq, Bool.not_eq_false] at h1 h2
      rw [h1, h2]
    obtain ⟨B, hBP, hvB⟩ := hcov v
    obtain ⟨w, hwB, hcw⟩ : ∃ w ∈ B, c w = true := by
      by_contra hno
      push Not at hno
      apply hcP B hBP
      intro u hu x hx
      have h1 := hno u hu; have h2 := hno x hx
      simp only [ne_eq, Bool.not_eq_true] at h1 h2
      rw [h1, h2]
    have hwi : col w ≠ i := by
      intro hw
      have : w = v := hinj B hBP hwB hvB (by rw [hw, hei v hve])
      rw [this, hcv] at hcw; exact Bool.false_ne_true hcw
    have hvw : v ≠ w := by intro e'; rw [e', hcw] at hcv; exact Bool.noConfusion hcv
    set σ := Equiv.swap v w with hσ
    set col' : V → Fin b := fun u => col (σ u) with hcol'
    have hσB : ∀ B' ∈ P, ∀ x ∈ B', σ x ∈ B' := by
      intro B' hB' x hx
      rw [hσ]
      by_cases hxv : x = v
      · subst hxv
        rw [Equiv.swap_apply_left]
        have := hdisj B hBP B' hB' x hvB hx
        rw [← this]; exact hwB
      by_cases hxw : x = w
      · subst hxw
        rw [Equiv.swap_apply_right]
        have := hdisj B hBP B' hB' x hwB hx
        rw [← this]; exact hvB
      rw [Equiv.swap_apply_of_ne_of_ne hxv hxw]; exact hx
    have hinj' : ∀ B' ∈ P, Set.InjOn col' B' := by
      intro B' hB' x hx y hy hxy
      have := hinj B' hB' (hσB B' hB' x hx) (hσB B' hB' y hy) hxy
      exact σ.injective this
    have hcolv : col' v = col w := by simp [hcol', hσ]
    have hcolw : col' w = col v := by simp [hcol', hσ]
    have hcolo : ∀ u, u ≠ v → u ≠ w → col' u = col u := by
      intro u h1 h2; simp only [hcol', hσ]; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    -- other colours: monochromatic edges after the swap were monochromatic before
    have hpres : ∀ j, j ≠ i → ∀ f ∈ F, (∀ u ∈ f, col' u = j) → ∀ u ∈ f, col u = j := by
      intro j hji f hf hfj
      have hwf : w ∉ f := by
        intro hwf; have := hfj w hwf; rw [hcolw, hei v hve] at this; exact hji this.symm
      have hvf : v ∉ f := by
        intro hvf
        have hjw : col w = j := by rw [← hcolv]; exact hfj v hvf
        have hinter : f ∩ e = {v} := by
          ext u
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨huf, hue⟩
            by_contra huv
            have huw : u ≠ w := fun e' => hwf (e' ▸ huf)
            have := hfj u huf
            rw [hcolo u huv huw, hei u hue] at this
            exact hji this.symm
          · rintro rfl; exact ⟨hvf, hve⟩
        have hfe : f ≠ e := by
          intro hfe
          rw [hfe, inter_self] at hinter
          have := hs e heF
          rw [hinter, card_singleton] at this
          omega
        exact hi f hf e heF hfe (by rw [hinter, card_singleton])
      intro u hu
      have huv : u ≠ v := fun e' => hvf (e' ▸ hu)
      have huw : u ≠ w := fun e' => hwf (e' ▸ hu)
      rw [← hcolo u huv huw]; exact hfj u hu
    have hfilter : univ.filter (fun u => c u = true ∧ col' u ≠ i) =
        (univ.filter (fun u => c u = true ∧ col u ≠ i)).erase w := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases huw : u = w
      · subst huw; rw [hcolw, hei v hve]; simp
      by_cases huv : u = v
      · subst huv; simp [hcv]
      rw [hcolo u huv huw]; simp [huw]
    have hwmem : w ∈ univ.filter (fun u => c u = true ∧ col u ≠ i) := by
      simp [hcw, hwi]
    have hlt : (univ.filter (fun u => c u = true ∧ col' u ≠ i)).card < k := by
      rw [hfilter, card_erase_of_mem hwmem, ← hk]
      exact Nat.sub_lt (card_pos.2 ⟨w, hwmem⟩) one_pos
    obtain ⟨col'', hinj'', hgood'', hpres''⟩ := ih _ hlt col' hinj' rfl
    refine ⟨col'', hinj'', hgood'', fun j hji hj => hpres'' j hji ?_⟩
    intro f hf hfj
    exact hj f hf (hpres j hji f hf hfj)

end swap

theorem main {V : Type*} [Fintype V] [DecidableEq V] (b : ℕ) (hb : 2 ≤ b)
    (F P : Finset (Finset V))
    (hs : ∀ e ∈ F, 2 ≤ e.card)
    (hi : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → (e ∩ f).card ≠ 1)
    (hP : Prove2MeBlazsikLemonsRainbowBlocks.EqualPartition b P) :
    ∃ c : V → Fin b, (∀ e ∈ F, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v) ∧
      ∀ B ∈ P, Function.Bijective (fun u : (B : Set V) => c u.val) := by
  classical
  have hcov : ∀ v, ∃ B ∈ P, v ∈ B := by
    intro v; obtain ⟨B, ⟨hB, hv⟩, -⟩ := hP.2 v; exact ⟨B, hB, hv⟩
  have hdisj : ∀ B ∈ P, ∀ B' ∈ P, ∀ v, v ∈ B → v ∈ B' → B = B' := by
    intro B hB B' hB' v hv hv'
    obtain ⟨D, -, hD⟩ := hP.2 v
    exact (hD B ⟨hB, hv⟩).trans (hD B' ⟨hB', hv'⟩).symm
  -- step 1: a 2-colouring with every edge and every block non-monochromatic
  obtain ⟨c, hc⟩ := two_col (fun e => decide (e ∈ P)) (F ∪ P)
    (by
      intro e he
      rcases mem_union.1 he with he | he
      · exact hs e he
      · rw [hP.1 e he]; exact hb)
    (by
      intro e he f hf h1
      by_cases heP : e ∈ P
      · by_cases hfP : f ∈ P
        · exfalso
          by_cases hef : e = f
          · subst hef; rw [inter_self, hP.1 e heP] at h1; omega
          · have : Disjoint e f := by
              rw [Finset.disjoint_left]; intro v hve hvf
              exact hef (hdisj e heP f hfP v hve hvf)
            rw [Finset.disjoint_iff_inter_eq_empty.1 this, card_empty] at h1; omega
        · simp [heP, hfP]
      · by_cases hfP : f ∈ P
        · simp [heP, hfP]
        · exfalso
          have heF : e ∈ F := by rcases mem_union.1 he with h | h; exact h; exact absurd h heP
          have hfF : f ∈ F := by rcases mem_union.1 hf with h | h; exact h; exact absurd h hfP
          by_cases hef : e = f
          · subst hef; rw [inter_self] at h1; have := hs e heF; omega
          · exact hi e heF f hfF hef h1)
  have hcP : ∀ B ∈ P, ¬ Mono c B := fun B hB => hc B (mem_union_right _ hB)
  have hcF : ∀ e ∈ F, ¬ Mono c e := fun e he => hc e (mem_union_left _ he)
  -- step 2: an initial colouring injective on every block
  choose blk hblkP hblkv using hcov
  have hf : ∀ B : Finset V, ∃ f : V → Fin b, B ∈ P → Set.InjOn f B := by
    intro B
    by_cases hB : B ∈ P
    · have e := B.equivFin
      have hcard : B.card = b := hP.1 B hB
      refine ⟨fun u => if hu : u ∈ B then Fin.cast hcard (e ⟨u, hu⟩) else ⟨0, by omega⟩, fun _ => ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      simp only [dif_pos hx, dif_pos hy, Fin.cast_inj] at hxy
      exact congrArg Subtype.val (e.injective hxy)
    · exact ⟨fun _ => ⟨0, by omega⟩, fun h => absurd h hB⟩
  choose f hfinj using hf
  set col0 : V → Fin b := fun v => f (blk v) v with hcol0
  have hinj0 : ∀ B ∈ P, Set.InjOn col0 B := by
    intro B hB x hx y hy hxy
    have ex : blk x = B := hdisj _ (hblkP x) B hB x (hblkv x) hx
    have ey : blk y = B := hdisj _ (hblkP y) B hB y (hblkv y) hy
    simp only [hcol0, ex, ey] at hxy
    exact hfinj B hB hx hy hxy
  -- step 3: repair the colours one at a time
  have hall : ∀ S : Finset (Fin b), ∃ col : V → Fin b, (∀ B ∈ P, Set.InjOn col B) ∧
      ∀ j ∈ S, Good F col j := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨col0, hinj0, by simp⟩
    | insert i S hiS ih =>
      obtain ⟨col, hinj, hgood⟩ := ih
      obtain ⟨col', hinj', hgi, hpres⟩ := fix_color F P c hs hi
        (fun v => ⟨blk v, hblkP v, hblkv v⟩) hdisj hcP hcF i _ col hinj rfl
      refine ⟨col', hinj', fun j hj => ?_⟩
      rcases mem_insert.1 hj with rfl | hj
      · exact hgi
      · exact hpres j (fun e => hiS (e ▸ hj)) (hgood j hj)
  obtain ⟨col, hinj, hgood⟩ := hall univ
  refine ⟨col, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx⟩ : e.Nonempty := card_pos.1 (by have := hs e he; omega)
    have := hgood (col x) (mem_univ _) e he
    push Not at this
    obtain ⟨u, hu, hne⟩ := this
    exact ⟨u, hu, x, hx, hne⟩
  · intro B hB
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro x y hxy
      exact Subtype.ext (hinj B hB x.2 y.2 hxy)
    · simp [hP.1 B hB]

end RBSol

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (b : ℕ) (hb : 2 ≤ b)
    (F P : Finset (Finset V))
    (hs : ∀ e ∈ F, 2 ≤ e.card)
    (hi : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → (e ∩ f).card ≠ 1)
    (hP : Prove2MeBlazsikLemonsRainbowBlocks.EqualPartition b P) :
    ∃ c : V → Fin b, (∀ e ∈ F, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v) ∧
      ∀ B ∈ P, Function.Bijective (fun u : (B : Set V) => c u.val) :=
  RBSol.main b hb F P hs hi hP
