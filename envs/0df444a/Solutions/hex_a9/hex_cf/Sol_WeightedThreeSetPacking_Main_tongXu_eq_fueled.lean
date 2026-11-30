-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.tongXu_eq_fueled
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:57:23.761195+00:00
-- url     : https://prove2.me/submissions/a000f9d6-8d1f-4bb2-9545-410722b58805

import Definitions.hex_a2.hex_0c.Def_WeightedThreeSetPacking_Main_AlgorithmFueled

open WeightedThreeSetPacking.Main
open HyperMatchDelay.Batching
open Classical

namespace PTAux
noncomputable section

theorem disj_of_matching {E M : Finset (Finset ℕ)} (h : IsMatching E M) {F G : Finset ℕ}
    (hF : F ∈ M) (hG : G ∈ M) (hne : F ≠ G) : Disjoint F G :=
  h.2 (Finset.mem_coe.mpr hF) (Finset.mem_coe.mpr hG) hne

def pot (w : Finset ℕ → ℝ) (P : Finset (Finset ℕ)) : ℝ := hyperWeight (fun F => w F ^ 2) P

/-- One exchange step keeps a matching and strictly increases the potential. -/
theorem step_spec {E P X : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} (hP : IsMatching E P)
    (hXsub : X ⊆ E \ P) (hXm : IsMatching E X)
    (hlt : hyperWeight (fun F => w F ^ 2) (hyperNeighbors X P) <
        hyperWeight (fun F => w F ^ 2) X) :
    IsMatching E ((P \ hyperNeighbors X P) ∪ X) ∧ pot w P < pot w ((P \ hyperNeighbors X P) ∪ X) := by
  set Nb := hyperNeighbors X P with hNb
  have hNbP : Nb ⊆ P := Finset.filter_subset _ _
  have hXP : Disjoint (P \ Nb) X := by
    rw [Finset.disjoint_left]; intro F hF hFX
    exact (Finset.mem_sdiff.mp (hXsub hFX)).2 (Finset.mem_sdiff.mp hF).1
  refine ⟨⟨Finset.union_subset ((Finset.sdiff_subset).trans hP.1) hXm.1, ?_⟩, ?_⟩
  · intro F hF G hG hne
    simp only [Finset.mem_coe, Finset.mem_union] at hF hG
    have key : ∀ F ∈ P \ Nb, ∀ G ∈ X, Disjoint F G := by
      intro F hF G hG
      by_contra hd
      apply (Finset.mem_sdiff.mp hF).2
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hF).1, Or.inr ⟨G, hG, hd⟩⟩
    rcases hF with hF | hF <;> rcases hG with hG | hG
    · exact disj_of_matching hP (Finset.mem_sdiff.mp hF).1 (Finset.mem_sdiff.mp hG).1 hne
    · exact key F hF G hG
    · exact (key G hG F hF).symm
    · exact disj_of_matching hXm hF hG hne
  · unfold pot hyperWeight weight at *
    rw [Finset.sum_union hXP]
    have := Finset.sum_sdiff hNbP (f := fun F => w F ^ 2)
    linarith

/-- Two runs of the square search agree once both fuels exceed two measures that strictly
decrease along every potential-increasing move between matchings. -/
theorem squareSearch_congr {bound : ℕ} {E : Finset (Finset ℕ)} {w : Finset ℕ → ℝ}
    (μ μ' : Finset (Finset ℕ) → ℕ)
    (hdec : ∀ P P', IsMatching E P → IsMatching E P' → pot w P < pot w P' →
      μ P' < μ P ∧ μ' P' < μ' P) :
    ∀ f f' P, IsMatching E P → μ P < f → μ' P < f' →
      squareSearch bound E w f P = squareSearch bound E w f' P := by
  intro f
  induction f with
  | zero => intro f' P _ h; omega
  | succ n ih =>
    intro f' P hP h1 h2
    cases f' with
    | zero => omega
    | succ n' =>
      simp only [squareSearch]
      split
      · rfl
      · next X h =>
        have hsat := List.find?_some h
        have hmemX := List.mem_of_find?_eq_some h
        rw [List.mem_mergeSort, Finset.mem_toList, Finset.mem_powerset] at hmemX
        simp only [decide_eq_true_eq] at hsat
        obtain ⟨hm', hpot⟩ := step_spec hP hmemX hsat.2.1 hsat.2.2
        obtain ⟨d1, d2⟩ := hdec _ _ hP hm' hpot
        exact ih n' _ hm' (by omega) (by omega)

/-- Two runs of the square search agree once both fuels exceed two measures that strictly
decrease along every potential-increasing move between matchings. -/
theorem hyperSearch_congr {E : Finset (Finset ℕ)} {w : Finset ℕ → ℝ}
    (μ μ' : Finset (Finset ℕ) → ℕ)
    (hdec : ∀ P P', IsMatching E P → IsMatching E P' → pot w P < pot w P' →
      μ P' < μ P ∧ μ' P' < μ' P) :
    ∀ f f' P, IsMatching E P → μ P < f → μ' P < f' →
      hyperSearch E w f P = hyperSearch E w f' P := by
  intro f
  induction f with
  | zero => intro f' P _ h; omega
  | succ n ih =>
    intro f' P hP h1 h2
    cases f' with
    | zero => omega
    | succ n' =>
      simp only [hyperSearch]
      split
      · rfl
      · next X h =>
        have hsat := List.find?_some h
        have hmemX := List.mem_of_find?_eq_some h
        rw [List.mem_mergeSort, Finset.mem_toList, Finset.mem_powerset] at hmemX
        simp only [decide_eq_true_eq] at hsat
        obtain ⟨hm', hpot⟩ := step_spec hP hmemX hsat.2.1 hsat.2.2
        obtain ⟨d1, d2⟩ := hdec _ _ hP hm' hpot
        exact ih n' _ hm' (by omega) (by omega)

/-- The powerset measure. -/
def μpow (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (P : Finset (Finset ℕ)) : ℕ :=
  (E.powerset.filter (fun Q => pot w P < pot w Q)).card

theorem μpow_dec {E : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} {P P' : Finset (Finset ℕ)}
    (hP' : P' ⊆ E) (h : pot w P < pot w P') : μpow E w P' < μpow E w P := by
  unfold μpow
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨P', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP', h⟩, ?_⟩
    intro h'; exact lt_irrefl _ (Finset.mem_filter.mp h').2
  · intro Q hQ
    rw [Finset.mem_filter] at hQ ⊢
    exact ⟨hQ.1, h.trans hQ.2⟩

theorem μpow_lt {E : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} {P : Finset (Finset ℕ)}
    (hP : P ⊆ E) : μpow E w P < 2 ^ E.card := by
  unfold μpow
  rw [← Finset.card_powerset]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨P, Finset.mem_powerset.mpr hP, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩

/-- Integer squared potential. -/
def potZ (w : Finset ℕ → ℝ) (P : Finset (Finset ℕ)) : ℤ := ∑ F ∈ P, ⌊w F⌋ ^ 2

/-- The integer-potential measure with ceiling `x`. -/
def μint (x : ℝ) (w : Finset ℕ → ℝ) (P : Finset (Finset ℕ)) : ℕ := (⌊x⌋ - potZ w P).toNat

theorem potZ_cast {E P : Finset (Finset ℕ)} {w : Finset ℕ → ℝ}
    (hint : ∀ F ∈ E, ((⌊w F⌋ : ℤ) : ℝ) = w F) (hP : P ⊆ E) : (potZ w P : ℝ) = pot w P := by
  unfold potZ pot hyperWeight weight
  push_cast
  exact Finset.sum_congr rfl (fun F hF => by rw [hint F (hP hF)])

theorem pot_le {E P : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} {M : ℝ}
    (hb : ∀ F ∈ E, 0 ≤ w F ∧ w F ≤ M) (hP : P ⊆ E) : pot w P ≤ E.card * M ^ 2 := by
  unfold pot hyperWeight weight
  have h1 : ∑ F ∈ P, w F ^ 2 ≤ ∑ F ∈ P, M ^ 2 :=
    Finset.sum_le_sum (fun F hF => pow_le_pow_left₀ (hb F (hP hF)).1 (hb F (hP hF)).2 2)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h2 : (P.card : ℝ) ≤ E.card := by exact_mod_cast Finset.card_le_card hP
  nlinarith [sq_nonneg M]

theorem potZ_nonneg (w : Finset ℕ → ℝ) (P : Finset (Finset ℕ)) : 0 ≤ potZ w P :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Fuel independence of the square search on integral, bounded weights. -/
theorem squareSearch_fuel_eq {bound : ℕ} {E : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} (M : ℝ)
    (f : ℕ) (hint : ∀ F ∈ E, ((⌊w F⌋ : ℤ) : ℝ) = w F) (hb : ∀ F ∈ E, 0 ≤ w F ∧ w F ≤ M)
    (hf : (E.card : ℝ) * M ^ 2 < f) (P : Finset (Finset ℕ)) (hP : IsMatching E P) :
    squareSearch bound E w (2 ^ E.card) P = squareSearch bound E w f P := by
  set x := (E.card : ℝ) * M ^ 2
  have hZle : ∀ Q, Q ⊆ E → potZ w Q ≤ ⌊x⌋ := by
    intro Q hQ
    apply Int.le_floor.2
    rw [potZ_cast hint hQ]; exact pot_le hb hQ
  apply squareSearch_congr (μpow E w) (μint x w)
  · intro P1 P2 _ h2 hlt
    refine ⟨μpow_dec h2.1 hlt, ?_⟩
    unfold μint
    have hlt' : potZ w P1 < potZ w P2 := by
      have := hlt; rw [← potZ_cast hint h2.1, ← potZ_cast hint (by
        intro F hF; by_contra hc; exact absurd hF (by
          intro hF'; exact hc (by
            -- P1 ⊆ E follows from the matching hypothesis
            exact (‹IsMatching E P1›).1 hF')))] at this
      exact_mod_cast this
    have := hZle P2 h2.1
    omega
  · exact hP
  · exact μpow_lt hP.1
  · unfold μint
    have h0 := potZ_nonneg w P
    have hx0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.2 (by positivity)
    have : ⌊x⌋ < (f : ℤ) := Int.floor_lt.2 (by exact_mod_cast hf)
    omega

/-- Fuel independence of the square search on integral, bounded weights. -/
theorem hyperSearch_fuel_eq {E : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} (M : ℝ)
    (f : ℕ) (hint : ∀ F ∈ E, ((⌊w F⌋ : ℤ) : ℝ) = w F) (hb : ∀ F ∈ E, 0 ≤ w F ∧ w F ≤ M)
    (hf : (E.card : ℝ) * M ^ 2 < f) (P : Finset (Finset ℕ)) (hP : IsMatching E P) :
    hyperSearch E w (2 ^ E.card) P = hyperSearch E w f P := by
  set x := (E.card : ℝ) * M ^ 2
  have hZle : ∀ Q, Q ⊆ E → potZ w Q ≤ ⌊x⌋ := by
    intro Q hQ
    apply Int.le_floor.2
    rw [potZ_cast hint hQ]; exact pot_le hb hQ
  apply hyperSearch_congr (μpow E w) (μint x w)
  · intro P1 P2 _ h2 hlt
    refine ⟨μpow_dec h2.1 hlt, ?_⟩
    unfold μint
    have hlt' : potZ w P1 < potZ w P2 := by
      have := hlt; rw [← potZ_cast hint h2.1, ← potZ_cast hint (by
        intro F hF; by_contra hc; exact absurd hF (by
          intro hF'; exact hc (by
            -- P1 ⊆ E follows from the matching hypothesis
            exact (‹IsMatching E P1›).1 hF')))] at this
      exact_mod_cast this
    have := hZle P2 h2.1
    omega
  · exact hP
  · exact μpow_lt hP.1
  · unfold μint
    have h0 := potZ_nonneg w P
    have hx0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.2 (by positivity)
    have : ⌊x⌋ < (f : ℤ) := Int.floor_lt.2 (by exact_mod_cast hf)
    omega

/-- The greedy packing contains a maximum-weight member. -/
theorem greedy_max (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (hnn : ∀ F ∈ E, 0 ≤ w F) :
    ∀ F ∈ E, w F ≤ hyperWeight w (hyperGreedy E w) := by
  intro F hF
  unfold hyperGreedy
  set le : Finset ℕ → Finset ℕ → Bool := fun F H => decide (w H < w F ∨
    (w H = w F ∧ Encodable.encode F ≤ Encodable.encode H)) with hle
  set l := E.toList.mergeSort le with hl
  have hlE : ∀ e ∈ l, e ∈ E := by
    intro e he; rw [hl, List.mem_mergeSort, Finset.mem_toList] at he; exact he
  have hFl : F ∈ l := by rw [hl, List.mem_mergeSort, Finset.mem_toList]; exact hF
  have hsorted : l.Pairwise (fun a b => le a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      simp only [hle, decide_eq_true_eq] at hab hbc ⊢
      rcases hab with h | ⟨h1, h2⟩ <;> rcases hbc with h' | ⟨h1', h2'⟩
      · exact Or.inl (h'.trans h)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, h2.trans h2'⟩
    · intro a b
      simp only [hle, Bool.or_eq_true, decide_eq_true_eq]
      rcases lt_trichotomy (w a) (w b) with h | h | h
      · exact Or.inr (Or.inl h)
      · rcases le_total (Encodable.encode a) (Encodable.encode b) with h' | h'
        · exact Or.inl (Or.inr ⟨h.symm, h'⟩)
        · exact Or.inr (Or.inr ⟨h, h'⟩)
      · exact Or.inl (Or.inl h)
  cases hlc : l with
  | nil => rw [hlc] at hFl; simp at hFl
  | cons x xs =>
    rw [hlc] at hsorted hFl hlE
    have hx : x ∈ E := hlE x (List.mem_cons_self ..)
    have hFx : w F ≤ w x := by
      rcases List.mem_cons.1 hFl with rfl | hFxs
      · exact le_rfl
      · have := List.rel_of_pairwise_cons hsorted hFxs
        simp only [hle, decide_eq_true_eq] at this
        rcases this with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
    rw [List.foldl_cons]
    have h1 : greedyStep ∅ x = {x} := by unfold greedyStep; simp
    rw [h1]
    -- the fold only adds sets of E and keeps x
    have key : ∀ (ys : List (Finset ℕ)) (M : Finset (Finset ℕ)), (∀ y ∈ ys, y ∈ E) →
        M ⊆ ys.foldl greedyStep M ∧ (M ⊆ E → ys.foldl greedyStep M ⊆ E) := by
      intro ys
      induction ys with
      | nil => intro M _; exact ⟨le_rfl, id⟩
      | cons y ys ih =>
        intro M hys
        simp only [List.foldl_cons]
        have hstep : M ⊆ greedyStep M y ∧ (M ⊆ E → greedyStep M y ⊆ E) := by
          unfold greedyStep; split_ifs
          · exact ⟨Finset.subset_insert _ _,
              fun h => Finset.insert_subset (hys y (List.mem_cons_self ..)) h⟩
          · exact ⟨le_rfl, id⟩
        obtain ⟨a1, a2⟩ := ih (greedyStep M y) (fun z hz => hys z (List.mem_cons_of_mem _ hz))
        exact ⟨hstep.1.trans a1, fun h => a2 (hstep.2 h)⟩
    obtain ⟨k1, k2⟩ := key xs {x} (fun y hy => hlE y (List.mem_cons_of_mem _ hy))
    have hsub := k2 (by simpa using hx)
    have hxG := k1 (Finset.mem_singleton_self x)
    unfold hyperWeight weight
    exact hFx.trans (Finset.single_le_sum (fun G hG => hnn G (hsub hG)) hxG)

theorem greedy_matching (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) :
    IsMatching E (hyperGreedy E w) ∧ (E.Nonempty → (hyperGreedy E w).Nonempty) := by
  unfold hyperGreedy
  set l := E.toList.mergeSort (fun F H => decide (w H < w F ∨
    (w H = w F ∧ Encodable.encode F ≤ Encodable.encode H))) with hl
  have hlE : ∀ e ∈ l, e ∈ E := by
    intro e he; rw [hl, List.mem_mergeSort, Finset.mem_toList] at he; exact he
  have gf : ∀ (l : List (Finset ℕ)) (M : Finset (Finset ℕ)),
      (∀ e ∈ l, e ∈ E) → IsMatching E M →
      IsMatching E (l.foldl greedyStep M) ∧ M ⊆ l.foldl greedyStep M := by
    intro l
    induction l with
    | nil => intro M _ hM; exact ⟨hM, le_rfl⟩
    | cons e l ih =>
      intro M hl hM
      simp only [List.foldl_cons]
      have hstep : IsMatching E (greedyStep M e) ∧ M ⊆ greedyStep M e := by
        unfold greedyStep
        split_ifs with h
        · refine ⟨⟨Finset.insert_subset (hl e (List.mem_cons_self ..)) hM.1, ?_⟩,
            Finset.subset_insert _ _⟩
          rw [Finset.coe_insert]
          exact hM.2.insert (fun j hj _ => h j hj)
        · exact ⟨hM, le_rfl⟩
      obtain ⟨h1, h2⟩ := ih (greedyStep M e) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hstep.1
      exact ⟨h1, hstep.2.trans h2⟩
  have hemp : IsMatching E (∅ : Finset (Finset ℕ)) := ⟨Finset.empty_subset _, by simp⟩
  refine ⟨(gf l ∅ hlE hemp).1, ?_⟩
  intro hne
  obtain ⟨e, he⟩ := hne
  have hel : e ∈ l := by rw [hl, List.mem_mergeSort, Finset.mem_toList]; exact he
  cases hlc : l with
  | nil => rw [hlc] at hel; simp at hel
  | cons x xs =>
    rw [List.foldl_cons]
    have hx : x ∈ E := hlE x (by rw [hlc]; exact List.mem_cons_self ..)
    have h1 : greedyStep ∅ x = {x} := by unfold greedyStep; simp
    rw [h1]
    have := (gf xs {x} (fun y hy => hlE y (by rw [hlc]; exact List.mem_cons_of_mem _ hy))
      ⟨by simpa using hx, by simp⟩).2
    exact ⟨x, this (Finset.mem_singleton_self x)⟩

/-- Phase II: `scaledBerman` equals its fueled version for positive weights. -/
theorem scaledBerman_eq (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (hpos : ∀ F ∈ E, 0 < w F) :
    scaledBerman E w = scaledBermanFueled E w := by
  unfold scaledBerman scaledBermanFueled
  split_ifs with hE0
  · rfl
  dsimp only
  have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE0
  set G := hyperGreedy E w with hG
  have hGpos : 0 < hyperWeight w G := by
    obtain ⟨F, hF⟩ := (greedy_matching E w).2 hEne
    unfold hyperWeight weight
    exact Finset.sum_pos (fun F hF => hpos F ((greedy_matching E w).1.1 hF)) ⟨F, hF⟩
  set sc := (11 * (E.card : ℝ)) / hyperWeight w G with hsc
  have hscpos : 0 ≤ sc := by positivity
  set w' : Finset ℕ → ℝ := fun F => (⌊sc * w F⌋ : ℝ) with hw'
  set S := E.filter (fun F => 0 < w' F) with hS
  apply hyperSearch_fuel_eq (11 * (E.card : ℝ))
  · intro F _; simp [hw']
  · intro F hF
    rw [hS, Finset.mem_filter] at hF
    refine ⟨hF.2.le, ?_⟩
    have h1 : w' F ≤ sc * w F := Int.floor_le _
    have h2 : w F ≤ hyperWeight w G :=
      greedy_max E w (fun F hF => (hpos F hF).le) F hF.1
    have h3 : sc * hyperWeight w G = 11 * E.card := by rw [hsc]; field_simp
    nlinarith
  · have hc : (S.card : ℝ) ≤ E.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    push_cast
    have : (S.card : ℝ) * (11 * (E.card : ℝ)) ^ 2 ≤ 121 * (E.card : ℝ) ^ 3 := by
      have h0 : (0 : ℝ) ≤ (E.card : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  · exact (greedy_matching S w').1

section Gen
variable {V : Type} [Fintype V] [DecidableEq V]

theorem gain_empty (D : Analysis V) : gain D ∅ = 0 := by
  unfold gain mass neighbors; simp

theorem foldl_best {α : Type} (g : α → ℝ) (l : List α) :
    ∀ b : α, (g b ≤ g (l.foldl (fun best X => if g best < g X then X else best) b)) ∧
      (∀ X ∈ l, g X ≤ g (l.foldl (fun best X => if g best < g X then X else best) b)) := by
  induction l with
  | nil => intro b; simp
  | cons x xs ih =>
    intro b
    set b' := if g b < g x then x else b with hb'
    obtain ⟨h1, h2⟩ := ih b'
    simp only [List.foldl_cons]
    have hbb' : g b ≤ g b' ∧ g x ≤ g b' := by
      rw [hb']; split_ifs with h
      · exact ⟨h.le, le_rfl⟩
      · exact ⟨le_rfl, not_lt.mp h⟩
    refine ⟨le_trans hbb'.1 h1, ?_⟩
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hX
    · exact le_trans hbb'.2 h1
    · exact h2 X hX

theorem auxWeight_pos (D : Analysis V) (sets : V → Finset ℕ) (U : Finset ℕ)
    (hU : U ∈ auxiliaryFamily D sets) : 0 < auxiliaryWeight D sets U := by
  unfold auxiliaryFamily at hU
  obtain ⟨X0, hX0, hX0U⟩ := Finset.mem_image.mp hU
  unfold auxiliaryWeight representative
  set l := ((repairCandidates D).toList.filter fun X => groundUnion sets X = U).mergeSort
    (fun X Y => decide (Encodable.encode (X.image sets) ≤ Encodable.encode (Y.image sets))) with hl
  have hX0l : X0 ∈ l := by
    rw [hl, List.mem_mergeSort, List.mem_filter]
    exact ⟨Finset.mem_toList.mpr hX0, by simpa using hX0U⟩
  have hg := (foldl_best (gain D) l ∅).2 X0 hX0l
  have hpos : 0 < gain D X0 := by
    unfold repairCandidates at hX0; exact (Finset.mem_filter.mp hX0).2.2.2.2
  linarith

theorem repairedPacking_eq (D : Analysis V) (sets : V → Finset ℕ) :
    repairedPacking D sets = repairedPackingFueled D sets := by
  unfold repairedPacking repairedPackingFueled selectedRepairs selectedRepairsFueled
  rw [scaledBerman_eq _ _ (auxWeight_pos D sets)]

end Gen

/-- Phase I with fuel `2^|E|` equals Phase I with any fuel above the potential bound. -/
theorem phaseOne_eq (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (M : ℝ) (f : ℕ)
    (hint : ∀ F ∈ E, ((⌊w F⌋ : ℤ) : ℝ) = w F) (hb : ∀ F ∈ E, 0 ≤ w F ∧ w F ≤ M)
    (hf : (E.card : ℝ) * M ^ 2 < f) : phaseOne E w = phaseOneFueled f E w := by
  unfold phaseOne phaseOneFueled
  exact squareSearch_fuel_eq M f hint hb hf _ (greedy_matching E w).1

theorem targetRatio_val : targetRatio = 4227 / 2500 := rfl

theorem candidate_eq (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (hpos : ∀ F ∈ E, 0 < w F)
    (F : Finset ℕ) (hF : F ∈ E) : wrapperCandidate E w F = wrapperCandidateFueled E w F := by
  unfold wrapperCandidate wrapperCandidateFueled
  simp only []
  split_ifs with hSF
  · rfl
  set SF := residualFamily E F with hSFdef
  have hSFE : SF ⊆ E := Finset.filter_subset _ _
  have hSFne : SF.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSF
  set n : ℝ := (E.card : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Finset.card_pos.2 ⟨F, hF⟩
  set P0 := hyperGreedy SF w with hP0
  have hP0pos : 0 < hyperWeight w P0 := by
    obtain ⟨G, hG⟩ := (greedy_matching SF w).2 hSFne
    unfold hyperWeight weight
    exact Finset.sum_pos (fun G hG => hpos G (hSFE ((greedy_matching SF w).1.1 hG))) ⟨G, hG⟩
  set zeta := (targetRatio - 1) / n with hzeta
  have hzpos : 0 < zeta := by rw [hzeta, targetRatio_val]; apply div_pos (by norm_num) hnpos
  set lam := n / (zeta * hyperWeight w P0) with hlam
  have hlampos : 0 ≤ lam := by positivity
  set wbar : Finset ℕ → ℝ := fun H => (⌊lam * w H⌋ : ℝ) with hwbar
  set S := SF.filter (fun H => 0 < wbar H) with hS
  have hSSF : S ⊆ SF := Finset.filter_subset _ _
  set Mb : ℝ := n ^ 2 / (targetRatio - 1) with hMb
  have hlamP0 : lam * hyperWeight w P0 = Mb := by
    rw [hlam, hzeta, hMb]; field_simp
  have hphase : phaseOne S wbar = phaseOneFueled (3 * E.card ^ 5 + 1) S wbar := by
    apply phaseOne_eq S wbar Mb
    · intro H _; simp [hwbar]
    · intro H hH
      rw [hS, Finset.mem_filter] at hH
      refine ⟨hH.2.le, ?_⟩
      have h1 : wbar H ≤ lam * w H := Int.floor_le _
      have h2 : w H ≤ hyperWeight w P0 :=
        greedy_max SF w (fun G hG => (hpos G (hSFE hG)).le) H hH.1
      have := mul_le_mul_of_nonneg_left h2 hlampos
      linarith
    · have hc : (S.card : ℝ) ≤ n := by
        rw [hn]; exact_mod_cast Finset.card_le_card (hSSF.trans hSFE)
      have hM2 : Mb ^ 2 = n ^ 4 * (2500 / 1727) ^ 2 := by
        rw [hMb, targetRatio_val]; ring
      rw [hM2]
      push_cast
      have h4 : 0 ≤ n ^ 4 := by positivity
      have : (S.card : ℝ) * (n ^ 4 * (2500 / 1727) ^ 2) ≤ n * (n ^ 4 * 3) := by
        apply mul_le_mul hc _ (by positivity) hnpos.le
        nlinarith
      rw [← hn]
      nlinarith
  unfold twoPhaseCore twoPhaseCoreFueled
  rw [hphase, repairedPacking_eq]

theorem wrapperPacking_eq (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (hpos : ∀ F ∈ E, 0 < w F) :
    wrapperPacking E w = wrapperPackingFueled E w := by
  unfold wrapperPacking wrapperPackingFueled
  rw [List.map_congr_left (f := wrapperCandidate E w) (g := wrapperCandidateFueled E w)]
  intro F hF
  rw [List.mem_mergeSort, Finset.mem_toList] at hF
  exact candidate_eq E w hpos F hF

theorem fold_weight (F : Finset ℕ) : ∀ (l : List InputEdge) (w0 : ℚ),
    (∀ e ∈ l, 0 < e.numerator ∧ 0 < e.denominator) → 0 ≤ w0 →
    ((∃ e ∈ l, e.ground.toFinset = F) → 0 < l.foldl (fun w e => if e.ground.toFinset = F then
      (e.numerator : ℚ) / e.denominator else w) w0) := by
  intro l
  induction l with
  | nil => intro w0 _ _ ⟨e, he, _⟩; simp at he
  | cons x xs ih =>
    intro w0 hv h0 hex
    simp only [List.foldl_cons]
    have hvx := hv x (List.mem_cons_self ..)
    have hxpos : (0 : ℚ) < (x.numerator : ℚ) / x.denominator :=
      div_pos (by exact_mod_cast hvx.1) (by exact_mod_cast hvx.2)
    have hv' : ∀ e ∈ xs, 0 < e.numerator ∧ 0 < e.denominator :=
      fun e he => hv e (List.mem_cons_of_mem _ he)
    have key : ∀ (l : List InputEdge) (u : ℚ), (∀ e ∈ l, 0 < e.numerator ∧ 0 < e.denominator) →
        0 < u → 0 < l.foldl (fun w e => if e.ground.toFinset = F then
          (e.numerator : ℚ) / e.denominator else w) u := by
      intro l
      induction l with
      | nil => intro u _ hu; simpa using hu
      | cons y ys ihy =>
        intro u hv2 hu
        simp only [List.foldl_cons]
        have hvy := hv2 y (List.mem_cons_self ..)
        apply ihy _ (fun e he => hv2 e (List.mem_cons_of_mem _ he))
        split_ifs
        · exact div_pos (by exact_mod_cast hvy.1) (by exact_mod_cast hvy.2)
        · exact hu
    split_ifs with hxF
    · exact key xs _ hv' hxpos
    · obtain ⟨e, he, heF⟩ := hex
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd heF hxF
      · exact ih _ hv' h0 ⟨e, he, heF⟩

theorem weight_pos (I : Input) : ∀ F ∈ I.family, 0 < I.weight F := by
  intro F hF
  have hv : ∀ e ∈ I.entries, 0 < e.numerator ∧ 0 < e.denominator :=
    fun e he => ⟨(I.valid e he).2.2.2.1, (I.valid e he).2.2.2.2⟩
  have hmem : ∃ e ∈ I.entries, e.ground.toFinset = F := by simpa [Input.family] using hF
  have := fold_weight F I.entries 0 hv le_rfl hmem
  unfold Input.weight Input.rationalWeight
  exact_mod_cast this

end
end PTAux

open PTAux in
theorem solution : tongXuAlgorithm = tongXuAlgorithmFueled := by
  funext I
  unfold tongXuAlgorithm tongXuAlgorithmFueled
  rw [wrapperPacking_eq _ _ (weight_pos I)]
