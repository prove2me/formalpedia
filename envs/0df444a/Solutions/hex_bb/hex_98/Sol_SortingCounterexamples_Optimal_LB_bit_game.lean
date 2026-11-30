-- Prove2me | solution 1 for SortingCounterexamples.Optimal.LB.bit_game
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:48:32.510621+00:00
-- url     : https://prove2.me/submissions/d4ec8e38-859e-4bd4-bc7a-8448a59511e2

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol

open MeasureTheory
open scoped ENNReal

open SortingCounterexamples.Optimal

namespace F7BitGame

variable {n D : ℕ}

def wrongB (g : Ranking n → Fin D → (Fin D → Bool) → Bool) (π : Ranking n)
    (b : Fin D → Bool) (k : ℕ) : Bool :=
  if hk : k < D then b ⟨k, hk⟩ != g π ⟨k, hk⟩ b else false

lemma exists_stop (g : Ranking n → Fin D → (Fin D → Bool) → Bool) (π : Ranking n)
    (b : Fin D → Bool) : ∃ k, k = D ∨ wrongB g π b k = true := ⟨D, Or.inl rfl⟩

def depth (g : Ranking n → Fin D → (Fin D → Bool) → Bool) (π : Ranking n)
    (b : Fin D → Bool) : ℕ := Nat.find (exists_stop g π b)

section
variable (g : Ranking n → Fin D → (Fin D → Bool) → Bool) (π : Ranking n) (b : Fin D → Bool)

lemma depth_le : depth g π b ≤ D := Nat.find_min' _ (Or.inl rfl)

lemma depth_spec (i : Fin D) (hi : i.val = depth g π b) : b i ≠ g π i b := by
  have h := Nat.find_spec (exists_stop g π b)
  rw [← depth, ← hi] at h
  rcases h with h | h
  · exact absurd h (ne_of_lt i.isLt)
  · simp [wrongB, i.isLt] at h
    exact h

lemma depth_min (i : Fin D) (hi : i.val < depth g π b) : b i = g π i b := by
  have h := Nat.find_min (exists_stop g π b) (m := i.val) hi
  simp only [not_or] at h
  have h2 := h.2
  simp [wrongB, i.isLt] at h2
  exact h2

lemma depth_eq (k : ℕ) (hkD : k ≤ D) (hw : ∀ i : Fin D, i.val = k → b i ≠ g π i b)
    (hmin : ∀ i : Fin D, i.val < k → b i = g π i b) : depth g π b = k := by
  unfold depth
  rw [Nat.find_eq_iff]
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge k D with h | h
    · right
      have := hw ⟨k, h⟩ rfl
      simp [wrongB, h, this]
    · left; omega
  · intro j hj
    have hjD : j < D := by omega
    simp only [not_or]
    refine ⟨by omega, ?_⟩
    have := hmin ⟨j, hjD⟩ hj
    simp [wrongB, hjD, this]

lemma depth_eq_D (h : ∀ s, b s = g π s b) : depth g π b = D :=
  depth_eq g π b D le_rfl (fun i hi => absurd hi (ne_of_lt i.isLt)) (fun i _ => h i)

end

variable (g : Ranking n → Fin D → (Fin D → Bool) → Bool) (O : (Fin D → Bool) → Oracle n)
  (L : DetLearner n)

def step (b : Fin D → Bool) (t : ℕ) : ℕ :=
  match run L (O b) t with
  | none => 0
  | some h => min D (depth g (L h) b + 1)

def mm (b : Fin D → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => max (mm b t) (step g O L b t)

lemma step_le (b : Fin D → Bool) (t : ℕ) : step g O L b t ≤ D := by
  unfold step; split <;> omega

lemma mm_le (b : Fin D → Bool) : ∀ t, mm g O L b t ≤ D
  | 0 => by simp [mm]
  | t + 1 => by
    simp only [mm]
    exact max_le (mm_le b t) (step_le g O L b t)

lemma mm_succ_ge (b : Fin D → Bool) (t : ℕ) : mm g O L b t ≤ mm g O L b (t + 1) := by
  simp only [mm]; exact le_max_left _ _

lemma mm_mono (b : Fin D → Bool) {t t' : ℕ} (h : t ≤ t') : mm g O L b t ≤ mm g O L b t' :=
  monotone_nat_of_le_succ (fun t => mm_succ_ge g O L b t) h

lemma run_succ (O' : Oracle n) (t : ℕ) :
    run L O' (t + 1) = (run L O' t).bind fun h => (O' h (L h)).map fun s => h ++ [(L h, s)] := rfl

lemma run_none_mono (O' : Oracle n) {t t' : ℕ} (h : t ≤ t') (ht : run L O' t = none) :
    run L O' t' = none := by
  induction h with
  | refl => exact ht
  | step _ ih => rw [run_succ, ih]; rfl

lemma mm_succ_of_none (b : Fin D → Bool) (t : ℕ) (h : run L (O b) t = none) :
    mm g O L b (t + 1) = mm g O L b t := by
  simp [mm, step, h]

lemma mm_succ_of_some (b : Fin D → Bool) (t : ℕ) (h : Transcript n) (hr : run L (O b) t = some h) :
    mm g O L b (t + 1) = max (mm g O L b t) (min D (depth g (L h) b + 1)) := by
  simp [mm, step, hr]

theorem inv
    (hg : ∀ π s (b b' : Fin D → Bool), (∀ i, i < s → b i = b' i) → g π s b = g π s b')
    (hloc : ∀ (b b' : Fin D → Bool) h π (s : Fin D), b s ≠ g π s b →
        (∀ i, i < s → b i = g π i b) → (∀ i, i ≤ s → b' i = b i) → O b' h π = O b h π) :
    ∀ t (b b' : Fin D → Bool), (∀ i : Fin D, i.val < mm g O L b t → b' i = b i) →
      run L (O b') t = run L (O b) t ∧ mm g O L b' t = mm g O L b t := by
  intro t
  induction t with
  | zero => intro b b' _; simp [run, mm]
  | succ t ih =>
    intro b b' hag
    have hag0 : ∀ i : Fin D, i.val < mm g O L b t → b' i = b i :=
      fun i hi => hag i (lt_of_lt_of_le hi (mm_succ_ge g O L b t))
    obtain ⟨hr, hm⟩ := ih b b' hag0
    cases hrun : run L (O b) t with
    | none =>
      have hr' : run L (O b') t = none := by rw [hr, hrun]
      refine ⟨?_, ?_⟩
      · rw [run_succ, run_succ, hr', hrun]; rfl
      · rw [mm_succ_of_none g O L b' t hr', mm_succ_of_none g O L b t hrun, hm]
    | some h =>
      have hr' : run L (O b') t = some h := by rw [hr, hrun]
      by_cases hd : depth g (L h) b < D
      · have hge : depth g (L h) b + 1 ≤ mm g O L b (t + 1) := by
          rw [mm_succ_of_some g O L b t h hrun]
          exact le_trans (by omega) (le_max_right _ _)
        have hagd : ∀ i : Fin D, i.val ≤ depth g (L h) b → b' i = b i := by
          intro i hi
          exact hag i (by omega)
        have hdep : depth g (L h) b' = depth g (L h) b := by
          apply depth_eq g (L h) b' _ (depth_le g (L h) b)
          · intro i hi
            have hgi : g (L h) i b' = g (L h) i b :=
              hg (L h) i b' b (fun j hj => hagd j (by
                have : j.val < i.val := hj
                omega))
            rw [hagd i (by omega), hgi]
            exact depth_spec g (L h) b i hi
          · intro i hi
            have hgi : g (L h) i b' = g (L h) i b :=
              hg (L h) i b' b (fun j hj => hagd j (by
                have : j.val < i.val := hj
                omega))
            rw [hagd i (by omega), hgi]
            exact depth_min g (L h) b i hi
        have hO : O b' h (L h) = O b h (L h) :=
          hloc b b' h (L h) ⟨depth g (L h) b, hd⟩ (depth_spec g (L h) b _ rfl)
            (fun i hi => depth_min g (L h) b i hi)
            (fun i hi => hagd i (by simpa [Fin.le_def] using hi))
        refine ⟨?_, ?_⟩
        · rw [run_succ, run_succ, hr', hrun]
          simp only [Option.bind_some, hO]
        · rw [mm_succ_of_some g O L b' t h hr', mm_succ_of_some g O L b t h hrun, hm, hdep]
      · have hD : depth g (L h) b = D := le_antisymm (depth_le g (L h) b) (by omega)
        have hge : D ≤ mm g O L b (t + 1) := by
          rw [mm_succ_of_some g O L b t h hrun, hD]
          exact le_trans (by omega) (le_max_right _ _)
        have hbb : b' = b := funext fun i => hag i (by have := i.isLt; omega)
        subst hbb
        exact ⟨rfl, rfl⟩

lemma approve (happ : ∀ b h π, O b h π = none → ∀ s, b s = g π s b)
    (b : Fin D → Bool) (t : ℕ) (h : Transcript n) (hr : run L (O b) t = some h)
    (hn : run L (O b) (t + 1) = none) : mm g O L b (t + 1) = D := by
  rw [run_succ, hr] at hn
  simp only [Option.bind_some, Option.map_eq_none_iff] at hn
  have hD := depth_eq_D g (L h) b (happ b h (L h) hn)
  rw [mm_succ_of_some g O L b t h hr, hD]
  have := mm_le g O L b t
  omega


def flip (k : ℕ) (b : Fin D → Bool) : Fin D → Bool := fun i => if i.val = k then !(b i) else b i

theorem halving
    (hg : ∀ π s (b b' : Fin D → Bool), (∀ i, i < s → b i = b' i) → g π s b = g π s b')
    (hloc : ∀ (b b' : Fin D → Bool) h π (s : Fin D), b s ≠ g π s b →
        (∀ i, i < s → b i = g π i b) → (∀ i, i ≤ s → b' i = b i) → O b' h π = O b h π)
    (t j : ℕ) :
    2 * (Finset.univ.filter (fun b => j + 1 < mm g O L b (t+1) - mm g O L b t)).card ≤
      (Finset.univ.filter (fun b => j < mm g O L b (t+1) - mm g O L b t)).card := by
  set S := fun j => Finset.univ.filter
    (fun b : Fin D → Bool => j < mm g O L b (t+1) - mm g O L b t) with hS
  show 2 * (S (j+1)).card ≤ (S j).card
  have hsub : S (j+1) ⊆ S j := by
    intro b; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have key : ∀ b ∈ S (j+1), mm g O L (flip (mm g O L b t + j) b) t = mm g O L b t ∧
      mm g O L (flip (mm g O L b t + j) b) (t+1) - mm g O L (flip (mm g O L b t + j) b) t
        = j + 1 := by
    intro b hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    set m := mm g O L b t with hmdef
    set s := m + j with hsdef
    have hagS : ∀ i : Fin D, i.val < s → flip s b i = b i := by
      intro i hi; simp only [flip]; rw [if_neg (by omega)]
    have hagm : ∀ i : Fin D, i.val < mm g O L b t → flip s b i = b i :=
      fun i hi => hagS i (by omega)
    cases hrun : run L (O b) t with
    | none => rw [mm_succ_of_none g O L b t hrun] at hb; omega
    | some h =>
      have h1 := mm_succ_of_some g O L b t h hrun
      have hle := mm_le g O L b (t+1)
      have hdep : s < depth g (L h) b := by
        rw [h1] at hb hle; omega
      have hsD : s < D := lt_of_lt_of_le hdep (depth_le g (L h) b)
      obtain ⟨hr', hm'⟩ := inv g O L hg hloc t b (flip s b) hagm
      have hd' : depth g (L h) (flip s b) = s := by
        apply depth_eq g (L h) (flip s b) s hsD.le
        · intro i hi
          have hgi : g (L h) i (flip s b) = g (L h) i b :=
            hg (L h) i (flip s b) b (fun j' hj' => hagS j' (by
              have : j'.val < i.val := hj'; omega))
          rw [hgi, ← depth_min g (L h) b i (by omega)]
          simp [flip, hi]
        · intro i hi
          have hgi : g (L h) i (flip s b) = g (L h) i b :=
            hg (L h) i (flip s b) b (fun j' hj' => hagS j' (by
              have : j'.val < i.val := hj'; omega))
          rw [hagS i hi, hgi]
          exact depth_min g (L h) b i (by omega)
      refine ⟨hm', ?_⟩
      rw [mm_succ_of_some g O L (flip s b) t h (hr'.trans hrun), hd', hm']
      omega
  have hmaps : Set.MapsTo (fun b => flip (mm g O L b t + j) b) (S (j+1) : Set _)
      ((S j \ S (j+1) : Finset _) : Set _) := by
    intro b hb
    have := key b hb
    simp only [S, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hinj : Set.InjOn (fun b => flip (mm g O L b t + j) b) (S (j+1) : Set _) := by
    intro b1 hb1 b2 hb2 heq
    have e1 := (key b1 hb1).1
    have e2 := (key b2 hb2).1
    simp only at heq
    have hm : mm g O L b1 t = mm g O L b2 t := by rw [← e1, ← e2, heq]
    funext i
    have := congrFun heq i
    rw [hm] at this
    simp only [flip] at this
    split_ifs at this <;> simpa using this
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_sdiff_of_subset hsub] at hc
  have := Finset.card_le_card hsub
  omega

lemma geom (a : ℕ → ℕ) (h : ∀ j, 2 * a (j+1) ≤ a j) :
    ∀ N, ∑ j ∈ Finset.range N, a j + 2 * a N ≤ 2 * a 0
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ]
    have := geom a h N
    have := h N
    omega

theorem round_bound
    (hg : ∀ π s (b b' : Fin D → Bool), (∀ i, i < s → b i = b' i) → g π s b = g π s b')
    (hloc : ∀ (b b' : Fin D → Bool) h π (s : Fin D), b s ≠ g π s b →
        (∀ i, i < s → b i = g π i b) → (∀ i, i ≤ s → b' i = b i) → O b' h π = O b h π)
    (t : ℕ) :
    ∑ b, mm g O L b (t+1) ≤ ∑ b, mm g O L b t +
      2 * (Finset.univ.filter (fun b => run L (O b) t ≠ none)).card := by
  set a := fun j => (Finset.univ.filter
    (fun b : Fin D → Bool => j < mm g O L b (t+1) - mm g O L b t)).card with ha
  have hsplit : ∑ b, mm g O L b (t+1) =
      ∑ b, mm g O L b t + ∑ b, (mm g O L b (t+1) - mm g O L b t) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    have := mm_succ_ge g O L b t
    omega
  have hdelta : ∑ b, (mm g O L b (t+1) - mm g O L b t) = ∑ j ∈ Finset.range D, a j := by
    calc ∑ b, (mm g O L b (t+1) - mm g O L b t)
        = ∑ b, ((Finset.range D).filter (fun j => j < mm g O L b (t+1) - mm g O L b t)).card := by
          apply Finset.sum_congr rfl
          intro b _
          have hle := mm_le g O L b (t+1)
          have : (Finset.range D).filter (fun j => j < mm g O L b (t+1) - mm g O L b t)
              = Finset.range (mm g O L b (t+1) - mm g O L b t) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [this, Finset.card_range]
      _ = ∑ b, ∑ j ∈ Finset.range D,
            (if j < mm g O L b (t+1) - mm g O L b t then 1 else 0) := by
          simp only [Finset.card_filter]
      _ = ∑ j ∈ Finset.range D, ∑ b,
            (if j < mm g O L b (t+1) - mm g O L b t then 1 else 0) := Finset.sum_comm
      _ = ∑ j ∈ Finset.range D, a j := by simp only [ha, Finset.card_filter]
  have hgeo := geom a (fun j => halving g O L hg hloc t j) D
  have ha0 : a 0 ≤ (Finset.univ.filter (fun b => run L (O b) t ≠ none)).card := by
    apply Finset.card_le_card
    intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hb hn
    rw [mm_succ_of_none g O L b t hn] at hb
    omega
  rw [hsplit, hdelta]
  omega

theorem telescope
    (hg : ∀ π s (b b' : Fin D → Bool), (∀ i, i < s → b i = b' i) → g π s b = g π s b')
    (hloc : ∀ (b b' : Fin D → Bool) h π (s : Fin D), b s ≠ g π s b →
        (∀ i, i < s → b i = g π i b) → (∀ i, i ≤ s → b' i = b i) → O b' h π = O b h π) :
    ∀ T, ∑ b, mm g O L b T ≤
      2 * ∑ t ∈ Finset.range T, (Finset.univ.filter (fun b => run L (O b) t ≠ none)).card
  | 0 => by simp [mm]
  | T + 1 => by
    have := round_bound g O L hg hloc T
    have := telescope hg hloc T
    rw [Finset.sum_range_succ]
    omega

lemma lt_queries (O' : Oracle n) (t : ℕ) (h : run L O' t ≠ none) : (t : ℕ∞) < queries L O' := by
  unfold queries
  have : ((t+1 : ℕ) : ℕ∞) ≤ ⨅ (s : ℕ) (_ : run L O' s = none), (s : ℕ∞) := by
    refine le_iInf₂ fun s hs => ?_
    have : t + 1 ≤ s := by
      by_contra hc
      exact h (run_none_mono L O' (by omega) hs)
    exact_mod_cast this
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) this

lemma card_alive_le (O' : Oracle n) (T : ℕ) :
    ((((Finset.range T).filter (fun t => run L O' t ≠ none)).card : ℕ) : ℝ≥0∞) ≤
      ((queries L O' : ℕ∞) : ℝ≥0∞) := by
  have : ((((Finset.range T).filter (fun t => run L O' t ≠ none)).card : ℕ) : ℕ∞) ≤
      queries L O' := by
    cases hq : queries L O' using ENat.recTopCoe with
    | top => exact le_top
    | coe N =>
      have hsub : (Finset.range T).filter (fun t => run L O' t ≠ none) ⊆ Finset.range N := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        have := lt_queries L O' t ht.2
        rw [hq] at this
        simp only [Finset.mem_range]
        exact_mod_cast this
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      exact_mod_cast this
  rw [← ENat.toENNReal_coe]
  exact ENat.toENNReal_le.mpr this

lemma queries_top (O' : Oracle n) (h : ∀ t, run L O' t ≠ none) : queries L O' = ⊤ := by
  apply le_antisymm le_top
  exact le_iInf₂ fun s hs => absurd hs (h s)

end F7BitGame

open F7BitGame in
theorem solution {n D : ℕ} (g : Ranking n → Fin D → (Fin D → Bool) → Bool)
    (hg : ∀ π s (b b' : Fin D → Bool), (∀ i, i < s → b i = b' i) → g π s b = g π s b')
    (O : (Fin D → Bool) → Oracle n)
    (happ : ∀ b h π, O b h π = none → ∀ s, b s = g π s b)
    (hloc : ∀ (b b' : Fin D → Bool) h π (s : Fin D), b s ≠ g π s b →
        (∀ i, i < s → b i = g π i b) → (∀ i, i ≤ s → b' i = b i) → O b' h π = O b h π)
    (L : DetLearner n) :
    (2 ^ D * D : ℝ≥0∞) ≤ 2 * ∑ b, ((queries L (O b) : ℕ∞) : ℝ≥0∞) := by
  by_cases hall : ∀ b, ∃ t, run L (O b) t = none
  · classical
    let t1 : (Fin D → Bool) → ℕ := fun b => Nat.find (hall b)
    let T := Finset.univ.sup t1
    have hmT : ∀ b, mm g O L b T = D := by
      intro b
      have hspec : run L (O b) (t1 b) = none := Nat.find_spec (hall b)
      have hpos : t1 b ≠ 0 := by
        intro h0
        rw [h0] at hspec
        simp [run] at hspec
      obtain ⟨t0, ht0⟩ : ∃ t0, t1 b = t0 + 1 := ⟨t1 b - 1, by omega⟩
      have hmin : run L (O b) t0 ≠ none := Nat.find_min (hall b) (by
        have h' : Nat.find (hall b) = t0 + 1 := ht0
        omega)
      obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.mp hmin
      have happr := approve g O L happ b t0 h hh (by rw [← ht0]; exact hspec)
      have hle : t1 b ≤ T := Finset.le_sup (f := t1) (Finset.mem_univ b)
      have := mm_mono g O L b (show t0 + 1 ≤ T by omega)
      have := mm_le g O L b T
      omega
    have htel := telescope g O L hg hloc T
    have hswap : ∑ t ∈ Finset.range T, (Finset.univ.filter (fun b => run L (O b) t ≠ none)).card
        = ∑ b, ((Finset.range T).filter (fun t => run L (O b) t ≠ none)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap] at htel
    have hsumD : ∑ b, mm g O L b T = 2 ^ D * D := by
      simp only [hmT, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, smul_eq_mul]
    rw [hsumD] at htel
    calc (2 ^ D * D : ℝ≥0∞) = ((2 ^ D * D : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((2 * ∑ b, ((Finset.range T).filter (fun t => run L (O b) t ≠ none)).card : ℕ)
            : ℝ≥0∞) := by exact_mod_cast htel
      _ = 2 * ∑ b, ((((Finset.range T).filter (fun t => run L (O b) t ≠ none)).card : ℕ)
            : ℝ≥0∞) := by push_cast; ring
      _ ≤ 2 * ∑ b, ((queries L (O b) : ℕ∞) : ℝ≥0∞) := by
          gcongr with b
          exact card_alive_le L (O b) T
  · push Not at hall
    obtain ⟨b0, hb0⟩ := hall
    have hq : queries L (O b0) = ⊤ := queries_top L (O b0) hb0
    have : ((queries L (O b0) : ℕ∞) : ℝ≥0∞) ≤ ∑ b, ((queries L (O b) : ℕ∞) : ℝ≥0∞) :=
      Finset.single_le_sum (f := fun b => ((queries L (O b) : ℕ∞) : ℝ≥0∞))
        (fun _ _ => bot_le) (Finset.mem_univ b0)
    rw [hq] at this
    simp only [ENat.toENNReal_top, top_le_iff] at this
    rw [this, ENNReal.mul_top (by norm_num)]
    exact le_top
