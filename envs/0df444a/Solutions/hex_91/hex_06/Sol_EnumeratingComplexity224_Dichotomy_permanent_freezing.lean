-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.permanent_freezing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:59:18.085707+00:00
-- url     : https://prove2.me/submissions/dc8d7122-815f-4a01-b5db-29300af5013d

import Theorems.hex_60.hex_19.Thm_EnumeratingComplexity224_Dichotomy_stage_step
import Theorems.hex_e1.hex_44.Thm_EnumeratingComplexity224_Dichotomy_process_elementary

open EnumeratingComplexity224.Dichotomy

namespace EC224C

theorem step_printed (m : Machine) (p y : Word) (w : Tape) (s : Configuration) :
    s.printed ⊆ (machineStep m p y w s).printed := by
  unfold machineStep
  split
  · exact subset_rfl
  · rename_i instr _
    generalize (Nat.unpair instr).1 = tag
    rcases tag with _ | _ | _ | _ | _ | tag <;> simp [Finset.subset_insert]

theorem stageOutput_mono (m : Machine) (p y : Word) (w : Tape) :
    Monotone (stageOutput m p y w) := by
  apply monotone_nat_of_le_succ
  intro t
  exact step_printed m p y w _

theorem words_complete : ∀ (t : ℕ) (x : Word), x.length = t → x ∈ words t
  | 0, x, hx => by
    have : x = [] := List.eq_nil_of_length_eq_zero hx
    simp [words, this]
  | t + 1, x, hx => by
    have hne : x ≠ [] := by rintro rfl; simp at hx
    have hxe := (List.dropLast_append_getLast hne).symm
    simp only [words, List.mem_flatMap]
    refine ⟨x.dropLast, words_complete t _ (by simp [hx]), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    cases hb : x.getLast hne
    · rw [hb] at hxe; exact Or.inl hxe
    · rw [hb] at hxe; exact Or.inr hxe

theorem prefix_mem_words (w : Tape) (t : ℕ) : tapePrefix w t ∈ words t :=
  words_complete t _ (by simp [tapePrefix])

theorem cat_mem (m : Machine) (l t : ℕ) (q : Word) (hq : q.length ≤ l) :
    stageOutput m q [] (fun _ => false) t ∈ catPositions m l t := by
  unfold catPositions
  exact List.mem_map.2 ⟨q, List.mem_flatMap.2 ⟨q.length, List.mem_range.2 (by omega),
    words_complete _ _ rfl⟩, rfl⟩

def hitB (m p : Machine) (k l t : ℕ) (w : Tape) : Bool :=
  frozen (slowState m p k l t w) &&
    (catPositions m l (t + 1)).contains (position (slowState m p k l t w))

theorem sf_hit (m p : Machine) (k l t : ℕ) (w : Tape) (hc : hitB m p k l t w = true) :
    released (slowState m p k l (t + 1) w) = true ∧
    (collected (slowState m p k l (t + 1) w) = false →
      frozen (slowState m p k l (t + 1) w) = false) ∧
    (collected (slowState m p k l (t + 1) w) = true →
      frozen (slowState m p k l (t + 1) w) = true) := by
  have hs := (stage_step m p k l w).2 t
  dsimp only at hs
  unfold hitB at hc
  rw [if_pos hc] at hs
  rcases hs with hs | ⟨h1, h2, h3, _⟩
  · rw [hs]; simp [released, frozen, collected]
  · refine ⟨by rw [h3]; rfl, fun h => by rw [h1] at h; exact absurd h (by simp), fun _ => h2⟩

theorem sf_miss (m p : Machine) (k l t : ℕ) (w : Tape) (hc : ¬ hitB m p k l t w = true) :
    released (slowState m p k l (t + 1) w) = false ∧
    (collected (slowState m p k l (t + 1) w) = false →
      slowState m p k l (t + 1) w =
        (position (slowState m p k l t w), frozen (slowState m p k l t w), false, false)) ∧
    (collected (slowState m p k l (t + 1) w) = true →
      frozen (slowState m p k l t w) = false ∧ frozen (slowState m p k l (t + 1) w) = true) := by
  have hs := (stage_step m p k l w).2 t
  dsimp only at hs
  unfold hitB at hc
  rw [if_neg hc] at hs
  rcases hs with hs | ⟨h1, h2, h3, h4, _⟩
  · rw [hs]; simp [released, collected]
  · exact ⟨by rw [h3]; rfl, fun h => by rw [h1] at h; exact absurd h (by simp), fun _ => ⟨h4, h2⟩⟩

theorem ss0 (m p : Machine) (k l : ℕ) (w : Tape) :
    slowState m p k l 0 w = ((∅ : Finset ℕ), false, false, false) := (stage_step m p k l w).1

theorem frozen_stay (m p : Machine) (k l t : ℕ) (w : Tape)
    (hf : frozen (slowState m p k l t w) = true) (hc : ¬ hitB m p k l t w = true) :
    slowState m p k l (t + 1) w = (position (slowState m p k l t w), true, false, false) := by
  obtain ⟨_, h2, h3⟩ := sf_miss m p k l t w hc
  cases hcol : collected (slowState m p k l (t + 1) w)
  · rw [h2 hcol, hf]
  · have := (h3 hcol).1; rw [hf] at this; exact absurd this (by simp)

theorem frozen_has_coll (m p : Machine) (k l : ℕ) (w : Tape) : ∀ t : ℕ,
    frozen (slowState m p k l t w) = true →
    ∃ t0 ≤ t, 1 ≤ t0 ∧ collected (slowState m p k l t0 w) = true
  | 0, h => by rw [ss0] at h; exact absurd h (by simp [frozen])
  | t + 1, h => by
    cases hcol : collected (slowState m p k l (t + 1) w)
    · by_cases hc : hitB m p k l t w = true
      · have := (sf_hit m p k l t w hc).2.1 hcol; rw [h] at this; exact absurd this (by simp)
      · have h2 := (sf_miss m p k l t w hc).2.1 hcol
        rw [h2] at h
        obtain ⟨t0, ht0, h1, hc0⟩ := frozen_has_coll m p k l w t h
        exact ⟨t0, by omega, h1, hc0⟩
    · exact ⟨t + 1, le_rfl, by omega, hcol⟩

theorem free_stay (m p : Machine) (k l : ℕ) (w : Tape) (a : ℕ)
    (ha : frozen (slowState m p k l a w) = false)
    (hnc : ∀ t > a, collected (slowState m p k l t w) = false) :
    ∀ t ≥ a, frozen (slowState m p k l t w) = false := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ha
  | succ t ht ih =>
    have hcol := hnc (t + 1) (by omega)
    by_cases hc : hitB m p k l t w = true
    · exact (sf_hit m p k l t w hc).2.1 hcol
    · rw [(sf_miss m p k l t w hc).2.1 hcol]; exact ih

/-! table lemmas -/

theorem lookup_map (u : Word) (f : Word × SlowState → SlowState) :
    ∀ b : Table, u ∈ b.map Prod.fst → lookup u (b.map fun r => (r.1, f r)) = f (u, lookup u b)
  | [], h => by simp at h
  | (v, s) :: rest, h => by
    simp only [List.map_cons, lookup]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, if_false]
      simp only [List.map_cons, List.mem_cons, huv, false_or] at h
      exact lookup_map u f rest h

theorem lookup_coll_false (u : Word) : ∀ b : Table,
    (∀ r ∈ b, collected r.2 = false) → collected (lookup u b) = false
  | [], _ => rfl
  | (v, s) :: rest, h => by
    simp only [lookup]
    split
    · exact h (v, s) (by simp)
    · exact lookup_coll_false u rest (fun r hr => h r (by simp [hr]))

theorem scatter_coll (m p : Machine) (l t : ℕ) (old : Table) (u : Word) :
    collected (lookup u (scatterTable m p l t old)) = false := by
  apply lookup_coll_false
  intro r hr
  simp only [scatterTable, List.mem_map] at hr
  obtain ⟨v, _, rfl⟩ := hr
  dsimp only
  split <;> rfl

theorem scatter_keys (m p : Machine) (l t : ℕ) (old : Table) :
    (scatterTable m p l t old).map Prod.fst = words t := by
  simp [scatterTable, List.map_map, Function.comp_def]

theorem once_keys (p : Machine) (k t : ℕ) (b : Table) :
    (collectOnce p k t b).map Prod.fst = b.map Prod.fst := by
  rcases hfind : (candidates p t).find? (fun F => collectable p k t F b) with _ | F
  · simp only [collectOnce, hfind]
  · simp only [collectOnce, hfind]
    simp [List.map_map, Function.comp_def]

theorem loop_keys (p : Machine) (k t : ℕ) : ∀ (n : ℕ) (b : Table),
    (collectLoop p k t n b).map Prod.fst = b.map Prod.fst
  | 0, b => rfl
  | n + 1, b => by
    simp only [collectLoop]
    rw [loop_keys p k t n, once_keys]

theorem loop_succ' (p : Machine) (k t : ℕ) : ∀ (n : ℕ) (b : Table),
    collectLoop p k t (n + 1) b = collectOnce p k t (collectLoop p k t n b)
  | 0, b => rfl
  | n + 1, b => by
    show collectLoop p k t (n + 1) (collectOnce p k t b) = _
    rw [loop_succ' p k t n]
    rfl

theorem once_frozen (p : Machine) (k t : ℕ) (b : Table) (u : Word) (hu : u ∈ b.map Prod.fst)
    (hf : frozen (lookup u b) = true) : lookup u (collectOnce p k t b) = lookup u b := by
  rcases hfind : (candidates p t).find? (fun F => collectable p k t F b) with _ | F
  · simp only [collectOnce, hfind]
  · simp only [collectOnce, hfind]
    rw [lookup_map u (fun row => if eligible p t F row = true then
      (F, true, released row.2, true) else row.2) b hu]
    simp [eligible, hf]

theorem once_coll (p : Machine) (k t : ℕ) (b : Table) (u : Word) (hu : u ∈ b.map Prod.fst)
    (h0 : collected (lookup u b) = false)
    (h1 : collected (lookup u (collectOnce p k t b)) = true) :
    ∃ F, collectable p k t F b = true ∧ eligible p t F (u, lookup u b) = true ∧
      ∀ v ∈ b.map Prod.fst, eligible p t F (v, lookup v b) = true →
        position (lookup v (collectOnce p k t b)) = F ∧
        frozen (lookup v (collectOnce p k t b)) = true := by
  rcases hfind : (candidates p t).find? (fun F => collectable p k t F b) with _ | F
  · simp only [collectOnce, hfind] at h1; rw [h0] at h1; exact absurd h1 (by simp)
  · have hcF : collectable p k t F b = true := by
      have := List.find?_some hfind; simpa using this
    simp only [collectOnce, hfind] at h1 ⊢
    rw [lookup_map u (fun row => if eligible p t F row = true then
      (F, true, released row.2, true) else row.2) b hu] at h1
    refine ⟨F, hcF, ?_, ?_⟩
    · by_contra he
      rw [if_neg he, h0] at h1; exact absurd h1 (by simp)
    · intro v hv hev
      rw [lookup_map v (fun row => if eligible p t F row = true then
        (F, true, released row.2, true) else row.2) b hv]
      simp [hev, position, frozen]

theorem once_frozen_iter (p : Machine) (k t : ℕ) (u : Word) : ∀ (n : ℕ) (b : Table),
    u ∈ b.map Prod.fst → frozen (lookup u b) = true → lookup u (collectLoop p k t n b) = lookup u b
  | 0, b, _, _ => rfl
  | n + 1, b, hu, hf => by
    simp only [collectLoop]
    have h1 := once_frozen p k t b u hu hf
    rw [once_frozen_iter p k t u n (collectOnce p k t b) (by rw [once_keys]; exact hu)
      (by rw [h1]; exact hf), h1]

theorem loop_coll (p : Machine) (k t : ℕ) (u : Word) : ∀ (n : ℕ) (b : Table),
    u ∈ b.map Prod.fst → collected (lookup u b) = false →
    collected (lookup u (collectLoop p k t n b)) = true →
    ∃ j F, collectable p k t F (collectLoop p k t j b) = true ∧
      eligible p t F (u, lookup u (collectLoop p k t j b)) = true ∧
      ∀ v ∈ b.map Prod.fst, eligible p t F (v, lookup v (collectLoop p k t j b)) = true →
        position (lookup v (collectLoop p k t n b)) = F ∧
        frozen (lookup v (collectLoop p k t n b)) = true
  | 0, b, _, h0, h1 => by simp only [collectLoop] at h1; rw [h0] at h1; exact absurd h1 (by simp)
  | n + 1, b, hu, h0, h1 => by
    have hkeys := loop_keys p k t n b
    rw [loop_succ'] at h1 ⊢
    by_cases hc : collected (lookup u (collectLoop p k t n b)) = true
    · obtain ⟨j, F, hcF, he, hall⟩ := loop_coll p k t u n b hu h0 hc
      refine ⟨j, F, hcF, he, fun v hv hev => ?_⟩
      obtain ⟨hp1, hp2⟩ := hall v hv hev
      have hv' : v ∈ (collectLoop p k t n b).map Prod.fst := by rw [hkeys]; exact hv
      rw [once_frozen p k t _ v hv' hp2]
      exact ⟨hp1, hp2⟩
    · have hu' : u ∈ (collectLoop p k t n b).map Prod.fst := by rw [hkeys]; exact hu
      obtain ⟨F, hcF, he, hall⟩ := once_coll p k t _ u hu' (by simpa using hc) h1
      refine ⟨n, F, hcF, he, fun v hv hev => hall v (by rw [hkeys]; exact hv) hev⟩

end EC224C

open EC224C in
theorem solution (m p : Machine)
    (hm : OptimalDeterministic m) (hp : OptimalRandom p)
    (k l : ℕ) (S : Set ℕ) (hS : S.Infinite)
    (hR : ENNReal.ofReal (dyadic k) ≤ probability p S [])
    (hB : ∃ w : Tape, enumerated p [] [] w = S ∧ caseB m p k l w) :
    ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ S ∧ (l : ℕ∞) < complexity m (↑F : Set ℕ) ∧
      ENNReal.ofReal (dyadic (k + 2)) ≤ slowProbability m p k l (↑F : Set ℕ) := by
  classical
  obtain ⟨w0, hw0, T, hT⟩ := hB
  have hpe := process_elementary m p
  have hmono : ∀ w, Monotone (fun t => position (slowState m p k l t w)) :=
    fun w => hpe.2.1 k l w
  have hncT : ∀ t > T, collected (slowState m p k l t w0) = false := by
    intro t ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hf := (hT t' (by omega)).1
    have hc : ¬ hitB m p k l t' w0 = true := fun hc => by
      have := (sf_hit m p k l t' w0 hc).1
      rw [(hT (t' + 1) (by omega)).2] at this; exact absurd this (by simp)
    rw [frozen_stay m p k l t' w0 hf hc]; rfl
  obtain ⟨t1, ht1T, -, ht1c⟩ := frozen_has_coll m p k l w0 T (hT T le_rfl).1
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = Nat.findGreatest
      (fun t => collected (slowState m p k l t w0) = true) T := ⟨_, rfl⟩
  have ht0c : collected (slowState m p k l t0 w0) = true := by
    rw [ht0]; exact Nat.findGreatest_spec (P := fun t => collected (slowState m p k l t w0) = true) ht1T ht1c
  have hnc : ∀ t > t0, collected (slowState m p k l t w0) = false := by
    intro t ht
    by_cases htT : t ≤ T
    · have := Nat.findGreatest_is_greatest (P := fun t => collected (slowState m p k l t w0) = true)
        (by rw [← ht0]; exact ht) htT
      simpa using this
    · exact hncT t (by omega)
  have ht0pos : 1 ≤ t0 := by
    by_contra h
    have h0 : t0 = 0 := by omega
    rw [h0, ss0] at ht0c; exact absurd ht0c (by simp [collected])
  obtain ⟨t', rfl⟩ : ∃ t', t0 = t' + 1 := ⟨t0 - 1, by omega⟩
  clear ht0
  have hf0 : frozen (slowState m p k l (t' + 1) w0) = true := by
    by_cases hc : hitB m p k l t' w0 = true
    · exact (sf_hit m p k l t' w0 hc).2.2 ht0c
    · exact ((sf_miss m p k l t' w0 hc).2.2 ht0c).2
  have hnr : ∀ t > t' + 1, released (slowState m p k l t w0) = false := by
    intro t1 ht1
    cases hr : released (slowState m p k l t1 w0)
    · rfl
    · exfalso
      obtain ⟨t2, rfl⟩ : ∃ t2, t1 = t2 + 1 := ⟨t1 - 1, by omega⟩
      have hc : hitB m p k l t2 w0 = true := by
        by_contra hc
        rw [(sf_miss m p k l t2 w0 hc).1] at hr; exact absurd hr (by simp)
      have hfr := (sf_hit m p k l t2 w0 hc).2.1 (hnc _ ht1)
      have := free_stay m p k l w0 (t2 + 1) hfr (fun t ht => hnc t (by omega))
        (max (t2 + 1) T) (le_max_left _ _)
      rw [(hT _ (le_max_right _ _)).1] at this; exact absurd this (by simp)
  obtain ⟨F, hFdef⟩ : ∃ F, F = position (slowState m p k l (t' + 1) w0) := ⟨_, rfl⟩
  have hconst : ∀ t ≥ t' + 1, frozen (slowState m p k l t w0) = true ∧
      position (slowState m p k l t w0) = F := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨hf0, hFdef.symm⟩
    | succ t ht ih =>
      have hc : ¬ hitB m p k l t w0 = true := fun hc => by
        have := (sf_hit m p k l t w0 hc).1
        rw [hnr (t + 1) (by omega)] at this; exact absurd this (by simp)
      rw [frozen_stay m p k l t w0 ih.1 hc]; exact ⟨rfl, ih.2⟩
  have hFS : (↑F : Set ℕ) ⊆ S := fun n hn => by
    rw [← hw0]
    exact ⟨t' + 1, hpe.1 k l (t' + 1) w0 (by rw [← hFdef]; exact hn)⟩
  -- D(F) > l
  have hD : (l : ℕ∞) < complexity m (↑F : Set ℕ) := by
    by_contra hle
    push Not at hle
    have hlt : complexity m (↑F : Set ℕ) < ((l + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self l)
    unfold complexity at hlt
    rw [sInf_lt_iff] at hlt
    obtain ⟨n, ⟨q, hq, rfl⟩, hn⟩ := hlt
    have hql : q.length ≤ l := by
      have : q.length < l + 1 := by exact_mod_cast hn
      omega
    have hCmono := stageOutput_mono m q [] (fun _ => false)
    have hCF : ∀ t, stageOutput m q [] (fun _ => false) t ⊆ F := fun t n hn => by
      have : n ∈ deterministicOutput m q := ⟨t, hn⟩
      rw [hq] at this; exact this
    have hex : ∀ n ∈ F, ∃ t, n ∈ stageOutput m q [] (fun _ => false) t := fun n hn => by
      have : n ∈ deterministicOutput m q := by rw [hq]; exact hn
      exact this
    choose! tf htf using hex
    have hconv : ∀ t ≥ F.sup tf, stageOutput m q [] (fun _ => false) t = F := fun t ht =>
      Finset.Subset.antisymm (hCF t)
        (fun n hn => hCmono (le_trans (Finset.le_sup hn) ht) (htf n hn))
    have hc : hitB m p k l (max (t' + 1) (F.sup tf)) w0 = true := by
      have h1 := hconst (max (t' + 1) (F.sup tf)) (le_max_left _ _)
      simp only [hitB, Bool.and_eq_true, List.contains_iff_mem]
      refine ⟨h1.1, ?_⟩
      have hcm := cat_mem m l (max (t' + 1) (F.sup tf) + 1) q hql
      rw [hconv _ (by omega)] at hcm
      rw [h1.2]; exact hcm
    have := (sf_hit m p k l _ w0 hc).1
    rw [hnr _ (by omega)] at this; exact absurd this (by simp)
  -- the batch
  have hhist : ∀ w, slowState m p k l (t' + 1) w = lookup (tapePrefix w (t' + 1))
      (collectLoop p k (t' + 1) (2 ^ (k + 2))
        (scatterTable m p l (t' + 1) (history m p k l t'))) := fun w => rfl
  have hkeys : ∀ w, tapePrefix w (t' + 1) ∈
      (scatterTable m p l (t' + 1) (history m p k l t')).map Prod.fst := fun w => by
    rw [scatter_keys]; exact prefix_mem_words _ _
  obtain ⟨j, F', hcoll, helig0, hbatch⟩ := loop_coll p k (t' + 1) (tapePrefix w0 (t' + 1))
    (2 ^ (k + 2)) _ (hkeys w0) (scatter_coll _ _ _ _ _ _) (by rw [← hhist w0]; exact ht0c)
  have hF' : F' = F := by
    have := (hbatch _ (hkeys w0) helig0).1
    rw [← hhist w0] at this
    rw [hFdef, this]
  subst hF'
  have hWsub : {w | eligible p (t' + 1) F' (tapePrefix w (t' + 1), lookup (tapePrefix w (t' + 1))
      (collectLoop p k (t' + 1) j (scatterTable m p l (t' + 1) (history m p k l t')))) = true} ⊆
      {w | slowOutput m p k l w = ↑F'} := by
    intro w hw
    obtain ⟨hpos, hfr⟩ := hbatch _ (hkeys w) hw
    rw [← hhist w] at hpos hfr
    have hc2 : ∀ t ≥ t' + 1, frozen (slowState m p k l t w) = true ∧
        position (slowState m p k l t w) = F' := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact ⟨hfr, hpos⟩
      | succ t ht ih =>
        have hc : ¬ hitB m p k l t w = true := fun hc => by
          have hc0 : hitB m p k l t w0 = true := by
            simp only [hitB, Bool.and_eq_true, List.contains_iff_mem] at hc ⊢
            rw [(hconst t ht).2]
            rw [ih.2] at hc
            exact ⟨(hconst t ht).1, hc.2⟩
          have := (sf_hit m p k l t w0 hc0).1
          rw [hnr (t + 1) (by omega)] at this; exact absurd this (by simp)
        rw [frozen_stay m p k l t w ih.1 hc]; exact ⟨rfl, ih.2⟩
    show slowOutput m p k l w = ↑F'
    ext n
    simp only [slowOutput, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨t, ht⟩
      have := hmono w (le_max_left t (t' + 1)) ht
      dsimp only at this
      rwa [(hc2 _ (le_max_right _ _)).2] at this
    · intro hn
      exact ⟨t' + 1, by rw [hpos]; exact hn⟩
  have hmeas := hpe.2.2.1 k l (t' + 1) j F' (by omega)
  dsimp only at hmeas
  simp only [Nat.add_sub_cancel] at hmeas
  have hbc := of_decide_eq_true hcoll
  refine ⟨F', hFS, hD, ?_⟩
  calc ENNReal.ofReal (dyadic (k + 2))
      ≤ ENNReal.ofReal ((batchCount p (t' + 1) F' (collectLoop p k (t' + 1) j
          (scatterTable m p l (t' + 1) (history m p k l t'))) : ℝ) / (2 : ℝ) ^ (t' + 1)) := by
        apply ENNReal.ofReal_le_ofReal
        unfold dyadic
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (2 : ℝ) ^ (t' + 1) ≤ 2 ^ (k + 2) * (batchCount p (t' + 1) F' (collectLoop p k
            (t' + 1) j (scatterTable m p l (t' + 1) (history m p k l t'))) : ℝ) := by
          exact_mod_cast hbc
        linarith
    _ = tapeMeasure _ := hmeas.symm
    _ ≤ slowProbability m p k l (↑F' : Set ℕ) := MeasureTheory.measure_mono hWsub
