-- Prove2me | solution 1 for KeySchedules.Iterative.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:30:08.92899+00:00
-- url     : https://prove2.me/submissions/91c149e9-0e83-45af-ba44-006c3eea0d4c

import Mathlib
import Definitions.hex_00.hex_bc.Def_KeySchedules_Iterative_Schedule

open KeySchedules.Iterative

/-- NF: distinct inputs and distinct outputs. -/
def ksNF {S : Type} (L : List (S × S)) : Prop := (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup

def ksSat {S : Type} (L : List (S × S)) (ψ : Equiv.Perm S) : Prop := ∀ c ∈ L, ψ c.1 = c.2

lemma ksNF_append {S : Type} {L : List (S × S)} {c : S × S} (h : ksNF (L ++ [c])) :
    ksNF L ∧ c.1 ∉ L.map Prod.fst ∧ c.2 ∉ L.map Prod.snd := by
  obtain ⟨h1, h2⟩ := h
  simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append,
    List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
    List.mem_singleton, true_and] at h1 h2
  refine ⟨⟨h1.1, h2.1⟩, ?_, ?_⟩
  · intro hm; exact h1.2 _ hm _ rfl rfl
  · intro hm; exact h2.2 _ hm _ rfl rfl

lemma ks_step_keep {S : Type} [DecidableEq S] (L : List (S × S)) (ψ : Equiv.Perm S) (p q : S)
    (hpq : ψ p = q) (hp : p ∉ L.map Prod.fst) (hq : q ∉ L.map Prod.snd) :
    L.foldl exchangeStep ψ p = q := by
  induction L generalizing ψ with
  | nil => simpa using hpq
  | cons e L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hp hq
    simp only [List.foldl_cons]
    apply ih _ _ hp.2 hq.2
    simp only [exchangeStep, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hp.1]
    · exact hpq
    · intro h; apply hq.1; rw [← hpq, h]; simp

lemma ks_fold_sat {S : Type} [DecidableEq S] (L : List (S × S)) (hL : ksNF L)
    (φ : Equiv.Perm S) : ksSat L (L.foldl exchangeStep φ) := by
  induction L generalizing φ with
  | nil => intro c hc; simp at hc
  | cons d L ih =>
    obtain ⟨h1, h2⟩ := hL
    simp only [List.map_cons, List.nodup_cons] at h1 h2
    intro c hc
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · apply ks_step_keep _ _ _ _ _ h1.1 h2.1
      simp [exchangeStep]
    · exact ih ⟨h1.2, h2.2⟩ _ c hc

lemma ks_fold_prod {S : Type} [DecidableEq S] (L : List (S × S)) (φ : Equiv.Perm S) :
    ∃ l : List (S × S), l.length ≤ L.length ∧
      L.foldl exchangeStep φ = φ * (l.map (fun c => Equiv.swap c.1 c.2)).prod := by
  induction L generalizing φ with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons d L ih =>
    obtain ⟨l, hl, he⟩ := ih (exchangeStep φ d)
    refine ⟨(d.1, φ.symm d.2) :: l, by simp; omega, ?_⟩
    rw [List.foldl_cons, he]
    simp only [exchangeStep, List.map_cons, List.prod_cons, mul_assoc]

open Classical in
lemma ks_fold_count {S : Type} [Fintype S] [DecidableEq S] (L : List (S × S)) (hL : ksNF L)
    (ψ : Equiv.Perm S) (hψ : ksSat L ψ) :
    (Finset.univ.filter (fun φ : Equiv.Perm S => L.foldl exchangeStep φ = ψ)).card
      = (Fintype.card S).descFactorial L.length := by
  induction L using List.reverseRecOn generalizing ψ with
  | nil =>
    rw [List.length_nil, Nat.descFactorial_zero, Finset.card_eq_one]
    exact ⟨ψ, by ext φ; exact Finset.mem_filter.trans (by simp)⟩
  | append_singleton L c ih =>
    obtain ⟨hL', hc1, hc2⟩ := ksNF_append hL
    have hψL : ksSat L ψ := fun e he => hψ e (List.mem_append_left _ he)
    have hψc : ψ c.1 = c.2 := hψ c (by simp)
    let X : Finset S := Finset.univ.filter (fun x => x ∉ L.map Prod.fst)
    let g : S → Equiv.Perm S := fun x => ψ * Equiv.swap c.1 x
    have hg : Function.Injective g := by
      intro x y hxy
      have := congrArg (fun f => f (c.1)) (mul_left_cancel hxy)
      simpa using this
    -- T = image
    have hT : ∀ ψ' : Equiv.Perm S, (ksSat L ψ' ∧ exchangeStep ψ' c = ψ) ↔ ∃ x ∈ X, g x = ψ' := by
      intro ψ'
      constructor
      · rintro ⟨hs, he⟩
        refine ⟨ψ'.symm c.2, ?_, ?_⟩
        · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hm
          obtain ⟨e, he', hex⟩ := List.mem_map.mp hm
          apply hc2
          have := hs e he'
          rw [hex] at this
          simp at this
          exact List.mem_map.mpr ⟨e, he', this.symm⟩
        · simp only [g, ← he, exchangeStep, mul_assoc, Equiv.swap_mul_self, mul_one]
      · rintro ⟨x, hx, rfl⟩
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hgx : g x x = c.2 := by simp [g, hψc]
        refine ⟨?_, ?_⟩
        · intro e he
          have h1 : e.1 ≠ c.1 := fun h => hc1 (h ▸ List.mem_map_of_mem he)
          have h2 : e.1 ≠ x := fun h => hx (h ▸ List.mem_map_of_mem he)
          simp only [g, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact hψL e he
        · have : (g x).symm c.2 = x := by rw [← hgx]; simp
          simp only [exchangeStep, this, g, mul_assoc, Equiv.swap_mul_self, mul_one]
    have hXcard : X.card = Fintype.card S - L.length := by
      have : X = (L.map Prod.fst).toFinsetᶜ := by ext; simp [X]
      rw [this, Finset.card_compl, List.toFinset_card_of_nodup hL'.1, List.length_map]
    -- decomposition
    have hdecomp : Finset.univ.filter (fun φ : Equiv.Perm S => (L ++ [c]).foldl exchangeStep φ = ψ)
        = X.biUnion (fun x => Finset.univ.filter (fun φ => L.foldl exchangeStep φ = g x)) := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · intro h
        obtain ⟨x, hx, hgx⟩ := (hT _).mp ⟨ks_fold_sat L hL' φ, h⟩
        exact ⟨x, hx, hgx.symm⟩
      · rintro ⟨x, hx, h⟩
        have := ((hT (g x)).mpr ⟨x, hx, rfl⟩).2
        rw [h]; exact this
    rw [hdecomp, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun x hx => ih hL' (g x) ((hT (g x)).mpr ⟨x, hx, rfl⟩).1)]
      rw [Finset.sum_const, hXcard, smul_eq_mul, List.length_append, List.length_singleton,
        Nat.descFactorial_succ]
    · intro x _ y _ hxy
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro φ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hxy (hg (h1.2.symm.trans h2.2))

lemma ks_lip {S G : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (r : ℕ) (Out : S → G)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (φ : Equiv.Perm S) (a x : S) :
    |avgX Out h (φ * Equiv.swap a x) - avgX Out h φ| ≤ 2 * (r : ℝ) / (Fintype.card S : ℝ) := by
  classical
  set σ := Equiv.swap a x
  let B : Finset S := (Finset.univ : Finset (Fin r × Bool)).image
    (fun p => (φ ^ p.1.val).symm (if p.2 then a else x))
  have hB : B.card ≤ 2 * r := by
    refine Finset.card_image_le.trans ?_
    simp [Finset.card_univ, mul_comm]
  have hgood : ∀ s ∉ B, KS Out r (φ * σ) s = KS Out r φ s := by
    intro s hs
    have hk : ∀ k, k ≤ r → ((φ * σ) ^ k) s = (φ ^ k) s := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega),
          Equiv.Perm.mul_apply]
        congr 1
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; apply hs
          simp only [B, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨(⟨k, by omega⟩, true), by simp [← h]⟩
        · intro h; apply hs
          simp only [B, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨(⟨k, by omega⟩, false), by simp [← h]⟩
    funext i
    simp only [KS, statePath]
    rw [hk _ (by omega)]
  have hn : (0:ℝ) < Fintype.card S := by simp [Fintype.card_pos]
  unfold avgX
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn)]
  rw [inv_mul_le_iff₀ hn]
  have hterm : ∀ s, |h (KS Out r (φ * σ) s) - h (KS Out r φ s)| ≤ if s ∈ B then 1 else 0 := by
    intro s
    split_ifs with hs
    · have := h0 (KS Out r (φ * σ) s); have := h1 (KS Out r (φ * σ) s)
      have := h0 (KS Out r φ s); have := h1 (KS Out r φ s)
      rw [abs_le]; constructor <;> linarith
    · rw [hgood s hs]; simp
  calc |∑ s, (h (KS Out r (φ * σ) s) - h (KS Out r φ s))|
      ≤ ∑ s, |h (KS Out r (φ * σ) s) - h (KS Out r φ s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, (if s ∈ B then (1:ℝ) else 0) := Finset.sum_le_sum (fun s _ => hterm s)
    _ = B.card := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]; simp
    _ ≤ 2 * r := by exact_mod_cast hB
    _ = Fintype.card S * (2 * r / Fintype.card S) := by field_simp

lemma ks_lip_list {S G : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (r : ℕ) (Out : S → G)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (l : List (S × S)) (φ : Equiv.Perm S) :
    |avgX Out h (φ * (l.map (fun c => Equiv.swap c.1 c.2)).prod) - avgX Out h φ|
      ≤ l.length * (2 * (r : ℝ) / (Fintype.card S : ℝ)) := by
  induction l generalizing φ with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ← mul_assoc]
    have h1' := ih (φ * Equiv.swap c.1 c.2)
    have h2' := ks_lip r Out h h0 h1 φ c.1 c.2
    have := abs_sub_le (avgX Out h (φ * Equiv.swap c.1 c.2 *
      (l.map (fun c => Equiv.swap c.1 c.2)).prod)) (avgX Out h (φ * Equiv.swap c.1 c.2))
      (avgX Out h φ)
    push_cast
    linarith

lemma ks_path_of {S : Type} (r : ℕ) (s : S) (z : Fin r → S) (φ : Equiv.Perm S)
    (hφ : ∀ i, φ (pathInputs s z i) = z i) : statePath φ r s = z := by
  funext i
  obtain ⟨k, hk⟩ := i
  simp only [statePath]
  induction k with
  | zero =>
    have := hφ ⟨0, hk⟩
    simpa [pathInputs] using this
  | succ k ih =>
    have h1 := ih (by omega)
    have := hφ ⟨k+1, hk⟩
    simp only [pathInputs] at this
    rw [pow_succ', Equiv.Perm.mul_apply, h1]
    simpa using this

lemma ks_inputs_of_path {S : Type} (r : ℕ) (s : S) (z : Fin r → S) (φ : Equiv.Perm S)
    (hp : statePath φ r s = z) (i : Fin r) : φ (pathInputs s z i) = z i := by
  subst hp
  obtain ⟨k, hk⟩ := i
  simp only [pathInputs, statePath]
  split_ifs with h0
  · subst h0; simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ' φ (j+1)]; rfl

lemma ks_mem_constraints {S : Type} [DecidableEq S] (r : ℕ) (s : S) (z : Fin r → S)
    (c : S × S) : c ∈ constraints s z ↔ ∃ i, (pathInputs s z i, z i) = c := by
  simp [constraints, List.mem_dedup]

theorem ks_step2 {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (s : S) (z : Fin r → S) (hpos : ∃ φ : Equiv.Perm S, statePath φ r s = z) :
    (∀ φ : Equiv.Perm S, statePath φ r s = z ↔ ∀ c ∈ constraints s z, φ c.1 = c.2) ∧
    (constraints s z).length ≤ r ∧
    ((constraints s z).map Prod.fst).Nodup ∧
    ((constraints s z).map Prod.snd).Nodup ∧
    (∀ φ : Equiv.Perm S, statePath (exchange s z φ) r s = z) ∧
    (∀ ψ : Equiv.Perm S, statePath ψ r s = z →
      ({φ : Equiv.Perm S | exchange s z φ = ψ}.ncard : ℝ) / (Fintype.card (Equiv.Perm S) : ℝ)
        = 1 / ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ)) ∧
    (∀ φ : Equiv.Perm S, ∃ l : List (S × S), l.length ≤ (constraints s z).length ∧
      exchange s z φ = φ * (l.map (fun c => Equiv.swap c.1 c.2)).prod) ∧
    (∀ (φ : Equiv.Perm S) (a x : S),
      |avgX Out h (φ * Equiv.swap a x) - avgX Out h φ| ≤ 2 * (r : ℝ) / (Fintype.card S : ℝ)) ∧
    (∀ φ : Equiv.Perm S,
      |avgX Out h (exchange s z φ) - avgX Out h φ|
        ≤ 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ)) := by
  classical
  set L := constraints s z with hLdef
  have hiff : ∀ φ : Equiv.Perm S, statePath φ r s = z ↔ ∀ c ∈ L, φ c.1 = c.2 := by
    intro φ
    constructor
    · intro hp c hc
      obtain ⟨i, rfl⟩ := (ks_mem_constraints r s z c).mp hc
      exact ks_inputs_of_path r s z φ hp i
    · intro hc
      apply ks_path_of
      intro i
      exact hc _ ((ks_mem_constraints r s z _).mpr ⟨i, rfl⟩)
  have hlen : L.length ≤ r := by
    have := (List.dedup_sublist ((List.finRange r).map
      (fun i => (pathInputs s z i, z i)))).length_le
    simpa [L, constraints] using this
  obtain ⟨φs, hφs⟩ := hpos
  have hsat := (hiff φs).mp hφs
  have hnd : L.Nodup := List.nodup_dedup _
  have hfst : (L.map Prod.fst).Nodup := by
    refine List.Nodup.map_on (fun c hc d hd he => ?_) hnd
    have h1 := hsat c hc; have h2 := hsat d hd
    exact Prod.ext he (by rw [← h1, ← h2, he])
  have hsnd : (L.map Prod.snd).Nodup := by
    refine List.Nodup.map_on (fun c hc d hd he => ?_) hnd
    have h1 := hsat c hc; have h2 := hsat d hd
    have : c.1 = d.1 := φs.injective (by rw [h1, h2, he])
    exact Prod.ext this he
  have hNF : ksNF L := ⟨hfst, hsnd⟩
  have hex : ∀ φ, statePath (exchange s z φ) r s = z := by
    intro φ
    exact (hiff _).mpr (ks_fold_sat L hNF φ)
  have hlip := ks_lip r Out h h0 h1
  refine ⟨hiff, hlen, hfst, hsnd, hex, ?_, fun φ => ks_fold_prod L φ, hlip, ?_⟩
  · intro ψ hψ
    have hcount : ({φ : Equiv.Perm S | exchange s z φ = ψ}.ncard : ℝ)
        = (Fintype.card S).descFactorial L.length := by
      have e1 : {φ : Equiv.Perm S | exchange s z φ = ψ}
          = ↑(Finset.univ.filter (fun φ : Equiv.Perm S => L.foldl exchangeStep φ = ψ)) := by
        ext; simp [exchange, L]
      rw [e1, Set.ncard_coe_finset]
      exact_mod_cast ks_fold_count L hNF ψ ((hiff ψ).mp hψ)
    set E := Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)
    have hE : ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) = E.card := by
      rw [← Set.ncard_coe_finset E]; congr 2; ext; simp [E]
    have htot : Fintype.card (Equiv.Perm S) = E.card * (Fintype.card S).descFactorial L.length := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm S)))
        (t := E) (f := fun φ => L.foldl exchangeStep φ) (by
          intro φ _
          have := hex φ
          simp only [E, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
          exact this)
      rw [Finset.card_univ] at this
      rw [this]
      rw [Finset.sum_congr rfl (g := fun _ => (Fintype.card S).descFactorial L.length)]
      · rw [Finset.sum_const, smul_eq_mul]
      · intro ψ' hψ'
        have hψ'' : statePath ψ' r s = z := by simpa [E] using hψ'
        exact ks_fold_count L hNF ψ' ((hiff ψ').mp hψ'')
    have hEpos : (0:ℝ) < E.card := by
      have : φs ∈ E := by simp [E, hφs]
      exact_mod_cast Finset.card_pos.mpr ⟨φs, this⟩
    rw [hcount, hE, htot]
    push_cast
    have hd : (0:ℝ) < (Fintype.card S).descFactorial L.length := by
      have : 0 < Fintype.card (Equiv.Perm S) := Fintype.card_pos
      rw [htot] at this
      exact_mod_cast Nat.pos_of_mul_pos_left this
    field_simp
  · intro φ
    obtain ⟨l, hl, he⟩ := ks_fold_prod L φ
    have := ks_lip_list r Out h h0 h1 l φ
    have hfold : exchange s z φ = L.foldl exchangeStep φ := rfl
    rw [hfold, he]
    refine this.trans ?_
    have hn : (0:ℝ) < Fintype.card S := by simp [Fintype.card_pos]
    have hl' : (l.length : ℝ) ≤ r := by exact_mod_cast hl.trans hlen
    have : (0:ℝ) ≤ 2 * r / Fintype.card S := by positivity
    calc (l.length : ℝ) * (2 * r / Fintype.card S) ≤ r * (2 * r / Fintype.card S) :=
          mul_le_mul_of_nonneg_right hl' this
      _ = 2 * (r : ℝ) ^ 2 / Fintype.card S := by ring

theorem ks_cond {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S]
    [DecidableEq S] [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (s : S) (z : Fin r → S) (hpos : ∃ φ : Equiv.Perm S, statePath φ r s = z)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    condMgf Out h s z θ
      ≤ Real.exp (2 * (r : ℝ) ^ 2 * θ / (Fintype.card S : ℝ)) * mgfF Out h θ := by
  classical
  obtain ⟨_, _, _, _, hex, hunif, _, _, hlip⟩ := ks_step2 r hr Out hOut h h0 h1 s z hpos
  set N : ℝ := (Fintype.card (Equiv.Perm S) : ℝ)
  have hN : 0 < N := by simp [N, Fintype.card_pos]
  set E := Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)
  have hEset : {φ : Equiv.Perm S | statePath φ r s = z} = ↑E := by ext; simp [E]
  have hEpos : (0:ℝ) < E.card := by
    obtain ⟨φs, hφs⟩ := hpos
    exact_mod_cast Finset.card_pos.mpr ⟨φs, by simp [E, hφs]⟩
  set f : Equiv.Perm S → ℝ := fun φ => Real.exp (θ * avgX Out h φ)
  have hcnt : ∀ ψ ∈ E, ((Finset.univ.filter (fun φ => exchange s z φ = ψ)).card : ℝ)
      = N / E.card := by
    intro ψ hψ
    have hψ' : statePath ψ r s = z := by simpa [E] using hψ
    have := hunif ψ hψ'
    rw [hEset, Set.ncard_coe_finset] at this
    have e1 : {φ : Equiv.Perm S | exchange s z φ = ψ}
        = ↑(Finset.univ.filter (fun φ : Equiv.Perm S => exchange s z φ = ψ)) := by
      ext; simp
    rw [e1, Set.ncard_coe_finset] at this
    rw [div_eq_div_iff hN.ne' hEpos.ne'] at this
    field_simp
    linarith
  have hsum : ∑ φ, f (exchange s z φ) = N / E.card * ∑ ψ ∈ E, f ψ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := E)
      (g := fun φ => exchange s z φ) (by intro φ _; simp [E, hex φ])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ψ hψ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => f ψ)]
    · rw [Finset.sum_const, nsmul_eq_mul, hcnt ψ hψ]
    · intro φ hφ; simp only [Finset.mem_filter] at hφ; rw [hφ.2]
  have hcond : condMgf Out h s z θ = N⁻¹ * ∑ φ, f (exchange s z φ) := by
    unfold condMgf
    rw [hEset, finsum_mem_coe_finset, Set.ncard_coe_finset, hsum]
    field_simp
    rfl
  rw [hcond, mgfF, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun φ _ => ?_)
  rw [← mul_assoc, mul_comm _ N⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
  simp only [f]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := hlip φ
  have hle : avgX Out h (exchange s z φ) ≤ avgX Out h φ + 2 * (r:ℝ) ^ 2 / Fintype.card S := by
    have := (abs_le.mp this).2; linarith
  have := mul_le_mul_of_nonneg_left hle hθ
  have e : θ * (2 * (r:ℝ) ^ 2 / Fintype.card S) = 2 * (r:ℝ) ^ 2 * θ / Fintype.card S := by ring
  linarith

lemma ks_F_deriv {S G : Type} [Fintype S] [DecidableEq S] {r : ℕ} (Out : S → G)
    (h : (Fin r → G) → ℝ) (t : ℝ) :
    HasDerivAt (mgfF Out h)
      ((Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (t * avgX Out h φ)) t := by
  have : mgfF Out h = fun θ => (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
      ∑ φ : Equiv.Perm S, Real.exp (θ * avgX Out h φ) := rfl
  rw [this]
  apply HasDerivAt.const_mul
  have := HasDerivAt.fun_sum (u := Finset.univ) (x := t)
    (A := fun φ θ => Real.exp (θ * avgX Out h φ))
    (A' := fun φ => avgX Out h φ * Real.exp (t * avgX Out h φ)) (by
      intro φ _
      have := ((hasDerivAt_id t).mul_const (avgX Out h φ)).exp
      simpa [mul_comm] using this)
  exact this

lemma ks_F_pos {S G : Type} [Fintype S] [DecidableEq S] {r : ℕ} (Out : S → G)
    (h : (Fin r → G) → ℝ) (t : ℝ) : 0 < mgfF Out h t := by
  unfold mgfF
  apply mul_pos
  · simp [Fintype.card_pos]
  · exact Finset.sum_pos (fun φ _ => Real.exp_pos _) Finset.univ_nonempty

lemma ks_finsum_R {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} (s : S) (F : (Fin r → S) → ℝ) :
    ∑ᶠ z ∈ {z : Fin r → S | ∃ φ : Equiv.Perm S, statePath φ r s = z}, F z
      = ∑ z ∈ Finset.univ.filter (fun z : Fin r → S => ∃ φ : Equiv.Perm S, statePath φ r s = z),
          F z := by
  rw [← finsum_mem_coe_finset]; congr 1; ext z; simp

lemma ks_ident {S G : Type} [Fintype S] [DecidableEq S] [Nonempty S] {r : ℕ} (Out : S → G)
    (h : (Fin r → G) → ℝ) (g : Equiv.Perm S → ℝ) :
    (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
          ∑ᶠ z ∈ {z : Fin r → S | ∃ φ : Equiv.Perm S, statePath φ r s = z},
            htilde Out h z *
              (({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) /
                (Fintype.card (Equiv.Perm S) : ℝ)) *
              ((∑ᶠ φ ∈ {φ : Equiv.Perm S | statePath φ r s = z}, g φ) /
                ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ))
      = (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, avgX Out h φ * g φ := by
  classical
  have hN : (0:ℝ) < (Fintype.card (Equiv.Perm S) : ℝ) := by simp [Fintype.card_pos]
  have hs : ∀ s : S,
      ∑ᶠ z ∈ {z : Fin r → S | ∃ φ : Equiv.Perm S, statePath φ r s = z},
            htilde Out h z *
              (({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) /
                (Fintype.card (Equiv.Perm S) : ℝ)) *
              ((∑ᶠ φ ∈ {φ : Equiv.Perm S | statePath φ r s = z}, g φ) /
                ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ))
        = (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, h (KS Out r φ s) * g φ := by
    intro s
    set R := Finset.univ.filter (fun z : Fin r → S => ∃ φ : Equiv.Perm S, statePath φ r s = z)
    rw [ks_finsum_R]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := R)
      (g := fun φ => statePath φ r s) (by intro φ _; simp [R]), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    set E := Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)
    have hE : {φ : Equiv.Perm S | statePath φ r s = z} = ↑E := by ext; simp [E]
    have hEpos : (0:ℝ) < E.card := by
      obtain ⟨φs, hφs⟩ : ∃ φ : Equiv.Perm S, statePath φ r s = z := by simpa [R] using hz
      exact_mod_cast Finset.card_pos.mpr ⟨φs, by simp [E, hφs]⟩
    rw [hE, finsum_mem_coe_finset, Set.ncard_coe_finset]
    have : ∑ φ ∈ E, h (KS Out r φ s) * g φ = htilde Out h z * ∑ φ ∈ E, g φ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun φ hφ => ?_)
      simp only [E, Finset.mem_filter] at hφ
      rw [← hφ.2]; rfl
    rw [this]
    field_simp
  simp_rw [hs]
  unfold avgX
  rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun φ _ => Finset.sum_congr rfl (fun s _ => ?_))
  ring

theorem ks_logF {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S]
    [DecidableEq S] [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    HasDerivAt (mgfF Out h)
      ((Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (θ * avgX Out h φ)) θ ∧
    (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (θ * avgX Out h φ)
      = (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
          ∑ᶠ z ∈ {z : Fin r → S | ∃ φ : Equiv.Perm S, statePath φ r s = z},
            htilde Out h z *
              (({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) /
                (Fintype.card (Equiv.Perm S) : ℝ)) * condMgf Out h s z θ ∧
    (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (θ * avgX Out h φ)
      ≤ meanMu Out h * Real.exp (2 * (r : ℝ) ^ 2 * θ / (Fintype.card S : ℝ)) * mgfF Out h θ ∧
    Real.log (mgfF Out h θ)
      ≤ meanMu Out h * (Fintype.card S : ℝ) / (2 * (r : ℝ) ^ 2) *
          (Real.exp (2 * (r : ℝ) ^ 2 * θ / (Fintype.card S : ℝ)) - 1) := by
  classical
  have hn : (0:ℝ) < (Fintype.card S : ℝ) := by simp [Fintype.card_pos]
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hb : ∀ t : ℝ, (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (t * avgX Out h φ)
      = (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
          ∑ᶠ z ∈ {z : Fin r → S | ∃ φ : Equiv.Perm S, statePath φ r s = z},
            htilde Out h z *
              (({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) /
                (Fintype.card (Equiv.Perm S) : ℝ)) * condMgf Out h s z t := by
    intro t
    rw [← ks_ident Out h (fun φ => Real.exp (t * avgX Out h φ))]
    rfl
  have hcb : ∀ t : ℝ, 0 ≤ t → (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (t * avgX Out h φ)
      ≤ meanMu Out h * Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) * mgfF Out h t := by
    intro t ht
    set K := Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) * mgfF Out h t with hKdef
    have hK := ks_ident Out h (fun _ => K)
    have hμ : (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, avgX Out h φ * K
        = meanMu Out h * K := by
      simp only [meanMu, ← Finset.sum_mul]; ring
    rw [hμ] at hK
    rw [mul_assoc, ← hK, hb t]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [ks_finsum_R, ks_finsum_R]
    refine Finset.sum_le_sum (fun z hz => ?_)
    have hpos : ∃ φ : Equiv.Perm S, statePath φ r s = z := by simpa using hz
    set E := Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)
    have hE : {φ : Equiv.Perm S | statePath φ r s = z} = ↑E := by ext; simp [E]
    have hEpos : (0:ℝ) < E.card := by
      obtain ⟨φs, hφs⟩ := hpos
      exact_mod_cast Finset.card_pos.mpr ⟨φs, by simp [E, hφs]⟩
    have hconst : (∑ᶠ φ ∈ {φ : Equiv.Perm S | statePath φ r s = z}, (fun _ => K) φ) /
        ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) = K := by
      rw [hE, finsum_mem_coe_finset, Set.ncard_coe_finset, Finset.sum_const, nsmul_eq_mul]
      field_simp
    rw [hconst]
    have hcm := ks_cond r hr Out hOut h h0 h1 s z hpos t ht
    have hh : 0 ≤ htilde Out h z := h0 _
    have hp : (0:ℝ) ≤ ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) /
        (Fintype.card (Equiv.Perm S) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hcm (mul_nonneg hh hp)
  refine ⟨ks_F_deriv Out h θ, hb θ, hcb θ hθ, ?_⟩
  -- (d)
  set μ := meanMu Out h
  set a : ℝ := 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ)
  have ha : 0 < a := by positivity
  let Gf : ℝ → ℝ := fun t => Real.log (mgfF Out h t)
      - μ * (Fintype.card S : ℝ) / (2 * (r : ℝ) ^ 2) *
          (Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) - 1)
  let Gd : ℝ → ℝ := fun t => ((Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (t * avgX Out h φ)) / mgfF Out h t
      - μ * (Fintype.card S : ℝ) / (2 * (r : ℝ) ^ 2) *
          (Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) * a)
  have hGd : ∀ t, HasDerivAt Gf (Gd t) t := by
    intro t
    have hlin : HasDerivAt (fun t => 2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) a t := by
      simpa [a] using ((hasDerivAt_id t).const_mul (2 * (r : ℝ) ^ 2)).div_const
        (Fintype.card S : ℝ)
    have := ((ks_F_deriv Out h t).log (ks_F_pos Out h t).ne').sub
      ((hlin.exp.sub_const 1).const_mul (μ * (Fintype.card S : ℝ) / (2 * (r : ℝ) ^ 2)))
    exact this
  have hanti : AntitoneOn Gf (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ => (hGd t).continuousAt.continuousWithinAt)
      (fun t _ => (hGd t).hasDerivWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 ≤ t := le_of_lt ht
    have hc := hcb t ht'
    have hF := ks_F_pos Out h t
    simp only [Gd]
    have e1 : μ * (Fintype.card S : ℝ) / (2 * (r : ℝ) ^ 2) *
        (Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) * a)
        = μ * Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) := by
      simp only [a]; field_simp
    rw [e1, sub_nonpos, div_le_iff₀ hF]
    exact hc
  have hG0 : Gf 0 = 0 := by
    simp only [Gf, mgfF, zero_mul, Real.exp_zero, mul_zero, zero_div, sub_self,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ (by simp [Fintype.card_pos]), Real.log_one]
    norm_num
  have := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ) hθ
  rw [hG0] at this
  simp only [Gf] at this
  linarith

lemma ks_card_fiber {S G : Type} [Fintype G] [Fintype S] [DecidableEq S]
    (r : ℕ) (j : Fin r) (F : (Fin r → S) → S)
    (hF : ∀ z x, F (Function.update z j x) = F z) :
    (Finset.univ.filter (fun z : Fin r → S => z j = F z)).card * Fintype.card S
      = Fintype.card S ^ r := by
  have e : {z : Fin r → S // z j = F z} × S ≃ (Fin r → S) :=
    { toFun := fun p => Function.update p.1.1 j p.2
      invFun := fun y => (⟨Function.update y j (F y), by simp [hF]⟩, y j)
      left_inv := by
        rintro ⟨⟨z, hz⟩, x⟩
        simp only [Function.update_self, Prod.mk.injEq, Subtype.mk.injEq, and_true]
        rw [hF, Function.update_idem, ← hz, Function.update_eq_self]
      right_inv := by
        intro y
        simp }
  have := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype] at this
  simpa [Fintype.card_fun] using this

open Classical in
lemma ks_nongood {S : Type} [Fintype S] [DecidableEq S] (r : ℕ) (s : S) :
    (Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card * Fintype.card S
      ≤ r * (r - 1) * Fintype.card S ^ r := by
  classical
  set n := Fintype.card S
  let A : Fin r → Fin r → Finset (Fin r → S) := fun i j =>
    Finset.univ.filter (fun z : Fin r → S => z j = z i)
  let C : Fin r → Finset (Fin r → S) := fun k =>
    Finset.univ.filter (fun z : Fin r → S => z k = (fun _ => s) z)
  let K : Finset (Fin r) := Finset.univ.filter (fun k : Fin r => k.val + 1 < r)
  have hsub : Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z) ⊆
      (Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j) ∪ K.biUnion C := by
    intro z hz
    replace hz : ¬ (Function.Injective (pathInputs s z) ∧ Function.Injective z) := by
      simpa [IsGood] using hz
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Iio,
      A, C, K, Finset.mem_filter]
    by_cases hzi : Function.Injective z
    · have ha : ¬ Function.Injective (pathInputs s z) := fun h => hz ⟨h, hzi⟩
      simp only [Function.Injective, not_forall] at ha
      obtain ⟨i, j, hij, hne⟩ := ha
      have key : ∀ i j : Fin r, i < j → pathInputs s z i = pathInputs s z j →
          (∃ j : Fin r, ∃ i, i < j ∧ z j = z i) ∨ (∃ k : Fin r, k.val + 1 < r ∧ z k = s) := by
        intro i j hlt heq
        simp only [pathInputs] at heq
        have hj : j.val ≠ 0 := by
          have : (i:ℕ) < j := hlt
          omega
        rw [dif_neg hj] at heq
        by_cases hi : i.val = 0
        · rw [dif_pos hi] at heq
          right
          exact ⟨⟨j.val - 1, by omega⟩, by simp; omega, heq.symm⟩
        · rw [dif_neg hi] at heq
          left
          refine ⟨⟨j.val - 1, by omega⟩, ⟨i.val - 1, by omega⟩, ?_, heq.symm⟩
          show i.val - 1 < j.val - 1
          have : (i:ℕ) < j := hlt
          omega
      rcases lt_or_gt_of_ne hne with h | h
      · exact key i j h hij
      · exact key j i h hij.symm
    · simp only [Function.Injective, not_forall] at hzi
      obtain ⟨i, j, hij, hne⟩ := hzi
      left
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨j, i, h, hij.symm⟩
      · exact ⟨i, j, h, hij⟩
  have hA : ∀ i j : Fin r, i < j → (A i j).card * n = n ^ r := by
    intro i j hlt
    exact ks_card_fiber (G := S) r j (fun z => z i)
      (fun z x => by simp [Function.update_of_ne (ne_of_lt hlt)])
  have hC : ∀ k : Fin r, (C k).card * n = n ^ r := by
    intro k
    exact ks_card_fiber (G := S) r k (fun _ => s) (fun z x => rfl)
  have hK : K.card ≤ r - 1 := by
    have : K.card ≤ (Finset.range (r - 1)).card := by
      apply Finset.card_le_card_of_injOn (fun k => k.val)
      · intro k hk
        simp only [K, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk
        simp; omega
      · intro x _ y _ hxy; exact Fin.ext hxy
    simpa using this
  have hsumj : (∑ j : Fin r, (j : ℕ)) * 2 = r * (r - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) r, Finset.sum_range_id_mul_two]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    (Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j) (K.biUnion C)
  have h3 : (Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j).card * n
      ≤ (∑ j : Fin r, (j : ℕ)) * n ^ r := by
    refine (Nat.mul_le_mul_right n Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => ?_)
    refine (Nat.mul_le_mul_right n Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun i hi => hA i j (Finset.mem_Iio.mp hi))]
    simp [Fin.card_Iio]
  have h4 : (K.biUnion C).card * n ≤ (r - 1) * n ^ r := by
    refine (Nat.mul_le_mul_right n Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul, Finset.sum_congr rfl (fun k _ => hC k), Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hK
  have h5 : (∑ j : Fin r, (j : ℕ)) + (r - 1) ≤ r * (r - 1) := by
    rcases Nat.lt_or_ge r 2 with hr | hr
    · interval_cases r <;> simp_all
    · have : 2 * (r - 1) ≤ r * (r - 1) := Nat.mul_le_mul_right _ hr
      omega
  calc (Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card * n
      ≤ ((Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j).card
          + (K.biUnion C).card) * n := Nat.mul_le_mul_right n (h1.trans h2)
    _ ≤ (∑ j : Fin r, (j : ℕ)) * n ^ r + (r - 1) * n ^ r := by rw [add_mul]; omega
    _ ≤ r * (r - 1) * n ^ r := by rw [← add_mul]; exact Nat.mul_le_mul_right _ h5
lemma ks_sum_htilde {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    (r : ℕ) (Out : S → G) (hOut : IsBalanced Out) (h : (Fin r → G) → ℝ) :
    ∑ z : Fin r → S, htilde Out h z = (Fintype.card S : ℝ) ^ r * alphaMean h := by
  classical
  set m : ℕ := (Out ⁻¹' {(0:G)}).ncard
  have hfib : ∀ k : G, (Finset.univ.filter (fun x : S => Out x = k)).card = m := by
    intro k
    have h1 := hOut k
    have h2 := hOut 0
    have hG : 0 < Fintype.card G := Fintype.card_pos
    have : (Out ⁻¹' {k}).ncard = m := by
      have := h1.trans h2.symm
      exact Nat.eq_of_mul_eq_mul_right hG this
    rw [← this, ← Set.ncard_coe_finset]
    congr 1; ext x; simp
  have hcnt : ∀ k : Fin r → G,
      (Finset.univ.filter (fun z : Fin r → S => (fun i => Out (z i)) = k)).card = m ^ r := by
    intro k
    have : Finset.univ.filter (fun z : Fin r → S => (fun i => Out (z i)) = k)
        = Fintype.piFinset (fun i => Finset.univ.filter (fun x : S => Out x = k i)) := by
      ext z; simp [Fintype.mem_piFinset, funext_iff]
    rw [this, Fintype.card_piFinset]
    simp [hfib]
  have hsum : ∑ z : Fin r → S, htilde Out h z = (m : ℝ) ^ r * ∑ k, h k := by
    rw [← Finset.sum_fiberwise Finset.univ (fun z : Fin r → S => (fun i => Out (z i)))
      (fun z => htilde Out h z), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => h k)]
    · rw [Finset.sum_const, hcnt, nsmul_eq_mul]; push_cast; ring
    · intro z hz
      simp only [Finset.mem_filter] at hz
      simp [htilde, hz.2]
  rw [hsum, alphaMean]
  have hbal : (m : ℝ) * Fintype.card G = Fintype.card S := by exact_mod_cast hOut 0
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_fun, Fintype.card_fin, ← hbal]
  push_cast
  rw [mul_pow]
  field_simp
lemma ks_good_count {S : Type} [Fintype S] [DecidableEq S] (r : ℕ) (s : S) (z : Fin r → S)
    (hg : IsGood s z) :
    Fintype.card (Equiv.Perm S) ≤
      (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card
        * Fintype.card S ^ r := by
  classical
  obtain ⟨ha, hz⟩ := hg
  set a := pathInputs s z
  have hr : r ≤ Fintype.card S := by
    simpa using Fintype.card_le_of_injective z hz
  let e : {x // x ∈ Set.range a} ≃ {x // x ∈ Set.range z} :=
    (Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective z hz)
  let φ0 : Equiv.Perm S := e.extendSubtype
  have hφ0 : ∀ i, φ0 (a i) = z i := by
    intro i
    simp only [φ0]
    rw [Equiv.extendSubtype_apply_of_mem e (a i) ⟨i, rfl⟩]
    simp only [e, Equiv.trans_apply]
    rw [Equiv.ofInjective_symm_apply]
    rfl
  let T : Finset S := Finset.univ.image a
  have hT : T.card = r := by
    rw [Finset.card_image_of_injective _ ha]; simp
  let f : Equiv.Perm {x // x ∉ T} → Equiv.Perm S := fun σ => φ0 * Equiv.Perm.ofSubtype σ
  have hf : Function.Injective f := by
    intro σ τ hστ
    exact Equiv.Perm.ofSubtype_injective (mul_left_cancel hστ)
  have hmaps : ∀ σ, f σ ∈ Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z) := by
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply ks_path_of
    intro i
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem]
    · exact hφ0 i
    · simp only [T, Finset.mem_image, Finset.mem_univ, true_and, not_not]; exact ⟨i, rfl⟩
  have hcard : (Fintype.card S - r).factorial ≤
      (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card := by
    have h1 : Fintype.card (Equiv.Perm {x // x ∉ T}) = (Fintype.card S - r).factorial := by
      rw [Fintype.card_perm]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hT]
    rw [← h1, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn f (fun σ _ => hmaps σ) (fun x _ y _ h => hf h)
  rw [Fintype.card_perm, ← Nat.factorial_mul_descFactorial hr]
  calc (Fintype.card S - r).factorial * (Fintype.card S).descFactorial r
      ≤ (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card
        * Fintype.card S ^ r :=
        Nat.mul_le_mul hcard (Nat.descFactorial_le_pow _ _)

theorem ks_eq12 {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1) :
    (∀ s : S,
      (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, h (KS Out r φ s)
        ≤ alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ)) ∧
    meanMu Out h ≤ alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ) := by
  classical
  have key : ∀ s : S,
      (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, h (KS Out r φ s)
        ≤ alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ) := by
    intro s
    set N : ℝ := (Fintype.card (Equiv.Perm S) : ℝ)
    set n : ℝ := (Fintype.card S : ℝ)
    set P : ℝ := n ^ r
    have hn : 0 < n := by simp [n, Fintype.card_pos]
    have hN : 0 < N := by simp [N, Fintype.card_pos]
    have hP : 0 < P := pow_pos hn r
    let c : (Fin r → S) → ℕ := fun z =>
      (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card
    have hfib : ∑ φ : Equiv.Perm S, h (KS Out r φ s) = ∑ z, (c z : ℝ) * htilde Out h z := by
      rw [← Finset.sum_fiberwise Finset.univ (fun φ : Equiv.Perm S => statePath φ r s)
        (fun φ => h (KS Out r φ s))]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.sum_congr rfl (g := fun _ => htilde Out h z)]
      · rw [Finset.sum_const, nsmul_eq_mul]
      · intro φ hφ
        simp only [Finset.mem_filter] at hφ
        rw [← hφ.2]; rfl
    have hcsum : ∑ z, (c z : ℝ) = N := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm S)))
        (t := Finset.univ) (f := fun φ => statePath φ r s) (by intro _ _; simp)
      simp only [N, c]
      rw [Finset.card_univ] at this
      exact_mod_cast this.symm
    have hpt : ∀ z, (c z : ℝ) * htilde Out h z ≤ N / P * htilde Out h z + ((c z : ℝ) - N / P)
        + N / P * (if IsGood s z then 0 else 1) := by
      intro z
      have hh0 : 0 ≤ htilde Out h z := h0 _
      have hh1 : htilde Out h z ≤ 1 := h1 _
      have hNP : 0 ≤ N / P := div_nonneg hN.le hP.le
      split_ifs with hg
      · have hc : N / P ≤ c z := by
          rw [div_le_iff₀ hP]
          have := ks_good_count r s z hg
          simp only [N, P, n, c]; exact_mod_cast this
        nlinarith
      · have hc : 0 ≤ (c z : ℝ) := by positivity
        nlinarith
    have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpt z)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcsum,
      ← Finset.mul_sum, ← Finset.mul_sum, ks_sum_htilde r Out hOut h] at hsum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    have hng := ks_nongood r s
    have hng' : (Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card =
        ∑ z : Fin r → S, (if IsGood s z then (0:ℝ) else 1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [← hng'] at hsum
    have hcastr : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr]; simp
    have hng2 : ((Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card : ℝ) * n
        ≤ (r : ℝ) * ((r : ℝ) - 1) * P := by
      rw [← hcastr]; simp only [P, n]; exact_mod_cast hng
    rw [hfib]
    replace hsum : ∑ z, (c z : ℝ) * htilde Out h z ≤ N / P * (P * alphaMean h) + (N - N)
        + N / P * ((Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card : ℝ) := by
      refine hsum.trans (le_of_eq ?_)
      simp only [P, n, Fintype.card_fun, Fintype.card_fin]
      push_cast
      field_simp
    set M : ℝ := ((Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card : ℝ)
    set A := alphaMean h
    have : N⁻¹ * (N / P * (P * A) + (N - N) + N / P * M) = A + M / P := by
      field_simp; ring
    calc N⁻¹ * ∑ z, (c z : ℝ) * htilde Out h z
        ≤ N⁻¹ * (N / P * (P * A) + (N - N) + N / P * M) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
      _ = A + M / P := this
      _ ≤ A + (r : ℝ) * ((r : ℝ) - 1) / n := by
          have : M / P ≤ (r : ℝ) * ((r : ℝ) - 1) / n := by
            rw [div_le_div_iff₀ hP hn]; exact hng2
          linarith
  refine ⟨key, ?_⟩
  have hn : (0:ℝ) < Fintype.card S := by simp [Fintype.card_pos]
  unfold meanMu avgX
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ s : S, ∑ φ : Equiv.Perm S,
        (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ((Fintype.card S : ℝ)⁻¹ * h (KS Out r φ s))
      = ∑ s : S, (Fintype.card S : ℝ)⁻¹ * ((Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
          ∑ φ : Equiv.Perm S, h (KS Out r φ s)) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun φ _ => ?_)
        ring
    _ ≤ ∑ s : S, (Fintype.card S : ℝ)⁻¹ *
          (alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ)) :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (key s)
          (inv_nonneg.mpr hn.le))
    _ = alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

theorem solution {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1) (u : ℝ) (hu : 0 ≤ u) :
    ({φ : Equiv.Perm S | avgX Out h φ >
        (Real.exp 1 - 1) * alphaMean h + 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ) * (u + 1)}.ncard
        : ℝ)
      ≤ Real.exp (-u) * (Fintype.card (Equiv.Perm S) : ℝ) := by
  classical
  have hn : (0:ℝ) < (Fintype.card S : ℝ) := by simp [Fintype.card_pos]
  have hN : (0:ℝ) < (Fintype.card (Equiv.Perm S) : ℝ) := by simp [Fintype.card_pos]
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  set n : ℝ := (Fintype.card S : ℝ)
  set N : ℝ := (Fintype.card (Equiv.Perm S) : ℝ)
  set α := alphaMean h
  set c : ℝ := 2 * (r : ℝ) ^ 2 / n with hcdef
  have hc : 0 < c := by positivity
  set θ : ℝ := n / (2 * (r : ℝ) ^ 2) with hθdef
  have hθ : 0 < θ := by positivity
  have hcθ : 2 * (r : ℝ) ^ 2 * θ / n = 1 := by rw [hθdef]; field_simp
  set t : ℝ := (Real.exp 1 - 1) * α + c * (u + 1)
  set A := Finset.univ.filter (fun φ : Equiv.Perm S => avgX Out h φ > t)
  have hA : {φ : Equiv.Perm S | avgX Out h φ > t} = ↑A := by ext; simp [A]
  rw [hA, Set.ncard_coe_finset]
  -- Markov
  have hmark : (A.card : ℝ) * Real.exp (θ * t) ≤ N * mgfF Out h θ := by
    simp only [mgfF, N]
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    calc (A.card : ℝ) * Real.exp (θ * t) = ∑ φ ∈ A, Real.exp (θ * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ φ ∈ A, Real.exp (θ * avgX Out h φ) := by
          refine Finset.sum_le_sum (fun φ hφ => ?_)
          simp only [A, Finset.mem_filter] at hφ
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφ.2.le hθ.le)
      _ ≤ ∑ φ, Real.exp (θ * avgX Out h φ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have hlogF := (ks_logF r hr Out hOut h h0 h1 θ hθ.le).2.2.2
  rw [hcθ] at hlogF
  have hμ := (ks_eq12 r hr Out hOut h h0 h1).2
  have hFpos := ks_F_pos Out h θ
  -- exponent bound
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; linarith
  have he1 : 0 ≤ Real.exp 1 - 1 := by
    have := Real.add_one_le_exp (1:ℝ); linarith
  have hkey : Real.log (mgfF Out h θ) - θ * t ≤ -u := by
    have h2 : meanMu Out h * n / (2 * (r : ℝ) ^ 2) * (Real.exp 1 - 1)
        ≤ (α + (r : ℝ) * ((r : ℝ) - 1) / n) * n / (2 * (r : ℝ) ^ 2) * (Real.exp 1 - 1) := by
      apply mul_le_mul_of_nonneg_right _ he1
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hμ hn.le
    have h3 : (α + (r : ℝ) * ((r : ℝ) - 1) / n) * n / (2 * (r : ℝ) ^ 2) * (Real.exp 1 - 1)
        - θ * t = (r - 1) / (2 * r) * (Real.exp 1 - 1) - (u + 1) := by
      simp only [t, c, θ]
      field_simp
      ring
    have h4 : ((r:ℝ) - 1) / (2 * r) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h5 : ((r:ℝ) - 1) / (2 * r) * (Real.exp 1 - 1) ≤ 1 / 2 * (Real.exp 1 - 1) :=
      mul_le_mul_of_nonneg_right h4 he1
    linarith
  have hfin : (A.card : ℝ) ≤ Real.exp (Real.log (mgfF Out h θ) - θ * t) * N := by
    rw [Real.exp_sub, Real.exp_log hFpos, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  calc (A.card : ℝ) ≤ Real.exp (Real.log (mgfF Out h θ) - θ * t) * N := hfin
    _ ≤ Real.exp (-u) * N :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hkey) hN.le
