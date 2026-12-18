-- Prove2me | solution 1 for FairGuarantees.DivideChoose.theorem_of_4
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T04:37:21.428273+00:00
-- url     : https://prove2.me/submissions/e40c1c1a-2902-4794-bd20-0b013f3772c6

import Mathlib

namespace IntervalGrid

open scoped Classical

private def Steps {α : Type} (r : α → α → Prop) : ℕ → α → α → Prop
  | 0 => Eq
  | n + 1 => fun i j => ∃ k, r i k ∧ Steps r n k j

private lemma appendSteps {α : Type} {r : α → α → Prop} {m n : ℕ} {i k j : α}
    (h : Steps r m i k) (h' : Steps r n k j) : Steps r (m + n) i j := by
  induction m generalizing i with
  | zero =>
    change i = k at h
    rwa [zero_add, h]
  | succ m ih =>
    obtain ⟨l, hil, hlk⟩ := h
    rw [Nat.succ_add]
    exact ⟨l, hil, ih hlk⟩

private lemma flattenSteps {α : Type} {r : α → α → Prop} {p m : ℕ} {i j : α}
    (h : Steps (Steps r p) m i j) : Steps r (p * m) i j := by
  induction m generalizing i with
  | zero => rwa [mul_zero]
  | succ m ih =>
    obtain ⟨l, hil, hlj⟩ := h
    rw [Nat.mul_succ, add_comm]
    exact appendSteps hil (ih hlj)

private lemma stepsFin {α : Type} {r : α → α → Prop} {n : ℕ} {i j : α}
    (h : Steps r n i j) :
    ∃ x : Fin (n + 1) → α, x 0 = i ∧ x (Fin.last n) = j ∧
      ∀ k : Fin n, r (x k.castSucc) (x k.succ) := by
  induction n generalizing i with
  | zero => exact ⟨fun _ => i, rfl, h, fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨l, hil, hlj⟩ := h
    obtain ⟨x, hx, hy, hr⟩ := ih hlj
    refine ⟨Fin.cons i x, Fin.cons_zero .., ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hy]
    · intro k
      cases k using Fin.cases with
      | zero => simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hx] using hil
      | succ k => simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hr k

private abbrev Pt (N : ℕ) := Fin (N + 1)
private abbrev Label (N : ℕ) := Pt N → Pt N → Prop
private abbrev Mat (N p : ℕ) := Matrix (Pt N) (Pt N) (ZMod p)

variable {N p : ℕ}

-- Matrix multiplication concatenates paths in the support.
private def Supported (r : Label N) (A : Mat N p) : Prop :=
  ∀ i j, A i j ≠ 0 → r i j

private lemma mulWitness {A B : Mat N p} {i j : Pt N} (h : (A * B) i j ≠ 0) :
    ∃ k, A i k ≠ 0 ∧ B k j ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

private lemma powSupport {r : Label N} {A : Mat N p} (ha : Supported r A) (n : ℕ) :
    Supported (Steps r n) (A ^ n) := by
  induction n with
  | zero =>
    intro i j h
    by_contra hne
    exact h (by rw [pow_zero, Matrix.one_apply_ne (show i ≠ j from hne)])
  | succ n ih =>
    intro i j h
    rw [pow_succ'] at h
    obtain ⟨k, ha', hb'⟩ := mulWitness h
    exact ⟨k, ha _ _ ha', ih _ _ hb'⟩

-- The telescoping identity needs no commutativity between the two matrices.
private lemma diffSupport {r : Label N} {A B U : Mat N p}
    (ha : Supported r A) (hb : Supported r B) (hd : Supported r (A * U - U * B)) (n : ℕ) :
    Supported (Steps r n) (A ^ n * U - U * B ^ n) := by
  induction n with
  | zero => intro i j h; simp at h
  | succ n ih =>
    intro i j h
    have he : A ^ (n + 1) * U - U * B ^ (n + 1) =
        A * (A ^ n * U - U * B ^ n) + (A * U - U * B) * B ^ n := by
      rw [pow_succ' A, pow_succ' B, mul_sub, sub_mul]
      simp only [mul_assoc]
      abel
    rw [he, Matrix.add_apply] at h
    by_cases h' : (A * (A ^ n * U - U * B ^ n)) i j = 0
    · rw [h', zero_add] at h
      obtain ⟨k, h₁, h₂⟩ := mulWitness h
      exact ⟨k, hd _ _ h₁, powSupport hb n _ _ h₂⟩
    · obtain ⟨k, h₁, h₂⟩ := mulWitness h'
      exact ⟨k, ha _ _ h₁, ih _ _ h₂⟩

-- U takes partial sums and D takes first differences.
private noncomputable def U : Mat N p :=
  Matrix.of fun i j => if i ≤ j then 1 else 0

private noncomputable def D : Mat N p :=
  1 - Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

private lemma mulD_zero (A : Mat N p) (i : Pt N) : (A * D : Mat N p) i 0 = A i 0 := by
  rw [D, mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply]
  simp

private lemma mulD_succ (A : Mat N p) (i : Pt N) (j : Fin N) :
    (A * D : Mat N p) i j.succ = A i j.succ - A i j.castSucc := by
  rw [D, mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem j.castSucc (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    have hne : k.val + 1 ≠ j.succ.val := fun h => hk (Fin.ext (Nat.succ.inj h))
    rw [Matrix.of_apply, if_neg hne, mul_zero]

private lemma Dmul_last (A : Mat N p) (j : Pt N) :
    (D * A : Mat N p) (Fin.last N) j = A (Fin.last N) j := by
  rw [D, sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_zero, sub_zero]
  intro k _
  rw [Matrix.of_apply, Fin.val_last, if_neg (ne_of_gt k.isLt), zero_mul]

private lemma Dmul_cast (A : Mat N p) (i : Fin N) (j : Pt N) :
    (D * A : Mat N p) i.castSucc j = A i.castSucc j - A i.succ j := by
  rw [D, sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem i.succ (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    rw [Matrix.of_apply, if_neg (fun h => hk (Fin.ext h.symm)), zero_mul]

private lemma UD : (U * D : Mat N p) = 1 := by
  ext i j
  cases j using Fin.cases with
  | zero => rw [mulD_zero]; simp [U, Matrix.one_apply]
  | succ j =>
    rw [mulD_succ, Matrix.one_apply]
    simp only [U, Matrix.of_apply, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | omega | simp

private lemma DU : (D * U : Mat N p) = 1 := mul_eq_one_comm.mp UD

-- Labels are used only on i ≤ j. An edge of r is required wherever a
-- label differs from that of either interval shortened by one grid step.
private def Regular (a r : Label N) (d : Prop) : Prop :=
  (∀ i, a i i = d) ∧
  (∀ i (j : Fin N), i < j.succ → a i j.succ ≠ a i j.castSucc → r i j.succ) ∧
  (∀ (i : Fin N) j, i.castSucc < j → a i.castSucc j ≠ a i.succ j → r i.castSucc j)

private def Changes (a b r : Label N) : Prop :=
  ∀ i j, i ≤ j → a i j ≠ b i j → r i j

private noncomputable def encode (p : ℕ) (a : Label N) : Mat N p :=
  Matrix.of fun i j => if i ≤ j ∧ a i j then 1 else 0

private noncomputable def shift (d : Prop) : Mat N p := if d then 1 else 0

private lemma shift_off (d : Prop) {i j : Pt N} (h : i ≠ j) :
    (shift d : Mat N p) i j = 0 := by
  by_cases hd : d <;> simp [shift, hd, Matrix.one_apply_ne h]

private lemma shiftedSupport (p : ℕ) {a r : Label N} {d : Prop} (ha : Regular a r d)
    (e : Prop) (he : d ≠ e → ∀ i, r i i) :
    Supported r (encode p a * D - shift e) ∧ Supported r (D * encode p a - shift e) := by
  have low (i j : Pt N) (hle : j ≤ i) (hr : ¬r i j) :
      encode p a i j = (shift e : Mat N p) i j := by
    rcases hle.eq_or_lt with h | h
    · subst j
      have hde : d = e := Classical.byContradiction fun hne => hr (he hne i)
      by_cases h : e <;> simp [encode, ha.1, hde, shift, h]
    · rw [shift_off e h.ne']
      simp [encode, not_le.mpr h]
  constructor
  · intro i j h
    by_contra hr
    apply h
    rw [Matrix.sub_apply, sub_eq_zero]
    cases j using Fin.cases with
    | zero => rw [mulD_zero]; exact low _ _ (Fin.zero_le _) hr
    | succ j =>
      rw [mulD_succ]
      by_cases hij : i < j.succ
      · have heq : a i j.succ = a i j.castSucc :=
          Classical.byContradiction fun hne => hr (ha.2.1 i j hij hne)
        rw [shift_off e hij.ne]
        simp [encode, hij.le, show i ≤ j.castSucc from Nat.le_of_lt_succ hij, heq]
      · rw [low i j.succ (le_of_not_gt hij) hr]
        have h : ¬ i ≤ j.castSucc := fun h => hij (h.trans_lt Fin.castSucc_lt_succ)
        simp [encode, h]
  · intro i j h
    by_contra hr
    apply h
    rw [Matrix.sub_apply, sub_eq_zero]
    cases i using Fin.lastCases with
    | last => rw [Dmul_last]; exact low _ _ (Fin.le_last _) hr
    | cast i =>
      rw [Dmul_cast]
      by_cases hij : i.castSucc < j
      · have heq : a i.castSucc j = a i.succ j :=
          Classical.byContradiction fun hne => hr (ha.2.2 i j hij hne)
        rw [shift_off e hij.ne]
        simp [encode, hij.le, show i.succ ≤ j from hij, heq]
      · rw [low i.castSucc j (le_of_not_gt hij) hr]
        have h : ¬ i.succ ≤ j := fun h => hij (Fin.castSucc_lt_succ.trans_le h)
        simp [encode, h]

-- The new label is the nonzero locus of the integrated p-th power.
private noncomputable def integrated (p : ℕ) (a : Label N) : Mat N p :=
  (encode p a * D) ^ p * U

private def liftLabel (p : ℕ) (a : Label N) : Label N :=
  fun i j => integrated p a i j ≠ 0

private lemma leftPower (A : Mat N p) :
    (A * D) ^ p * U = U * (D * A) ^ p := by
  have h : SemiconjBy (U : Mat N p) (D * A) (A * D) := by
    change U * (D * A) = A * D * U
    rw [← mul_assoc, UD, one_mul, mul_assoc, DU, mul_one]
  exact (h.pow_right p).symm

variable [hp : Fact p.Prime]

-- In characteristic p we can remove a common diagonal *before* taking
-- powers; otherwise zero-length steps would contribute at every level.
private lemma shiftPower (A : Mat N p) (d : Prop) :
    (A - shift d) ^ p = A ^ p - shift d := by
  by_cases h : d
  · simp [shift, h, sub_pow_char_of_commute p (Commute.one_right A)]
  · simp [shift, h]

private lemma liftedSupport {a r : Label N} {d : Prop} (ha : Regular a r d) :
    Supported (Steps r p) (integrated p a * D - shift d) ∧
    Supported (Steps r p) (D * integrated p a - shift d) := by
  obtain ⟨h₁, h₂⟩ := shiftedSupport p ha d (fun h => (h rfl).elim)
  constructor
  · rw [integrated, mul_assoc, UD, mul_one, ← shiftPower]
    exact powSupport h₁ p
  · rw [integrated, leftPower, ← mul_assoc, DU, one_mul, ← shiftPower]
    exact powSupport h₂ p

private lemma strictSteps {n : ℕ} (hn : 0 < n) {i j : Pt N}
    (h : Steps (· < ·) n i j) : i < j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨k, hik, hkj⟩ := h
    by_cases h : n = 0
    · subst n
      change k = j at hkj
      exact hkj ▸ hik
    · exact hik.trans (ih (by omega) hkj)

private lemma liftRegular {a r : Label N} {d : Prop} (ha : Regular a r d) :
    Regular (liftLabel p a) (Steps r p) d := by
  obtain ⟨h₁, h₂⟩ := liftedSupport (p := p) ha
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have ht : Regular a (· < ·) d :=
      ⟨ha.1, fun _ _ h _ => h, fun _ _ h _ => h⟩
    have hz (k : Pt N) (hk : k ≤ i) : (integrated p a * D - shift d : Mat N p) i k = 0 := by
      by_contra h
      exact (not_lt.mpr hk) (strictSteps hp.out.pos ((liftedSupport ht).1 i k h))
    have he : (integrated p a - shift d * U : Mat N p) i i = 0 := by
      rw [show integrated p a - shift d * U = (integrated p a * D - shift d) * U by
        rw [sub_mul, mul_assoc, DU, mul_one], Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k ≤ i
      · rw [hz k hk, zero_mul]
      · simp [U, hk]
    rw [Matrix.sub_apply, sub_eq_zero] at he
    by_cases h : d <;> simp [liftLabel, he, shift, h, U]
  · intro i j hij h
    apply h₁
    rw [Matrix.sub_apply, shift_off d hij.ne, sub_zero, mulD_succ, sub_ne_zero]
    exact fun heq => h (by simp only [liftLabel, heq])
  · intro i j hij h
    apply h₂
    rw [Matrix.sub_apply, shift_off d hij.ne, sub_zero, Dmul_cast, sub_ne_zero]
    exact fun heq => h (by simp only [liftLabel, heq])

private lemma liftChanges {a b r : Label N} {d e : Prop}
    (ha : Regular a r d) (hb : Regular b r e) (hab : Changes a b r) :
    Changes (liftLabel p a) (liftLabel p b) (Steps r p) := by
  -- If the diagonals disagree, every degenerate interval is already an edge.
  have diag (h : e ≠ d) (i : Pt N) : r i i :=
    hab i i le_rfl (by rw [ha.1, hb.1]; exact Ne.symm h)
  have h₁ := (shiftedSupport p ha d (fun h => (h rfl).elim)).1
  have h₂ := (shiftedSupport p hb d diag).2
  have hc : (shift d * U : Mat N p) = U * shift d := by
    by_cases h : d <;> simp [shift, h]
  have hd : Supported r ((encode p a * D - shift d) * U - U * (D * encode p b - shift d) :
      Mat N p) := by
    rw [sub_mul, mul_sub, mul_assoc, DU, mul_one, ← mul_assoc U D, UD, one_mul, hc,
      sub_sub_sub_cancel_right]
    intro i j h
    by_cases hij : i ≤ j
    · apply hab i j hij
      intro he
      exact h (by simp [encode, he])
    · exact (h (by simp [encode, hij])).elim
  have hs := diffSupport h₁ h₂ hd p
  rw [shiftPower, shiftPower, sub_mul, mul_sub, hc, sub_sub_sub_cancel_right,
    ← leftPower] at hs
  intro i j _ h
  apply hs
  rw [Matrix.sub_apply, sub_ne_zero]
  change integrated p a i j ≠ integrated p b i j
  exact fun heq => h (by simp only [liftLabel, heq])

private lemma liftConst {a : Label N} {d : Prop} (ha : ∀ i j, i ≤ j → a i j = d) :
    ∀ i j, i ≤ j → liftLabel p a i j = d := by
  have he : encode p a = if d then U else 0 := by
    ext i j
    by_cases hij : i ≤ j
    · by_cases h : d <;> simp [encode, ha i j hij, U, hij, h]
    · by_cases h : d <;> simp [encode, U, hij, h]
  intro i j hij
  by_cases h : d
  · simp only [liftLabel, integrated, he, if_pos h, UD, one_pow, one_mul]
    simp [U, hij, h]
  · simp [liftLabel, integrated, he, h, zero_pow hp.out.ne_zero]

-- The detector for n changes value only across pairs of labellings for
-- which the union of all three kinds of changes contains an n-step path.
private lemma detector (N n : ℕ) (hn : 1 ≤ n) :
    ∃ F : Label N → Prop,
      (∀ (a : Label N) (d : Prop), (∀ i j, i ≤ j → a i j = d) → F a = d) ∧
      ∀ (a b r : Label N) (d e : Prop), Regular a r d → Regular b r e →
        Changes a b r → F a ≠ F b → Steps r n 0 (Fin.last N) := by
  induction n using induction_on_primes with
  | zero => omega
  | one =>
    refine ⟨fun a => a 0 (Fin.last N), fun _ _ h => h _ _ (Fin.zero_le _), ?_⟩
    intro a b r d e _ _ hab h
    exact ⟨Fin.last N, hab _ _ (Fin.zero_le _) h, rfl⟩
  | prime_mul p m hp ih =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨F, hc, hs⟩ := ih (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))
    refine ⟨fun a => F (liftLabel p a), ?_, ?_⟩
    · intro a d ha
      exact hc _ _ (liftConst ha)
    · intro a b r d e ha hb hab h
      exact flattenSteps (hs _ _ _ _ _ (liftRegular ha) (liftRegular hb) (liftChanges ha hb hab) h)

-- Sweep the finitely many distinct sample values, changing all ties at once.
private lemma detectThreshold (g : Pt N → Pt N → ℝ) (F : Label N → Prop)
    (hc : ∀ (a : Label N) (d : Prop), (∀ i j, i ≤ j → a i j = d) → F a = d) :
    ∃ t, F (fun i j => g i j < t) ≠ F (fun i j => g i j ≤ t) := by
  let s := Finset.univ.image (fun z : Pt N × Pt N => g z.1 z.2)
  have hmem (i j : Pt N) : g i j ∈ s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))
  have hs : s.Nonempty := ⟨_, hmem 0 0⟩
  let good := s.filter fun t => F (fun i j => g i j ≤ t)
  have hgood : good.Nonempty := by
    refine ⟨s.max' hs, Finset.mem_filter.mpr ⟨s.max'_mem hs, ?_⟩⟩
    exact of_eq_true (hc _ True (fun i j _ => eq_true (s.le_max' _ (hmem i j))))
  let t := good.min' hgood
  have ht : F (fun i j => g i j ≤ t) := (Finset.mem_filter.mp (good.min'_mem hgood)).2
  refine ⟨t, fun h => ?_⟩
  have hl : F (fun i j => g i j < t) := h.symm ▸ ht
  let lower := s.filter (· < t)
  by_cases hn : lower.Nonempty
  · let u := lower.max' hn
    obtain ⟨hu, hut⟩ : u ∈ s ∧ u < t := Finset.mem_filter.mp (lower.max'_mem hn)
    have he : (fun i j => g i j < t) = (fun i j => g i j ≤ u) := by
      funext i j
      exact propext ⟨fun h => lower.le_max' _ (Finset.mem_filter.mpr ⟨hmem i j, h⟩),
        fun h => h.trans_lt hut⟩
    rw [he] at hl
    exact (not_le.mpr hut) (good.min'_le u (Finset.mem_filter.mpr ⟨hu, hl⟩))
  · have he : F (fun i j => g i j < t) = False :=
      hc _ False fun i j _ => eq_false fun h => hn ⟨_, Finset.mem_filter.mpr ⟨hmem i j, h⟩⟩
    exact he ▸ hl

private lemma nearThreshold {x y t ε : ℝ} (P : ℝ → Prop)
    (lo : ∀ z, z < t → P z) (hi : ∀ z, t < z → ¬P z)
    (h : P x ≠ P y) (hxy : dist x y < ε) : dist x t < ε := by
  rw [Real.dist_eq, abs_sub_lt_iff] at hxy ⊢
  constructor
  · by_contra! h'
    exact h (propext (iff_of_false (hi x (by linarith)) (hi y (by linarith))))
  · by_contra! h'
    exact h (propext (iff_of_true (lo x (by linarith)) (lo y (by linarith))))

private lemma gridPath (g : Pt N → Pt N → ℝ) (hg : ∀ i, g i i = 0)
    {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ i (j : Fin N), i < j.succ → dist (g i j.succ) (g i j.castSucc) < ε)
    (hl : ∀ (i : Fin N) j, i.castSucc < j → dist (g i.castSucc j) (g i.succ j) < ε)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ t : ℝ, Steps (fun i j => i ≤ j ∧ dist (g i j) t < ε) n 0 (Fin.last N) := by
  obtain ⟨F, hc, hs⟩ := detector N n hn
  obtain ⟨t, ht⟩ := detectThreshold g F hc
  let r : Label N := fun i j => i ≤ j ∧ dist (g i j) t < ε
  have reg (P : ℝ → Prop) (lo : ∀ z, z < t → P z) (hi : ∀ z, t < z → ¬P z) :
      Regular (fun i j => P (g i j)) r (P 0) :=
    ⟨fun i => congrArg P (hg i),
      fun i j hij h => ⟨hij.le, nearThreshold P lo hi h (hr i j hij)⟩,
      fun i j hij h => ⟨hij.le, nearThreshold P lo hi h (hl i j hij)⟩⟩
  refine ⟨t, hs _ _ r _ _ (reg (· < t) (fun _ h => h) (fun _ h => not_lt.mpr h.le))
    (reg (· ≤ t) (fun _ h => h.le) (fun _ h => not_le.mpr h)) ?_ ht⟩
  intro i j hij h
  have heq : g i j = t := by
    rcases lt_trichotomy (g i j) t with h' | h' | h'
    · exact (h (propext (iff_of_true h' h'.le))).elim
    · exact h'
    · exact (h (propext (iff_of_false (not_lt.mpr h'.le) (not_le.mpr h')))).elim
  exact ⟨hij, by rwa [heq, dist_self]⟩

private def triangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

private lemma compactTriangle : IsCompact triangle := by
  have hc : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  refine hc.of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  · rintro z ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, h₂.trans h₃⟩, ⟨h₁.trans h₂, h₃⟩⟩

private def cuts (n : ℕ) : Set (Pt n → ℝ) :=
  {x | x 0 = 0 ∧ x (Fin.last n) = 1 ∧ Monotone x}

private lemma cutPair {x : Pt N → ℝ} (hx : x ∈ cuts N) {i j : Pt N} (hij : i ≤ j) :
    (x i, x j) ∈ triangle :=
  ⟨hx.1.ge.trans (hx.2.2 (Fin.zero_le i)), hx.2.2 hij,
    (hx.2.2 (Fin.le_last j)).trans hx.2.1.le⟩

private lemma compactCuts (n : ℕ) : IsCompact (cuts n) := by
  have hc : IsCompact {x : Pt n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine hc.of_isClosed_subset ?_ ?_
  · exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_eq (continuous_apply (Fin.last n)) continuous_const).inter isClosed_monotone)
  · intro x hx i
    have h := cutPair hx (le_refl i)
    exact ⟨h.1, h.2.2⟩

private lemma approximate (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) triangle)
    (h0 : ∀ a ∈ Set.Icc (0 : ℝ) 1, f a a = 0) (n : ℕ) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ cuts n, ∀ i j : Fin n,
      dist (f (x i.castSucc) (x i.succ)) (f (x j.castSucc) (x j.succ)) < ε := by
  have hhalf := half_pos hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (compactTriangle.uniformContinuousOn_of_continuous hf) _ hhalf
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let M := m + 1
  have hM : (0 : ℝ) < M := by unfold M; positivity
  let q : Pt M → ℝ := fun i => (i.val : ℝ) / M
  have hq : q ∈ cuts M := by
    refine ⟨by simp [q], by simp [q, hM.ne'], ?_⟩
    intro i j hij
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hM.le
  have step (i : Fin M) : dist (q i.succ) (q i.castSucc) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hq.2.2 Fin.castSucc_lt_succ.le))]
    simp only [q, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, ← sub_div,
      add_sub_cancel_left]
    simpa [M] using hm
  let g := fun i j => f (q i) (q j)
  have hg (i : Pt M) : g i i = 0 := by
    have h := cutPair hq (le_refl i)
    exact h0 _ ⟨h.1, h.2.2⟩
  have hr (i : Pt M) (j : Fin M) (hij : i < j.succ) :
      dist (g i j.succ) (g i j.castSucc) < ε / 2 := by
    apply hu _ (cutPair hq hij.le) _ (cutPair hq (Fin.le_castSucc_iff.mpr hij))
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ (step j)
  have hl (i : Fin M) (j : Pt M) (hij : i.castSucc < j) :
      dist (g i.castSucc j) (g i.succ j) < ε / 2 := by
    apply hu _ (cutPair hq hij.le) _ (cutPair hq (Fin.castSucc_lt_iff_succ_le.mp hij))
    rw [Prod.dist_eq, dist_self, dist_comm]
    exact max_lt (step i) hδ
  obtain ⟨t, hpath⟩ := gridPath g hg hhalf hr hl n hn
  obtain ⟨x, hx, hy, he⟩ := stepsFin hpath
  refine ⟨q ∘ x, ⟨by rw [Function.comp_apply, hx, hq.1],
    by rw [Function.comp_apply, hy, hq.2.1],
    Fin.monotone_iff_le_succ.mpr fun i => hq.2.2 (he i).1⟩, ?_⟩
  intro i j
  exact (dist_triangle_right _ _ t).trans_lt
    ((add_lt_add (he i).2 (he j).2).trans_eq (add_halves ε))

end IntervalGrid

theorem solution(f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1})
    (h0 : ∀ a ∈ Set.Icc (0 : ℝ) 1, f a a = 0) (n : ℕ) (hn : 1 ≤ n) :
    ∃ x : Fin (n + 1) → ℝ, x 0 = 0 ∧ x (Fin.last n) = 1 ∧ Monotone x ∧
      ∀ i j : Fin n, f (x i.castSucc) (x i.succ) = f (x j.castSucc) (x j.succ) := by
  have : NeZero n := ⟨by omega⟩
  let value (i : Fin n) (x : Fin (n + 1) → ℝ) := f (x i.castSucc) (x i.succ)
  let gap (ij : Fin n × Fin n) (x : Fin (n + 1) → ℝ) := dist (value ij.1 x) (value ij.2 x)
  let spread (x : Fin (n + 1) → ℝ) := Finset.univ.sup' Finset.univ_nonempty (fun ij => gap ij x)
  have hv (i : Fin n) : ContinuousOn (value i) (IntervalGrid.cuts n) :=
    hf.comp ((continuous_apply i.castSucc).prodMk (continuous_apply i.succ)).continuousOn
      (fun _ hx => IntervalGrid.cutPair hx Fin.castSucc_lt_succ.le)
  have hs : ContinuousOn spread (IntervalGrid.cuts n) := by
    apply ContinuousOn.finset_sup'_apply (f := gap)
    intro ij _
    exact continuous_dist.comp_continuousOn ((hv ij.1).prodMk (hv ij.2))
  have approx := fun {ε : ℝ} (h : 0 < ε) => IntervalGrid.approximate f hf h0 n hn h
  obtain ⟨z, hz, -⟩ := approx one_pos
  obtain ⟨x, hx, hmin⟩ := (IntervalGrid.compactCuts n).exists_isMinOn ⟨z, hz⟩ hs
  have hz : spread x ≤ 0 := by
    by_contra! h
    obtain ⟨y, hy, hg⟩ := approx h
    have hlt : spread y < spread x :=
      (Finset.sup'_lt_iff _).mpr fun ij _ => hg ij.1 ij.2
    exact hlt.not_ge (isMinOn_iff.mp hmin y hy)
  refine ⟨x, hx.1, hx.2.1, hx.2.2, fun i j => dist_le_zero.mp ?_⟩
  exact (Finset.le_sup' (fun ij => gap ij x) (Finset.mem_univ (i, j))).trans hz
