-- Prove2me | solution 1 for LefebvreVariations.efx_four_agents_six_goods
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T17:45:35.238402+00:00
-- url     : https://prove2.me/submissions/0b709e35-b027-4463-8fef-7efc8f8dcecc

import Mathlib

section EFXHelpers

private noncomputable def cyclePerm {α : Type*} [DecidableEq α] {m : ℕ}
    (c : Fin (m + 1) → α) (hc : Function.Injective c) : Equiv.Perm α :=
  let next : α → α := fun x =>
    if h : ∃ t : Fin (m + 1), c t = x then
      c ⟨((Classical.choose h).val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ else x
  let prev : α → α := fun x =>
    if h : ∃ t : Fin (m + 1), c t = x then
      c ⟨((Classical.choose h).val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ else x
  { toFun := next, invFun := prev
    left_inv := fun x => by
      dsimp [next, prev]
      by_cases h1 : ∃ t : Fin (m + 1), c t = x
      · rw [dif_pos h1]
        set t := Classical.choose h1; have ht : c t = x := Classical.choose_spec h1
        set t' : Fin (m + 1) := ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
        have h2 : ∃ s : Fin (m + 1), c s = c t' := ⟨t', rfl⟩
        rw [dif_pos h2]
        have hval : (Classical.choose h2).val = t'.val := congrArg Fin.val (hc (Classical.choose_spec h2))
        have hmod : ((Classical.choose h2).val + m) % (m + 1) = t.val := by
          rw [hval]; dsimp [t']
          rw [Nat.mod_add_mod, show t.val + 1 + m = t.val + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
        exact (congrArg c (Fin.ext hmod)).trans ht
      · rw [dif_neg h1, dif_neg h1]
    right_inv := fun x => by
      dsimp [next, prev]
      by_cases h1 : ∃ t : Fin (m + 1), c t = x
      · rw [dif_pos h1]
        set t := Classical.choose h1; have ht : c t = x := Classical.choose_spec h1
        set t' : Fin (m + 1) := ⟨(t.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
        have h2 : ∃ s : Fin (m + 1), c s = c t' := ⟨t', rfl⟩
        rw [dif_pos h2]
        have hval : (Classical.choose h2).val = t'.val := congrArg Fin.val (hc (Classical.choose_spec h2))
        have hmod : ((Classical.choose h2).val + 1) % (m + 1) = t.val := by
          rw [hval]; dsimp [t']
          rw [Nat.mod_add_mod, show t.val + m + 1 = t.val + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
        exact (congrArg c (Fin.ext hmod)).trans ht
      · rw [dif_neg h1, dif_neg h1] }

private lemma cyclePerm_mem {α : Type*} [DecidableEq α] {m : ℕ} (c : Fin (m + 1) → α)
    (hc : Function.Injective c) (t : Fin (m + 1)) :
    cyclePerm c hc (c t) = c ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  dsimp [cyclePerm]; rw [dif_pos ⟨t, rfl⟩]
  have heq : Classical.choose (⟨t, rfl⟩ : ∃ s, c s = c t) = t :=
    hc (Classical.choose_spec (⟨t, rfl⟩ : ∃ s, c s = c t))
  exact congrArg c (Fin.ext (by dsimp; rw [heq]))

private lemma cyclePerm_notMem {α : Type*} [DecidableEq α] {m : ℕ} (c : Fin (m + 1) → α)
    (hc : Function.Injective c) {x : α} (hx : ∀ t, c t ≠ x) : cyclePerm c hc x = x := by
  dsimp [cyclePerm]; rw [dif_neg (by rintro ⟨t, ht⟩; exact hx t ht)]

private lemma transGen_simple {α : Type*} [DecidableEq α] {R : α → α → Prop} {a b : α}
    (hab : Relation.TransGen R a b) :
    ∃ (r : ℕ) (p : Fin (r + 1) → α), 1 ≤ r ∧
      (∀ t : Fin r, R (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩)) ∧
      p ⟨0, Nat.succ_pos _⟩ = a ∧ p ⟨r, Nat.lt_succ_self _⟩ = b ∧
      (∀ i j : Fin r, p ⟨i.val, by omega⟩ = p ⟨j.val, by omega⟩ → i = j) ∧
      (a ≠ b → Function.Injective p) := by
  have hex : ∀ x, Relation.TransGen R a x → ∃ n : ℕ, 1 ≤ n ∧ ∃ p : Fin (n + 1) → α,
      (∀ t : Fin n, R (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩)) ∧
      p ⟨0, Nat.succ_pos _⟩ = a ∧ p ⟨n, Nat.lt_succ_self _⟩ = x := by
    intro x hax
    induction hax with
    | @single y h =>
      refine ⟨1, le_rfl, ![a, y], fun t => ?_, rfl, rfl⟩; fin_cases t; exact h
    | @tail y z _ hstep ih =>
      rcases ih with ⟨n, hn1, p, hch, hp0, hpn⟩
      refine ⟨n + 1, by omega, fun i => if h : i.val ≤ n then p ⟨i.val, by omega⟩ else z, ?_, ?_, ?_⟩
      · intro t; by_cases ht : t.val < n
        · simp only [show t.val ≤ n by omega, show t.val + 1 ≤ n by omega, ↓reduceDIte]; exact hch ⟨t.val, ht⟩
        · simp only [show t.val ≤ n by omega, show ¬ (t.val + 1 ≤ n) by omega, ↓reduceDIte]
          have : (⟨t.val, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
          rw [this, hpn]; exact hstep
      · simp only [Nat.zero_le, ↓reduceDIte]; exact hp0
      · simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceDIte]
  classical
  have hexB := hex b hab
  let r := Nat.find hexB
  rcases Nat.find_spec hexB with ⟨hr1, p, hch, hp0, hpr⟩
  have hno : ∀ i j : Fin (r + 1), i.val < j.val → ¬ (i.val = 0 ∧ j.val = r) → p i ≠ p j := by
    intro i j hij hnot heq; set k := r - (j.val - i.val)
    have hkr : k < r := by omega
    have hk1 : 1 ≤ k := by omega
    refine Nat.find_min hexB hkr ⟨hk1,
      fun t => if h : t.val ≤ i.val then p ⟨t.val, by omega⟩ else p ⟨t.val + (j.val - i.val), by omega⟩, ?_, ?_, ?_⟩
    · intro t; by_cases h1 : t.val < i.val
      · simp only [show t.val ≤ i.val by omega, show t.val + 1 ≤ i.val by omega, ↓reduceDIte]; exact hch ⟨t.val, by omega⟩
      · by_cases h2 : t.val = i.val
        · simp only [show t.val ≤ i.val by omega, show ¬ (t.val + 1 ≤ i.val) by omega, ↓reduceDIte]
          have hpi : (⟨t.val, by omega⟩ : Fin (r + 1)) = i := Fin.ext (by dsimp; omega)
          have hpj1 : (⟨t.val + 1 + (j.val - i.val), by omega⟩ : Fin (r + 1)) = ⟨j.val + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hpi, heq, hpj1]
          have hstep := hch ⟨j.val, by omega⟩
          have hj0 : (⟨j.val, by omega⟩ : Fin (r + 1)) = j := Fin.ext rfl
          simpa only [hj0] using hstep
        · simp only [show ¬ (t.val ≤ i.val) by omega, show ¬ (t.val + 1 ≤ i.val) by omega, ↓reduceDIte]
          have hstep := hch ⟨t.val + (j.val - i.val), by omega⟩
          have hidx : (⟨t.val + 1 + (j.val - i.val), by omega⟩ : Fin (r + 1)) = ⟨t.val + (j.val - i.val) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]; exact hstep
    · simp only [Nat.zero_le, ↓reduceDIte]; exact hp0
    · by_cases h0 : k ≤ i.val
      · simp only [h0, ↓reduceDIte]
        have hki : (⟨k, by omega⟩ : Fin (r + 1)) = i := Fin.ext (by dsimp; omega)
        have hjr : j = ⟨r, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
        rw [hki, heq, hjr, hpr]
      · simp only [h0, ↓reduceDIte]
        have hkr' : (⟨k + (j.val - i.val), by omega⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
        rw [hkr', hpr]
  refine ⟨r, p, hr1, hch, hp0, hpr, ?_, ?_⟩
  · intro i j heq; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hno ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt (by dsimp; omega) heq
    · exact hno ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ hgt (by dsimp; omega) heq.symm
  · intro hab i j heq; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · by_cases hend : i.val = 0 ∧ j.val = r
      · rw [show i = ⟨0, Nat.succ_pos _⟩ from Fin.ext hend.1, show j = ⟨r, Nat.lt_succ_self _⟩ from Fin.ext hend.2, hp0, hpr] at heq; exact hab heq
      · exact hno i j hlt hend heq
    · by_cases hend : j.val = 0 ∧ i.val = r
      · rw [show j = ⟨0, Nat.succ_pos _⟩ from Fin.ext hend.1, show i = ⟨r, Nat.lt_succ_self _⟩ from Fin.ext hend.2, hp0, hpr] at heq; exact hab heq.symm
      · exact hno j i hgt hend heq.symm

end EFXHelpers

theorem solution (v : Fin 4 → Fin 6 → ℝ) (hv : ∀ i g, 0 < v i g) :
    ∃ f : Fin 6 → Fin 4, ∀ i j g, f g = j →
      ∑ h ∈ Finset.univ.filter (fun h => f h = j ∧ h ≠ g), v i h ≤
        ∑ h ∈ Finset.univ.filter (fun h => f h = i), v i h := by
  classical
  obtain ⟨a0, _, ha0_max⟩ := Finset.exists_max_image Finset.univ (v 0) Finset.univ_nonempty
  set S1 := Finset.univ.erase a0
  have hS1c : S1.card = 5 := by simp [S1]
  obtain ⟨a1, ha1, ha1_max⟩ := Finset.exists_max_image S1 (v 1) (Finset.card_pos.mp (by omega))
  set S2 := S1.erase a1
  have hS2c : S2.card = 4 := by rw [Finset.card_erase_of_mem ha1, hS1c]
  obtain ⟨a2, ha2, ha2_max⟩ := Finset.exists_max_image S2 (v 2) (Finset.card_pos.mp (by omega))
  set U := S2.erase a2
  have hUc : U.card = 3 := by rw [Finset.card_erase_of_mem ha2, hS2c]
  obtain ⟨a3, ha3, ha3_max⟩ := Finset.exists_max_image U (v 3) (Finset.card_pos.mp (by omega))
  have ha10 : a1 ≠ a0 := (Finset.mem_erase.mp ha1).1
  have ha21 : a2 ≠ a1 := (Finset.mem_erase.mp ha2).1
  have ha20 : a2 ≠ a0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2).2).1
  have hUd : ∀ g ∈ U, g ≠ a0 ∧ g ≠ a1 ∧ g ≠ a2 := fun g hg =>
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).2).1,
     (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).1, (Finset.mem_erase.mp hg).1⟩
  let a : Fin 4 → Fin 6 := ![a0, a1, a2, a3]
  have haU : ∀ i : Fin 4, ∀ g ∈ U, v i g ≤ v i (a i) := fun i g hg => by
    fin_cases i
    · exact ha0_max g (Finset.mem_univ g)
    · exact ha1_max g (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).2
    · exact ha2_max g (Finset.mem_erase.mp hg).2
    · exact ha3_max g hg
  let base : Fin 6 → Fin 4 → Finset (Fin 6) := fun z b => match b with | 0 => {a0} | 1 => {a1} | 2 => {a2} | 3 => U.erase z
  have hbase_card1 : ∀ z, ∀ b : Fin 4, b ≠ 3 → (base z b).card = 1 := fun z b hb => by
    fin_cases b
    · simp [base]
    · simp [base]
    · simp [base]
    · exact absurd rfl hb
  have hz_not_base : ∀ z ∈ U, ∀ b : Fin 4, z ∉ base z b := fun z hz b => by
    fin_cases b
    · simp only [base, Finset.mem_singleton]; exact (hUd z hz).1
    · simp only [base, Finset.mem_singleton]; exact (hUd z hz).2.1
    · simp only [base, Finset.mem_singleton]; exact (hUd z hz).2.2
    · simp [base]
  have hbd : ∀ z ∈ U, ∀ b₁ b₂ : Fin 4, b₁ ≠ b₂ → Disjoint (base z b₁) (base z b₂) := fun z _ b₁ b₂ hne => by
    fin_cases b₁ <;> fin_cases b₂
    all_goals first
      | exact absurd rfl hne
      | (refine Finset.disjoint_left.mpr fun g h1 h2 => ?_
         simp only [base, Finset.mem_singleton, Finset.mem_erase] at h1 h2
         first
         | exact ha10.symm (h1.symm.trans h2)
         | exact ha10 (h1.symm.trans h2)
         | exact ha20.symm (h1.symm.trans h2)
         | exact ha20 (h1.symm.trans h2)
         | exact ha21.symm (h1.symm.trans h2)
         | exact ha21 (h1.symm.trans h2)
         | exact (hUd g h2.2).1 h1
         | exact (hUd g h2.2).2.1 h1
         | exact (hUd g h2.2).2.2 h1
         | exact (hUd g h1.2).1 h2
         | exact (hUd g h1.2).2.1 h2
         | exact (hUd g h1.2).2.2 h2)
  have hbc : ∀ z ∈ U, ∀ g : Fin 6, g ≠ z → ∃! b : Fin 4, g ∈ base z b := fun z hz g hgz => by
    have uniq : ∀ b : Fin 4, g ∈ base z b → ∀ b' : Fin 4, g ∈ base z b' → b' = b := fun b hb b' hb' => by
      by_contra hne; exact Finset.disjoint_left.mp (hbd z hz b' b hne) hb' hb
    by_cases h0 : g = a0
    · exact ⟨0, by simp [base, h0], uniq 0 (by simp [base, h0])⟩
    by_cases h1 : g = a1
    · exact ⟨1, by simp [base, h1], uniq 1 (by simp [base, h1])⟩
    by_cases h2 : g = a2
    · exact ⟨2, by simp [base, h2], uniq 2 (by simp [base, h2])⟩
    have hgU : g ∈ U := by simp [U, S2, S1, h0, h1, h2]
    exact ⟨3, by simp [base, hgz, hgU], uniq 3 (by simp [base, hgz, hgU])⟩
  let val : Equiv.Perm (Fin 4) → Fin 6 → Fin 4 → ℝ := fun π z i => ∑ g ∈ base z (π i), v i g
  let Φ : Equiv.Perm (Fin 4) × Fin 6 → ℝ := fun st => ∑ i : Fin 4, val st.1 st.2 i
  set Valid : Finset (Equiv.Perm (Fin 4) × Fin 6) :=
    Finset.univ.filter (fun st => st.2 ∈ U ∧ ∀ i : Fin 4, v i (a i) ≤ val st.1 st.2 i)
  have hVne : Valid.Nonempty := by
    have : (U.erase a3).card = 2 := by rw [Finset.card_erase_of_mem ha3, hUc]
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < (U.erase a3).card)
    refine ⟨(Equiv.refl _, z0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hz0).2, fun i => ?_⟩⟩
    fin_cases i
    · simp [val, base, a]
    · simp [val, base, a]
    · simp [val, base, a]
    · exact Finset.single_le_sum (fun g _ => (hv 3 g).le) (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz0).1.symm, ha3⟩)
  obtain ⟨⟨π, z⟩, hmaxM, hmax⟩ := Finset.exists_max_image Valid Φ hVne
  have hzU : z ∈ U := (Finset.mem_filter.mp hmaxM).2.1
  have hvge : ∀ i : Fin 4, v i (a i) ≤ val π z i := (Finset.mem_filter.mp hmaxM).2.2
  let envy : Fin 4 → Fin 4 → Prop := fun i j => val π z i < ∑ g ∈ base z (π j), v i g
  have hnocyc : ∀ x : Fin 4, ¬ Relation.TransGen envy x x := by
    intro x hxx
    obtain ⟨r, p, hr1, hch, hp0, hpr, hnodup, _⟩ := transGen_simple hxx
    set m := r - 1
    let c : Fin (m + 1) → Fin 4 := fun t => p ⟨t.val, by omega⟩
    have hc_inj : Function.Injective c := fun t₁ t₂ heq =>
      Fin.ext (by simpa using congrArg Fin.val (hnodup ⟨t₁.val, by omega⟩ ⟨t₂.val, by omega⟩ heq))
    have hc_env : ∀ t : Fin (m + 1), envy (c t) (c ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := fun t => by
      by_cases hlast : t.val < m
      · simpa [c, Nat.mod_eq_of_lt (by omega : t.val + 1 < m + 1)] using hch ⟨t.val, by omega⟩
      · have ht : t.val = m := by omega
        have hstep := hch ⟨m, by omega⟩
        rw [show (⟨m + 1, by omega⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self _⟩ from Fin.ext (by dsimp; omega), hpr, ← hp0] at hstep
        simpa [c, ht, Nat.mod_self] using hstep
    let π' : Equiv.Perm (Fin 4) := (cyclePerm c hc_inj).trans π
    have hlt : ∀ t : Fin (m + 1), val π z (c t) < val π' z (c t) := fun t => by
      dsimp [val, π']; rw [cyclePerm_mem c hc_inj t]; exact hc_env t
    have hle : ∀ i : Fin 4, val π z i ≤ val π' z i := fun i => by
      by_cases hi : ∃ t, c t = i
      · rcases hi with ⟨t, rfl⟩; exact (hlt t).le
      · dsimp [val, π']; rw [cyclePerm_notMem c hc_inj (fun t ht => hi ⟨t, ht⟩)]
    have hM' : (π', z) ∈ Valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzU, fun i => (hvge i).trans (hle i)⟩
    have hΦlt : Φ (π, z) < Φ (π', z) := Finset.sum_lt_sum (fun i _ => hle i) ⟨c ⟨0, Nat.succ_pos _⟩, Finset.mem_univ _, hlt ⟨0, Nat.succ_pos _⟩⟩
    linarith [hmax (π', z) hM']
  have hex_min : ∀ T : Finset (Fin 4), T.Nonempty → ∃ s ∈ T, ∀ i ∈ T, ¬ envy i s := fun T hT => by
    by_contra hno; push Not at hno
    choose nxt hnxt_mem hnxt_env using hno
    obtain ⟨x0, hx0⟩ := hT
    let seq : ℕ → Fin 4 := fun n => Nat.rec x0 (fun _ y => if hy : y ∈ T then nxt y hy else y) n
    have hseq_mem : ∀ n, seq n ∈ T := fun n => by
      induction n with
      | zero => exact hx0
      | succ n ih => dsimp [seq]; rw [dif_pos ih]; exact hnxt_mem _ ih
    have hseq_step : ∀ n, envy (seq (n + 1)) (seq n) := fun n => by
      dsimp [seq]; rw [dif_pos (hseq_mem n)]; exact hnxt_env _ (hseq_mem n)
    have hseq_trans : ∀ d n, 1 ≤ d → Relation.TransGen envy (seq (n + d)) (seq n) := fun d => by
      induction d with
      | zero => intro _ h; omega
      | succ d ih =>
        intro n _
        by_cases hd : d = 0
        · subst hd; exact Relation.TransGen.single (hseq_step n)
        · exact Relation.TransGen.head (by simpa [Nat.add_assoc] using hseq_step (n + d)) (ih n (by omega))
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin 5 => seq k.val) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have htr := hseq_trans (j.val - i.val) i.val (by omega)
      rw [show i.val + (j.val - i.val) = j.val by omega, ← heq] at htr
      exact hnocyc (seq i.val) htr
    · have htr := hseq_trans (i.val - j.val) j.val (by omega)
      rw [show j.val + (i.val - j.val) = i.val by omega, heq] at htr
      exact hnocyc (seq j.val) htr
  let Src := Finset.univ.filter (fun j : Fin 4 => ∀ i : Fin 4, ¬ envy i j)
  have build_alloc : ∀ s : Fin 4, ∃ f : Fin 6 → Fin 4,
      (∀ g : Fin 6, f g = s ↔ g = z ∨ g ∈ base z (π s)) ∧
      (∀ j : Fin 4, j ≠ s → ∀ g : Fin 6, f g = j ↔ g ∈ base z (π j)) := fun s => by
    refine ⟨fun g => if h : g = z then s else π.symm (Classical.choose (hbc z hzU g h).exists), fun g => ?_, fun j hjs g => ?_⟩
    · by_cases hgz : g = z
      · simp [hgz]
      · dsimp only
        rw [dif_neg hgz]
        simp only [hgz, false_or]
        have hb := Classical.choose_spec (hbc z hzU g hgz).exists
        constructor
        · intro h
          have heq : Classical.choose (hbc z hzU g hgz).exists = π s := by rw [← h, Equiv.apply_symm_apply]
          rwa [← heq]
        · intro hm
          rw [(hbc z hzU g hgz).unique hb hm, Equiv.symm_apply_apply]
    · by_cases hgz : g = z
      · dsimp only
        rw [dif_pos hgz]
        simp only [Ne.symm hjs, false_iff]
        intro hm; exact hz_not_base z hzU (π j) (hgz ▸ hm)
      · dsimp only
        rw [dif_neg hgz]
        have hb := Classical.choose_spec (hbc z hzU g hgz).exists
        constructor
        · intro h
          have heq : Classical.choose (hbc z hzU g hgz).exists = π j := by rw [← h, Equiv.apply_symm_apply]
          rwa [← heq]
        · intro hm
          rw [(hbc z hzU g hgz).unique hb hm, Equiv.symm_apply_apply]
  by_cases hcase : ∃ s ∈ Src, π s ≠ 3
  · rcases hcase with ⟨s, hsSrc, hπs⟩
    have hs_no := (Finset.mem_filter.mp hsSrc).2
    obtain ⟨f, hfs, hfo⟩ := build_alloc s
    have hvn : ∀ i : Fin 4, val π z i ≤ ∑ h ∈ Finset.univ.filter (fun h => f h = i), v i h := fun i => by
      by_cases his : i = s
      · subst his; rw [show Finset.univ.filter (fun h => f h = i) = insert z (base z (π i)) by ext h; simp [hfs]]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) fun g _ _ => (hv i g).le
      · rw [show Finset.univ.filter (fun h => f h = i) = base z (π i) by ext h; simp [hfo i his]]
    refine ⟨f, fun i j g hfg => ?_⟩
    by_cases hjs : j = s
    · subst hjs
      obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp (hbase_card1 z (π j) hπs)
      have hz_ne : z ≠ x0 := fun heq => hz_not_base z hzU (π j) (by rw [hx0, heq]; simp)
      rw [show Finset.univ.filter (fun h => f h = j ∧ h ≠ g) = (insert z ({x0} : Finset (Fin 6))).erase g by ext h; simp [hfs, hx0, and_comm]]
      have hg_in : g = z ∨ g = x0 := by have := (hfs g).mp hfg; rwa [hx0, Finset.mem_singleton] at this
      rcases hg_in with rfl | hg_eq
      · rw [Finset.erase_insert (by simp [hz_ne])]
        have hne := hs_no i; dsimp [envy] at hne; push Not at hne; rw [hx0] at hne; exact hne.trans (hvn i)
      · rw [hg_eq, show (insert z ({x0} : Finset (Fin 6))).erase x0 = {z} by
          ext h; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro ⟨hne, rfl | rfl⟩; exact rfl; exact absurd rfl hne, by rintro rfl; exact ⟨hz_ne, Or.inl rfl⟩⟩,
          Finset.sum_singleton]
        exact (haU i z hzU).trans ((hvge i).trans (hvn i))
    · rw [show Finset.univ.filter (fun h => f h = j ∧ h ≠ g) = (base z (π j)).erase g by ext h; simp [hfo j hjs, and_comm]]
      have hgin : g ∈ base z (π j) := (hfo j hjs g).mp hfg
      by_cases hπj : π j = 3
      · have hc1 : ((base z (π j)).erase g).card = 1 := by
          rw [Finset.card_erase_of_mem hgin, hπj]; dsimp [base]; rw [Finset.card_erase_of_mem hzU, hUc]
        obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hc1
        have hx0U : x0 ∈ U := (Finset.mem_erase.mp (hπj ▸ (Finset.mem_erase.mp (by rw [hx0]; simp : x0 ∈ (base z (π j)).erase g)).2)).2
        rw [hx0, Finset.sum_singleton]; exact (haU i x0 hx0U).trans ((hvge i).trans (hvn i))
      · have hemp : (base z (π j)).erase g = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hgin, hbase_card1 z (π j) hπj]
        rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun h _ => (hv i h).le
  · push Not at hcase
    set s := π.symm 3
    have hπs : π s = 3 := Equiv.apply_symm_apply π 3
    have huniq : ∀ u ∈ Src, u = s := fun u hu => π.injective ((hcase u hu).trans hπs.symm)
    have hreach : ∀ k : Fin 4, k ≠ s → Relation.TransGen envy s k := fun k hks => by
      by_contra hnot
      set Bad := Finset.univ.filter (fun u => u ≠ s ∧ ¬ Relation.TransGen envy s u)
      obtain ⟨u, huB, humin⟩ := hex_min Bad ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hks, hnot⟩⟩
      have hu_ne := (Finset.mem_filter.mp huB).2.1
      have hu_nr := (Finset.mem_filter.mp huB).2.2
      have hns : u ∉ Src := fun h => hu_ne (huniq u h)
      simp only [Src, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hns
      obtain ⟨w, hwu⟩ := hns
      have hwnb : w ∉ Bad := fun hw => humin w hw hwu
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hwnb
      by_cases hws : w = s
      · exact hu_nr (Relation.TransGen.single (hws ▸ hwu))
      · exact hu_nr (Relation.TransGen.tail (hwnb hws) hwu)
    obtain ⟨f, hfs, hfo⟩ := build_alloc s
    have hbs : Finset.univ.filter (fun h => f h = s) = U := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfs, hπs, base, Finset.mem_erase]
      exact ⟨by rintro (rfl | ⟨_, hU⟩); exact hzU; exact hU, fun hU => by by_cases hhz : h = z; exact Or.inl hhz; exact Or.inr ⟨hhz, hU⟩⟩
    have hbo : ∀ j, j ≠ s → Finset.univ.filter (fun h => f h = j) = base z (π j) := fun j hjs => by ext h; simp [hfo j hjs]
    refine ⟨f, fun i j g hfg => ?_⟩
    by_cases hjs : j = s
    · subst hjs
      have hgU : g ∈ U := by rcases (hfs g).mp hfg with rfl | hm; exact hzU; exact (Finset.mem_erase.mp (hπs ▸ hm)).2
      rw [show Finset.univ.filter (fun h => f h = s ∧ h ≠ g) = U.erase g by
        ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        have heq : f h = s ↔ h ∈ U := by rw [← hbs]; simp
        rw [heq]; exact and_comm]
      by_cases his : i = s
      · subst his; rw [hbs]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset g U) fun h _ _ => (hv s h).le
      · rw [hbo i his]; by_contra hlt; push Not at hlt
        obtain ⟨r, p, hr1, hch, hp0, hpr, _, hp_inj_fn⟩ := transGen_simple (hreach i his)
        have hp_inj := hp_inj_fn (Ne.symm his)
        let π' : Equiv.Perm (Fin 4) := (cyclePerm p hp_inj).trans π
        have hbeq : ∀ b : Fin 4, b ≠ 3 → base g b = base z b := fun b hb => by fin_cases b <;> simp_all [base]
        have hvpt : ∀ t : Fin (r + 1), val π z (p t) < val π' g (p t) := fun t => by
          dsimp [val, π']; rw [cyclePerm_mem p hp_inj t]
          by_cases ht : t.val < r
          · have hmod : (t.val + 1) % (r + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hnes : p ⟨(t.val + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ ≠ s := fun heq => by
              have := congrArg Fin.val (hp_inj (heq.trans hp0.symm)); dsimp at this; omega
            rw [hbeq _ (fun h3 => hnes (π.injective (h3.trans hπs.symm)))]
            simpa [hmod] using hch ⟨t.val, ht⟩
          · have htr : t.val = r := by omega
            have hmod : (t.val + 1) % (r + 1) = 0 := by rw [htr]; exact Nat.mod_self _
            rw [show p ⟨(t.val + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ = s by simpa [hmod] using hp0,
              hπs, show p t = i by rw [show t = ⟨r, Nat.lt_succ_self _⟩ from Fin.ext htr, hpr]]
            exact hlt
        have hvle : ∀ u : Fin 4, val π z u ≤ val π' g u := fun u => by
          by_cases hu : ∃ t, p t = u
          · rcases hu with ⟨t, rfl⟩; exact (hvpt t).le
          · dsimp [val, π']; rw [cyclePerm_notMem p hp_inj (fun t ht => hu ⟨t, ht⟩)]
            have hune : u ≠ s := fun h => hu ⟨⟨0, Nat.succ_pos _⟩, hp0.trans h.symm⟩
            rw [hbeq _ (fun h3 => hune (π.injective (h3.trans hπs.symm)))]
        have hM' : (π', g) ∈ Valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgU, fun u => (hvge u).trans (hvle u)⟩
        have hΦlt : Φ (π, z) < Φ (π', g) := Finset.sum_lt_sum (fun u _ => hvle u) ⟨p ⟨0, Nat.succ_pos _⟩, Finset.mem_univ _, hvpt ⟨0, Nat.succ_pos _⟩⟩
        linarith [hmax (π', g) hM']
    · rw [show Finset.univ.filter (fun h => f h = j ∧ h ≠ g) = (base z (π j)).erase g by ext h; simp [hfo j hjs, and_comm]]
      have hπj : π j ≠ 3 := fun h3 => hjs (π.injective (h3.trans hπs.symm))
      have hgin : g ∈ base z (π j) := (hfo j hjs g).mp hfg
      have hemp : (base z (π j)).erase g = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hgin, hbase_card1 z (π j) hπj]
      rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun h _ => (hv i h).le
