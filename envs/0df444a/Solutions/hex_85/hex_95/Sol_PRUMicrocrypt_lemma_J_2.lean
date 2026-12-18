-- Prove2me | solution 1 for PRUMicrocrypt.lemma_J_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:48:19.090602+00:00
-- url     : https://prove2.me/submissions/ccb34bb0-e02f-44b1-8987-b55e6b92dcfe

import Mathlib
import Definitions.hex_b5.hex_80.Def_PRUMicrocrypt_sensitivity

set_option autoImplicit false

open PRUMicrocrypt
namespace J2Aux

open Classical

/-! ### The PPZ encoding and Kraft's inequality -/

/-- Coordinate `i` is inferred at `x ∈ E` when coordinates are read in increasing rank `ρ`:
every element of `E` that agrees with `x` before `i` also agrees with `x` at `i`. -/
def Forced {m : ℕ} (ρ : Fin m → ℕ) (E : (Fin m → Bool) → Prop) (x : Fin m → Bool) (i : Fin m) :
    Prop :=
  ∀ z, E z → (∀ j, ρ j < ρ i → z j = x j) → z i = x i

/-- The code length: the number of written (not inferred) bits. -/
noncomputable def unforced {m : ℕ} (ρ : Fin m → ℕ) (E : (Fin m → Bool) → Prop)
    (x : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i => ¬ Forced ρ E x i)).card

lemma unforced_eq_sum {m : ℕ} (ρ : Fin m → ℕ) (E : (Fin m → Bool) → Prop) (x : Fin m → Bool) :
    unforced ρ E x = ∑ i, if Forced ρ E x i then 0 else 1 := by
  unfold unforced
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : Forced ρ E x i <;> simp [h]

/-- Kraft's inequality for the PPZ encoding of a set `E` in the coordinate order `ρ`. -/
theorem kraft : ∀ (m : ℕ) (ρ : Fin m → ℕ), Function.Injective ρ → ∀ E : (Fin m → Bool) → Prop,
    ∑ x, (if E x then (1 / 2 : ℝ) ^ unforced ρ E x else 0) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro ρ _ E
    have h0 : ∀ x : Fin 0 → Bool, unforced ρ E x = 0 := fun x => by
      unfold unforced
      simp
    rw [Fintype.sum_unique]
    split_ifs
    · rw [h0, pow_zero]
    · norm_num
  | succ m IH =>
    intro ρ hρ E
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ ρ ⟨0, Finset.mem_univ _⟩
    have hlt : ∀ q : Fin m, ρ i0 < ρ (i0.succAbove q) := by
      intro q
      have h1 := hi0 (i0.succAbove q) (Finset.mem_univ _)
      have h2 : ρ i0 ≠ ρ (i0.succAbove q) := fun h => Fin.succAbove_ne i0 q (hρ h).symm
      omega
    have hnlt : ∀ j, ¬ ρ j < ρ i0 := fun j h => absurd (hi0 j (Finset.mem_univ _)) (by omega)
    set e := Fin.insertNthEquiv (fun _ : Fin (m + 1) => Bool) i0 with he
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    set ρ' : Fin m → ℕ := fun q => ρ (i0.succAbove q) with hρ'def
    have hρ' : Function.Injective ρ' := fun a b h => Fin.succAbove_right_injective (hρ h)
    have he_apply : ∀ b y, e (b, y) = Fin.insertNth i0 b y := fun b y => rfl
    -- the other half is nonempty exactly when the first bit can differ
    have hother : ∀ b, (∃ z, E z ∧ z i0 ≠ b) ↔ ∃ y, E (e (!b, y)) := by
      intro b
      constructor
      · rintro ⟨z, hz, hzb⟩
        refine ⟨fun r => z (i0.succAbove r), ?_⟩
        have hzeq : e (!b, fun r => z (i0.succAbove r)) = z := by
          rw [he_apply]
          funext j
          rcases Fin.eq_self_or_eq_succAbove i0 j with rfl | ⟨r, rfl⟩
          · simp only [Fin.insertNth_apply_same]
            cases hb : b <;> cases hz0 : z j <;> simp_all
          · simp only [Fin.insertNth_apply_succAbove]
        rw [hzeq]; exact hz
      · rintro ⟨y, hy⟩
        refine ⟨e (!b, y), hy, ?_⟩
        rw [he_apply, Fin.insertNth_apply_same]
        cases b <;> simp
    -- the code length splits into the first bit and the rest
    have hsplit : ∀ b (y : Fin m → Bool), unforced ρ E (e (b, y)) =
        (if ∃ y', E (e (!b, y')) then 1 else 0) + unforced ρ' (fun y' => E (e (b, y'))) y := by
      intro b y
      rw [unforced_eq_sum, unforced_eq_sum, Fin.sum_univ_succAbove _ i0]
      congr 1
      · -- the first coordinate
        have : Forced ρ E (e (b, y)) i0 ↔ ¬ ∃ y', E (e (!b, y')) := by
          rw [← hother]
          rw [he_apply]
          unfold Forced
          simp only [Fin.insertNth_apply_same, not_exists, not_and, ne_eq, not_not]
          constructor
          · intro h z hz
            exact h z hz (fun j hj => absurd hj (hnlt j))
          · intro h z hz _
            exact h z hz
        by_cases h : ∃ y', E (e (!b, y'))
        · rw [if_neg (fun h' => (this.mp h') h), if_pos h]
        · rw [if_pos (this.mpr h), if_neg h]
      · -- the remaining coordinates
        refine Finset.sum_congr rfl (fun q _ => ?_)
        have : Forced ρ E (e (b, y)) (i0.succAbove q) ↔
            Forced ρ' (fun y' => E (e (b, y'))) y q := by
          rw [he_apply]
          unfold Forced
          constructor
          · intro h y' hy' hagree
            have := h (Fin.insertNth i0 b y') hy' (by
              intro j hj
              rcases Fin.eq_self_or_eq_succAbove i0 j with rfl | ⟨r, rfl⟩
              · simp only [Fin.insertNth_apply_same]
              · simp only [Fin.insertNth_apply_succAbove]
                exact hagree r hj)
            simpa only [Fin.insertNth_apply_succAbove] using this
          · intro h z hz hagree
            have hz0 : z i0 = b := by
              have := hagree i0 (hlt q)
              simpa only [Fin.insertNth_apply_same] using this
            have hzeq : z = Fin.insertNth i0 b (fun r => z (i0.succAbove r)) := by
              funext j
              rcases Fin.eq_self_or_eq_succAbove i0 j with rfl | ⟨r, rfl⟩
              · simp only [Fin.insertNth_apply_same]; exact hz0
              · simp only [Fin.insertNth_apply_succAbove]
            have := h (fun r => z (i0.succAbove r)) (by show E (e (b, _)); rw [he_apply, ← hzeq]; exact hz) (by
              intro r hr
              have := hagree (i0.succAbove r) hr
              simpa only [Fin.insertNth_apply_succAbove] using this)
            simpa only [Fin.insertNth_apply_succAbove] using this
        by_cases h : Forced ρ' (fun y' => E (e (b, y'))) y q
        · rw [if_pos (this.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
    -- bound each half by Kraft for the restricted set
    have hhalf : ∀ b, (∑ y, if E (e (b, y)) then (1 / 2 : ℝ) ^ unforced ρ E (e (b, y)) else 0) ≤
        (1 / 2 : ℝ) ^ (if ∃ y', E (e (!b, y')) then 1 else 0) *
          (if ∃ y, E (e (b, y)) then 1 else 0) := by
      intro b
      have hIH := IH ρ' hρ' (fun y' => E (e (b, y')))
      by_cases hne : ∃ y, E (e (b, y))
      · rw [if_pos hne, mul_one]
        calc (∑ y, if E (e (b, y)) then (1 / 2 : ℝ) ^ unforced ρ E (e (b, y)) else 0)
            = (1 / 2 : ℝ) ^ (if ∃ y', E (e (!b, y')) then 1 else 0) *
                ∑ y, (if E (e (b, y)) then (1 / 2 : ℝ) ^ unforced ρ' (fun y' => E (e (b, y'))) y
                  else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              by_cases hy : E (e (b, y))
              · rw [if_pos hy, if_pos hy, hsplit, pow_add]
              · rw [if_neg hy, if_neg hy, mul_zero]
          _ ≤ (1 / 2 : ℝ) ^ (if ∃ y', E (e (!b, y')) then 1 else 0) * 1 := by
              apply mul_le_mul_of_nonneg_left hIH (by positivity)
          _ = _ := mul_one _
      · rw [if_neg hne, mul_zero]
        push_neg at hne
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro y _
        rw [if_neg (hne y)]
    rw [Fintype.sum_bool]
    have h1 := hhalf true
    have h2 := hhalf false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    by_cases hT : ∃ y, E (e (true, y)) <;> by_cases hF : ∃ y, E (e (false, y)) <;>
      simp only [hT, hF, if_true, if_false, pow_one, pow_zero, mul_one, mul_zero] at h1 h2 <;>
      linarith

/-! ### Random coordinate orders: independent "late" labels -/

/-- The product Bernoulli(`q`) weight of a labelling `λ` (coordinate `j` is late when `λ j`). -/
noncomputable def mu {m : ℕ} (q : ℝ) (lam : Fin m → Bool) : ℝ :=
  ∏ j, if lam j then q else 1 - q

lemma mu_nonneg {m : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (lam : Fin m → Bool) :
    0 ≤ mu q lam := by
  unfold mu
  apply Finset.prod_nonneg
  intro j _
  split_ifs <;> linarith

lemma sum_prod_bool {m : ℕ} (g : Fin m → Bool → ℝ) :
    ∑ lam : Fin m → Bool, ∏ j, g j (lam j) = ∏ j, (g j true + g j false) := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_bool]

/-- The probability that every coordinate of `T` is late is `q^{|T|}`. -/
lemma mu_all_late {m : ℕ} (q : ℝ) (T : Finset (Fin m)) :
    ∑ lam : Fin m → Bool, mu q lam * (if ∀ j ∈ T, lam j = true then 1 else 0) = q ^ T.card := by
  have h : ∀ lam : Fin m → Bool, mu q lam * (if ∀ j ∈ T, lam j = true then 1 else 0) =
      ∏ j, ((if lam j then q else 1 - q) * (if j ∈ T then (if lam j then 1 else 0) else 1)) := by
    intro lam
    unfold mu
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases hT : ∀ j ∈ T, lam j = true
    · rw [if_pos hT]
      symm
      apply Finset.prod_eq_one
      intro j _
      split_ifs with h1 h2 <;> simp_all
    · rw [if_neg hT]
      push_neg at hT
      obtain ⟨j, hj, hjf⟩ := hT
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj, hjf]
  simp_rw [h]
  rw [sum_prod_bool (fun j b => (if b = true then q else 1 - q) *
    (if j ∈ T then (if b = true then 1 else 0) else 1))]
  rw [Finset.prod_congr rfl (g := fun j => if j ∈ T then q else 1)
    (fun j _ => by by_cases hj : j ∈ T <;> simp [hj])]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma mu_sum_one {m : ℕ} (q : ℝ) : ∑ lam : Fin m → Bool, mu q lam = 1 := by
  have := mu_all_late (m := m) q ∅
  simpa using this

lemma mu_late {m : ℕ} (q : ℝ) (i : Fin m) :
    ∑ lam : Fin m → Bool, mu q lam * (if lam i = true then 1 else 0) = q := by
  have := mu_all_late q {i}
  simpa using this

lemma mu_late2 {m : ℕ} (q : ℝ) {i j : Fin m} (hij : i ≠ j) :
    ∑ lam : Fin m → Bool, mu q lam * (if lam i = true ∧ lam j = true then 1 else 0) = q ^ 2 := by
  have := mu_all_late q {i, j}
  rw [Finset.card_pair hij] at this
  simpa using this

/-- The order of a labelling: early coordinates by index, then late coordinates by index. -/
def rk {m : ℕ} (lam : Fin m → Bool) (j : Fin m) : ℕ := (if lam j then m else 0) + j.val

lemma rk_injective {m : ℕ} (lam : Fin m → Bool) : Function.Injective (rk lam) := by
  intro a b h
  unfold rk at h
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  split_ifs at h <;> omega

/-! ### Upward jumps are inferred with probability at least `q/2` -/

lemma flipBit_self {m : ℕ} (x : Fin m → Bool) (i : Fin m) : flipBit x i i = !x i := by
  simp [flipBit]

lemma flipBit_ne {m : ℕ} (x : Fin m → Bool) {i j : Fin m} (h : j ≠ i) : flipBit x i j = x j := by
  simp [flipBit, Function.update_of_ne h]

/-- If `i` is an upward jump at `x`, `i` is late and the other late coordinates carry
certificate mass `< δ/2` at `x^{⊕i}`, then bit `i` is inferred in `{f ≤ a}`. -/
lemma forced_of_good {m : ℕ} (f : (Fin m → Bool) → ℝ) (w : Fin m → ℝ) (δ a : ℝ)
    (x : Fin m → Bool) (i : Fin m) (hw : IsOneSidedCert f (flipBit x i) w)
    (hup : δ ≤ f (flipBit x i) - f x) (ha : a ≤ f x + δ / 2)
    (lam : Fin m → Bool) (hli : lam i = true)
    (hmass : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ lam j = true), w j < δ / 2) :
    Forced (rk lam) (fun z => f z ≤ a) x i := by
  intro z hz hagree
  by_contra hzi
  have hzy : z i = flipBit x i i := by
    rw [flipBit_self]; cases hz' : z i <;> cases hx' : x i <;> simp_all
  have hsub : Finset.univ.filter (fun j => flipBit x i j ≠ z j) ⊆
      Finset.univ.filter (fun j => j ≠ i ∧ lam j = true) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hji : j ≠ i := fun h => hj (by rw [h, hzy])
    refine ⟨hji, ?_⟩
    by_contra hlj
    have hlt : rk lam j < rk lam i := by
      unfold rk
      have := j.isLt
      simp only [hli, if_true]
      rw [if_neg hlj]
      omega
    exact hj (by rw [flipBit_ne x hji, hagree j hlt])
  have hcert := hw.2 z
  have hle : ∑ j ∈ Finset.univ.filter (fun j => flipBit x i j ≠ z j), w j ≤
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ lam j = true), w j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hw.1 j)
  have hz' : f z ≤ a := hz
  linarith

lemma prob_good {m : ℕ} (q C δ : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqdef : q = δ / (4 * C))
    (hC : 0 < C) (hδ : 0 < δ) (w : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hwC : ∑ j, w j ≤ C)
    (i : Fin m) :
    q / 2 ≤ ∑ lam : Fin m → Bool, mu q lam *
      (if lam i = true ∧ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ lam j = true), w j < δ / 2
        then 1 else 0) := by
  set S : (Fin m → Bool) → ℝ :=
    fun lam => ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ lam j = true), w j with hS
  have hS0 : ∀ lam, 0 ≤ S lam := fun lam => Finset.sum_nonneg (fun j _ => hw0 j)
  have hpt : ∀ lam : Fin m → Bool, (if lam i = true then (1 : ℝ) else 0) ≤
      (if lam i = true ∧ S lam < δ / 2 then 1 else 0) +
        (2 / δ) * ((if lam i = true then 1 else 0) * S lam) := by
    intro lam
    by_cases hli : lam i = true
    · by_cases hSl : S lam < δ / 2
      · rw [if_pos hli, if_pos ⟨hli, hSl⟩]
        have := hS0 lam
        have : 0 ≤ (2 / δ) * (1 * S lam) := by positivity
        linarith
      · rw [if_pos hli, if_neg (fun h => hSl h.2)]
        push_neg at hSl
        have : 1 ≤ (2 / δ) * (1 * S lam) := by
          rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
        linarith
    · rw [if_neg hli, if_neg (fun h => hli h.1)]
      simp
  have hES : ∑ lam : Fin m → Bool, mu q lam * ((if lam i = true then 1 else 0) * S lam) ≤ C * q ^ 2 := by
    have e : ∀ lam : Fin m → Bool, mu q lam * ((if lam i = true then 1 else 0) * S lam) =
        ∑ j, w j * (mu q lam * (if lam i = true ∧ (j ≠ i ∧ lam j = true) then 1 else 0)) := by
      intro lam
      simp only [hS]
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hli : lam i = true <;> by_cases hj : j ≠ i ∧ lam j = true <;> simp [hli, hj, mul_comm]
    simp_rw [e]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ lam : Fin m → Bool, w j * (mu q lam *
            (if lam i = true ∧ (j ≠ i ∧ lam j = true) then 1 else 0))
        ≤ ∑ j, w j * q ^ 2 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (hw0 j)
          by_cases hji : j = i
          · have : ∀ lam : Fin m → Bool, mu q lam *
                (if lam i = true ∧ (j ≠ i ∧ lam j = true) then (1 : ℝ) else 0) = 0 := by
              intro lam; simp [hji]
            simp_rw [this]
            simp only [Finset.sum_const_zero]
            positivity
          · have h2 := mu_late2 q (Ne.symm hji)
            have : ∀ lam : Fin m → Bool, mu q lam *
                (if lam i = true ∧ (j ≠ i ∧ lam j = true) then (1 : ℝ) else 0) =
                mu q lam * (if lam i = true ∧ lam j = true then 1 else 0) := by
              intro lam; simp [hji]
            simp_rw [this]
            rw [h2]
      _ = (∑ j, w j) * q ^ 2 := by rw [Finset.sum_mul]
      _ ≤ C * q ^ 2 := by apply mul_le_mul_of_nonneg_right hwC (by positivity)
  have hmu := mu_late (m := m) q i
  have hsum : ∑ lam : Fin m → Bool, mu q lam * (if lam i = true then (1 : ℝ) else 0) ≤
      ∑ lam : Fin m → Bool, mu q lam * (if lam i = true ∧ S lam < δ / 2 then 1 else 0) +
        (2 / δ) * ∑ lam : Fin m → Bool, mu q lam * ((if lam i = true then 1 else 0) * S lam) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun lam _ => ?_)
    have h := hpt lam
    have hm := mu_nonneg hq0 hq1 lam
    nlinarith
  rw [hmu] at hsum
  have hfin : (2 / δ) * (C * q ^ 2) = q / 2 := by
    rw [hqdef]; field_simp; ring
  have : (2 / δ) * ∑ lam : Fin m → Bool, mu q lam * ((if lam i = true then 1 else 0) * S lam) ≤
      q / 2 := by
    rw [← hfin]
    apply mul_le_mul_of_nonneg_left hES (by positivity)
  linarith

/-! ### One level of the sublevel-set encoding -/

/-- For a level `a`, the inputs with at least `u` upward jumps and `f x ≤ a ≤ f x + δ/2`
number at most `2^m · 2^{-uδ/(8C)}`. -/
lemma level_bound {m : ℕ} (f : (Fin m → Bool) → ℝ) (w : (Fin m → Bool) → Fin m → ℝ)
    (hw : ∀ y, IsOneSidedCert f y (w y)) (C : ℝ) (hC : 1 ≤ C) (hwC : ∀ y, ∑ i, w y i ≤ C)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (u a : ℝ) :
    ((Finset.univ.filter (fun x : Fin m → Bool =>
        u ≤ ((Finset.univ.filter (fun i => δ ≤ f (flipBit x i) - f x)).card : ℝ) ∧
          f x ≤ a ∧ a ≤ f x + δ / 2)).card : ℝ) ≤ 2 ^ m * (2 : ℝ) ^ (-(u * δ) / (8 * C)) := by
  have hC0 : 0 < C := by linarith
  set q := δ / (4 * C) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by positivity)]
    nlinarith
  set E : (Fin m → Bool) → Prop := fun z => f z ≤ a with hE
  set UpS : (Fin m → Bool) → Finset (Fin m) :=
    fun x => Finset.univ.filter (fun i => δ ≤ f (flipBit x i) - f x) with hUpS
  set F := Finset.univ.filter (fun x : Fin m → Bool =>
      u ≤ ((UpS x).card : ℝ) ∧ f x ≤ a ∧ a ≤ f x + δ / 2) with hF
  set G : (Fin m → Bool) → Fin m → (Fin m → Bool) → Prop := fun x i lam =>
      lam i = true ∧ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ lam j = true), w (flipBit x i) j < δ / 2
    with hG
  -- the expected code length of an element of `F`
  have hexp : ∀ x ∈ F, ∑ lam : Fin m → Bool, mu q lam * (unforced (rk lam) E x : ℝ) ≤
      m - q / 2 * u := by
    intro x hx
    rw [hF, Finset.mem_filter] at hx
    obtain ⟨-, hxu, hxa, hax⟩ := hx
    have hpt : ∀ lam : Fin m → Bool, (unforced (rk lam) E x : ℝ) ≤
        m - ∑ i ∈ UpS x, (if G x i lam then 1 else 0) := by
      intro lam
      rw [unforced_eq_sum]
      push_cast
      have h1 : ∑ i : Fin m, (if Forced (rk lam) E x i then (0 : ℝ) else 1) =
          m - ∑ i : Fin m, (if Forced (rk lam) E x i then (1 : ℝ) else 0) := by
        rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
          (fun i _ => by split_ifs <;> norm_num)]
        simp
      have h2 : ∑ i ∈ UpS x, (if G x i lam then (1 : ℝ) else 0) ≤
          ∑ i : Fin m, (if Forced (rk lam) E x i then (1 : ℝ) else 0) := by
        calc ∑ i ∈ UpS x, (if G x i lam then (1 : ℝ) else 0)
            ≤ ∑ i ∈ UpS x, (if Forced (rk lam) E x i then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              by_cases hg : G x i lam
              · have hiu : δ ≤ f (flipBit x i) - f x := by
                  rw [hUpS, Finset.mem_filter] at hi; exact hi.2
                have := forced_of_good f (w (flipBit x i)) δ a x i (hw _) hiu hax lam hg.1 hg.2
                rw [if_pos hg, if_pos this]
              · rw [if_neg hg]; split_ifs <;> norm_num
          _ ≤ ∑ i : Fin m, (if Forced (rk lam) E x i then (1 : ℝ) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun i _ _ => by split_ifs <;> norm_num)
      rw [h1]
      linarith
    calc ∑ lam : Fin m → Bool, mu q lam * (unforced (rk lam) E x : ℝ)
        ≤ ∑ lam : Fin m → Bool, mu q lam * (m - ∑ i ∈ UpS x, (if G x i lam then 1 else 0)) :=
          Finset.sum_le_sum (fun lam _ =>
            mul_le_mul_of_nonneg_left (hpt lam) (mu_nonneg hq0 hq1 lam))
      _ = m - ∑ i ∈ UpS x, ∑ lam : Fin m → Bool, mu q lam * (if G x i lam then 1 else 0) := by
          simp_rw [mul_sub, Finset.mul_sum]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mu_sum_one, one_mul, Finset.sum_comm]
      _ ≤ m - ∑ _i ∈ UpS x, q / 2 := by
          have : ∑ _i ∈ UpS x, q / 2 ≤
              ∑ i ∈ UpS x, ∑ lam : Fin m → Bool, mu q lam * (if G x i lam then 1 else 0) :=
            Finset.sum_le_sum (fun i _ => prob_good q C δ hq0 hq1 hq hC0 hδ (w (flipBit x i))
              (hw _).1 (hwC _) i)
          linarith
      _ ≤ m - q / 2 * u := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : q / 2 * u ≤ ((UpS x).card : ℝ) * (q / 2) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hxu (by positivity)
          linarith
  -- Kraft's inequality for every order
  have hkraft : ∀ lam : Fin m → Bool,
      ∑ x, (if E x then (1 / 2 : ℝ) ^ unforced (rk lam) E x else 0) ≤ 1 :=
    fun lam => kraft m (rk lam) (rk_injective lam) E
  -- Jensen's inequality
  have hjensen : ∀ x, (1 / 2 : ℝ) ^ (∑ lam : Fin m → Bool, mu q lam * (unforced (rk lam) E x : ℝ)) ≤
      ∑ lam : Fin m → Bool, mu q lam * (1 / 2 : ℝ) ^ (unforced (rk lam) E x) := by
    intro x
    have hconv := convexOn_rpow_left (b := (1 / 2 : ℝ)) (by norm_num)
    have := hconv.map_sum_le (t := Finset.univ) (w := fun lam => mu q lam)
      (p := fun lam => (unforced (rk lam) E x : ℝ)) (fun lam _ => mu_nonneg hq0 hq1 lam)
      (mu_sum_one q) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    refine this.trans (le_of_eq (Finset.sum_congr rfl (fun lam _ => ?_)))
    rw [Real.rpow_natCast]
  -- combine
  have hmain : (F.card : ℝ) * (1 / 2 : ℝ) ^ ((m : ℝ) - q / 2 * u) ≤ 1 := by
    calc (F.card : ℝ) * (1 / 2 : ℝ) ^ ((m : ℝ) - q / 2 * u)
        = ∑ _x ∈ F, (1 / 2 : ℝ) ^ ((m : ℝ) - q / 2 * u) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F, (1 / 2 : ℝ) ^ (∑ lam : Fin m → Bool, mu q lam * (unforced (rk lam) E x : ℝ)) := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          exact hexp x hx
      _ ≤ ∑ x ∈ F, ∑ lam : Fin m → Bool, mu q lam * (1 / 2 : ℝ) ^ (unforced (rk lam) E x) :=
          Finset.sum_le_sum (fun x _ => hjensen x)
      _ ≤ ∑ x, (if E x then ∑ lam : Fin m → Bool, mu q lam * (1 / 2 : ℝ) ^ (unforced (rk lam) E x)
            else 0) := by
          rw [← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            rw [hF, Finset.mem_filter] at hx
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hx.2.2.1⟩
          · intro x _ _
            exact Finset.sum_nonneg (fun lam _ => mul_nonneg (mu_nonneg hq0 hq1 lam) (by positivity))
      _ = ∑ lam : Fin m → Bool, mu q lam *
            ∑ x, (if E x then (1 / 2 : ℝ) ^ unforced (rk lam) E x else 0) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          split_ifs
          · rfl
          · simp
      _ ≤ ∑ lam : Fin m → Bool, mu q lam * 1 :=
          Finset.sum_le_sum (fun lam _ => mul_le_mul_of_nonneg_left (hkraft lam) (mu_nonneg hq0 hq1 lam))
      _ = 1 := by rw [← Finset.sum_mul, mu_sum_one, one_mul]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ ((m : ℝ) - q / 2 * u) := by positivity
  have hval : (1 / 2 : ℝ) ^ ((m : ℝ) - q / 2 * u) = ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(u * δ) / (8 * C)))⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1
    rw [hq]
    field_simp
    ring
  rw [hval] at hmain
  have hden : (0 : ℝ) < (2 : ℝ) ^ m * (2 : ℝ) ^ (-(u * δ) / (8 * C)) := by positivity
  rw [← div_eq_mul_inv, div_le_one hden] at hmain
  exact hmain

/-! ### Uniform probabilities -/

lemma unifProb_mono {α : Type*} [Fintype α] {E F : α → Prop} (h : ∀ x, E x → F x) :
    unifProb E ≤ unifProb F := by
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.2⟩)

lemma unifProb_le_one {α : Type*} [Fintype α] (E : α → Prop) : unifProb E ≤ 1 := by
  unfold unifProb
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · rw [h]; simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

lemma unifProb_eq {α : Type*} [Fintype α] (E : α → Prop) [DecidablePred E] :
    unifProb E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold unifProb
  congr 3
  ext x
  simp

end J2Aux

open J2Aux in
/-- **Lemma J.2 (A sensitivity bound from one-sided certificates).** "Let m ≥ 0 and C ≥ 1. Suppose
every input of f : {0, 1}^m → [0, 1] has a one-sided certificate of mass at most C. For uniform
X ∈ {0, 1}^m, every 0 < δ ≤ 1, and every t ≥ 0, Pr[S_δ(f, X) ≥ t] ≤ (2/δ) 2^{−tδ/(16C)}. (J.2)"
A. Gulati, D. Khurana, K. Tomer, *How to Build Pseudorandom Unitaries in Microcrypt*,
arXiv:2610.03711 (version of 2026-11-03, sha256 b591a3e5…), Lemma J.2, p.94 (one-sided certificates and `S_δ` defined just before it, p.94).

**Formalization Note.** `t` is a real number; `Pr` is the uniform probability on `{0,1}ᵐ`. -/
theorem solution (m : ℕ) (C : ℝ) (hC : 1 ≤ C) (f : (Fin m → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hcert : ∀ y, ∃ w : Fin m → ℝ, IsOneSidedCert f y w ∧ ∑ i, w i ≤ C) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t : ℝ, 0 ≤ t →
      unifProb (fun X : Fin m → Bool => t ≤ (sensitivity δ f X : ℝ)) ≤
        (2 / δ) * (2 : ℝ) ^ (-(t * δ) / (16 * C)) := by
  classical
  intro δ hδ hδ1 t ht
  choose w hw hwC using hcert
  have hC0 : 0 < C := by linarith
  set UpS : (Fin m → Bool) → Finset (Fin m) :=
    fun x => Finset.univ.filter (fun i => δ ≤ f (flipBit x i) - f x) with hUpS
  set DnS : (Fin m → Bool) → Finset (Fin m) :=
    fun x => Finset.univ.filter (fun i => δ ≤ f x - f (flipBit x i)) with hDnS
  -- sensitivity splits into upward and downward jumps
  have hS : ∀ x, sensitivity δ f x = (UpS x).card + (DnS x).card := by
    intro x
    unfold sensitivity
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hUpS, hDnS]
      rw [le_abs']
      constructor
      · rintro (h | h)
        · left; linarith
        · right; linarith
      · rintro (h | h)
        · left; linarith
        · right; linarith
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hUpS, hDnS] at h1 h2
      linarith
  -- downward jumps are few: each needs certificate weight at least `δ`
  have hDn : ∀ x, ((DnS x).card : ℝ) ≤ C / δ := by
    intro x
    have hwi : ∀ i ∈ DnS x, δ ≤ w x i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hDnS] at hi
      have hc := (hw x).2 (flipBit x i)
      have hset : Finset.univ.filter (fun j => x j ≠ flipBit x i j) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          by_contra hji
          exact h (flipBit_ne x hji).symm
        · rintro rfl
          rw [flipBit_self]
          cases x j <;> simp
      rw [hset, Finset.sum_singleton] at hc
      linarith
    have h1 : δ * (DnS x).card ≤ ∑ i ∈ DnS x, w x i := by
      have := Finset.card_nsmul_le_sum (DnS x) (w x) δ hwi
      rw [nsmul_eq_mul] at this
      linarith
    have h2 : ∑ i ∈ DnS x, w x i ≤ ∑ i, w x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hw x).1 i)
    rw [le_div_iff₀ hδ]
    linarith [hwC x]
  -- upward jumps: the tail bound (J.3)
  have hU : ∀ u : ℝ, 0 < u →
      unifProb (fun X : Fin m → Bool => u ≤ ((UpS X).card : ℝ)) ≤
        (2 / δ) * (2 : ℝ) ^ (-(u * δ) / (8 * C)) := by
    intro u hu
    set J := ⌊2 / δ⌋₊ with hJ
    set lev : ℕ → Finset (Fin m → Bool) := fun j => Finset.univ.filter (fun x : Fin m → Bool =>
      u ≤ ((UpS x).card : ℝ) ∧ f x ≤ j * (δ / 2) ∧ j * (δ / 2) ≤ f x + δ / 2) with hlev
    have hcover : Finset.univ.filter (fun X : Fin m → Bool => u ≤ ((UpS X).card : ℝ)) ⊆
        (Finset.range J).biUnion lev := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxu := hx.2
      have hne : (UpS x).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        rw [h, Finset.card_empty, Nat.cast_zero] at hxu
        linarith
      obtain ⟨i, hi⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hUpS] at hi
      have hfx : f x ≤ 1 - δ := by linarith [(hf (flipBit x i)).2]
      have hf0 := (hf x).1
      set r := f x / (δ / 2) with hr
      have hr0 : 0 ≤ r := by positivity
      refine Finset.mem_biUnion.mpr ⟨⌈r⌉₊, ?_, ?_⟩
      · rw [Finset.mem_range]
        have h1 : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
        have h2 : r ≤ 2 / δ - 2 := by
          rw [hr, div_le_iff₀ (by positivity)]
          have : (2 / δ - 2) * (δ / 2) = 1 - δ := by field_simp
          linarith
        have h3 : (2 / δ) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
        have : (⌈r⌉₊ : ℝ) < J := by linarith
        exact_mod_cast this
      · rw [hlev, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hxu, ?_, ?_⟩
        · have h := Nat.le_ceil r
          have hfr : f x = r * (δ / 2) := by rw [hr]; field_simp
          rw [hfr]
          exact mul_le_mul_of_nonneg_right h (by positivity)
        · have := Nat.ceil_lt_add_one hr0
          have h4 : (⌈r⌉₊ : ℝ) * (δ / 2) < (r + 1) * (δ / 2) :=
            mul_lt_mul_of_pos_right this (by positivity)
          have h5 : (r + 1) * (δ / 2) = f x + δ / 2 := by rw [hr]; field_simp
          linarith
    have hcard : ((Finset.univ.filter (fun X : Fin m → Bool => u ≤ ((UpS X).card : ℝ))).card : ℝ) ≤
        J * (2 ^ m * (2 : ℝ) ^ (-(u * δ) / (8 * C))) := by
      calc ((Finset.univ.filter (fun X : Fin m → Bool => u ≤ ((UpS X).card : ℝ))).card : ℝ)
          ≤ (((Finset.range J).biUnion lev).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
        _ ≤ ∑ j ∈ Finset.range J, ((lev j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range J, (2 ^ m * (2 : ℝ) ^ (-(u * δ) / (8 * C))) :=
            Finset.sum_le_sum (fun j _ => level_bound f w hw C hC hwC δ hδ hδ1 u (j * (δ / 2)))
        _ = J * (2 ^ m * (2 : ℝ) ^ (-(u * δ) / (8 * C))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [unifProb_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    rw [div_le_iff₀ (by push_cast; exact h2m)]
    have hJle : (J : ℝ) ≤ 2 / δ := Nat.floor_le (by positivity)
    have hp : (0 : ℝ) ≤ 2 ^ m * (2 : ℝ) ^ (-(u * δ) / (8 * C)) := by positivity
    calc _ ≤ J * (2 ^ m * (2 : ℝ) ^ (-(u * δ) / (8 * C))) := hcard
      _ ≤ (2 / δ) * (2 ^ m * (2 : ℝ) ^ (-(u * δ) / (8 * C))) :=
          mul_le_mul_of_nonneg_right hJle hp
      _ = _ := by push_cast; ring
  -- conclusion
  by_cases htC : t ≤ 2 * C / δ
  · -- the right side is at least one
    refine (unifProb_le_one _).trans ?_
    have he : -(1 : ℝ) ≤ -(t * δ) / (16 * C) := by
      rw [le_div_iff₀ (by positivity)]
      have : t * δ ≤ 2 * C := by rwa [le_div_iff₀ hδ] at htC
      nlinarith
    have h1 : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(t * δ) / (16 * C)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    have h3 : 2 ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
    rw [h2] at h1
    nlinarith
  · push_neg at htC
    have hsub : unifProb (fun X : Fin m → Bool => t ≤ (sensitivity δ f X : ℝ)) ≤
        unifProb (fun X : Fin m → Bool => t / 2 ≤ ((UpS X).card : ℝ)) := by
      apply unifProb_mono
      intro x hx
      rw [hS x] at hx
      push_cast at hx
      have := hDn x
      have : C / δ < t / 2 := by
        rw [div_lt_iff₀ hδ]
        rw [div_lt_iff₀ hδ] at htC
        linarith
      linarith
    have ht2 : 0 < t / 2 := by
      have : 0 < 2 * C / δ := by positivity
      linarith
    calc unifProb (fun X : Fin m → Bool => t ≤ (sensitivity δ f X : ℝ))
        ≤ unifProb (fun X : Fin m → Bool => t / 2 ≤ ((UpS X).card : ℝ)) := hsub
      _ ≤ (2 / δ) * (2 : ℝ) ^ (-(t / 2 * δ) / (8 * C)) := hU (t / 2) ht2
      _ = (2 / δ) * (2 : ℝ) ^ (-(t * δ) / (16 * C)) := by
          congr 2
          field_simp
          ring
