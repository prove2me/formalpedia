-- Prove2me | solution 1 for SmolenskyAC.remark_AND
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:29:36.865824+00:00
-- url     : https://prove2.me/submissions/b07c8c2d-fd83-4d53-84a9-dc45a49f37f9

import Mathlib
import Definitions.hex_02.hex_ed.Def_SmolenskyAC_Easy

open SmolenskyAC

open Classical in
lemma smolL1_pow (F : Type*) [Field F] (p : ℕ) [CharP F p] (hp : p ≠ 0) (k : ℕ) :
    (k : F) ^ (p - 1) = if (k : F) = 0 then 0 else 1 := by
  have hpp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp
  have h2 := hpp.two_le
  split_ifs with h
  · rw [h]; exact zero_pow (by omega)
  · have := Fact.mk hpp
    have e : (k : F) = ZMod.castHom (dvd_refl p) F (k : ZMod p) := by simp
    have hne : (k : ZMod p) ≠ 0 := by
      intro hz; apply h; rw [e, hz, map_zero]
    rw [e, ← map_pow, ZMod.pow_card_sub_one_eq_one hne, map_one]

open Classical in
lemma smolL1_count {F : Type*} [Field F] {m : ℕ} (w : Fin m → F) (i0 : Fin m) (h0 : w i0 ≠ 0) :
    (Finset.univ.filter fun S : Finset (Fin m) => ∑ i ∈ S, w i = 0).card * 2 ≤ 2 ^ m := by
  classical
  set Z := Finset.univ.filter fun S : Finset (Fin m) => ∑ i ∈ S, w i = 0
  set Zc := Finset.univ.filter fun S : Finset (Fin m) => ¬ (∑ i ∈ S, w i = 0)
  have hle : Z.card ≤ Zc.card := by
    refine Finset.card_le_card_of_injOn (fun S => symmDiff S {i0}) ?_ ?_
    · intro S hS
      simp only [Z, Zc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      by_cases hi : i0 ∈ S
      · have : symmDiff S {i0} = S.erase i0 := by
          ext a; by_cases ha : a = i0 <;> simp [Finset.mem_symmDiff, ha, hi]
        rw [this]
        have := Finset.sum_erase_add S w hi
        intro hz; apply h0; rw [hz, hS] at this; simpa using this
      · have : symmDiff S {i0} = insert i0 S := by
          ext a; by_cases ha : a = i0 <;> simp [Finset.mem_symmDiff, ha, hi]
        rw [this, Finset.sum_insert hi, hS, add_zero]; exact h0
    · intro S _ T _ hST
      exact symmDiff_left_injective _ hST
  have htot : Z.card + Zc.card = 2 ^ m := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  omega

theorem smolL1_lemma_1 (F : Type*) [Field F] (p : ℕ) [CharP F p] (hp : p ≠ 0) :
    SmolenskyAC.IsNearlyFEasy F (p - 1) SmolenskyAC.OR := by
  intro n m g l
  classical
  have hp2 : 2 ≤ p := ((CharP.char_is_prime_or_zero F p).resolve_right hp).two_le
  let s : (Fin l → Finset (Fin m)) → Fin l → Cube n → F :=
    fun c j x => ∑ i ∈ c j, toF (g i x)
  let bad : (Fin l → Finset (Fin m)) → Cube n → Prop :=
    fun c x => (∃ i, g i x = true) ∧ ∀ j, s c j x = 0
  let Ec : (Fin l → Finset (Fin m)) → Finset (Cube n) := fun c => Finset.univ.filter (bad c)
  have hx : ∀ x : Cube n,
      (Finset.univ.filter fun c => bad c x).card * 2 ^ l ≤ (2 ^ m) ^ l := by
    intro x
    by_cases hor : ∃ i, g i x = true
    · obtain ⟨i0, hi0⟩ := hor
      set Z := Finset.univ.filter fun S : Finset (Fin m) => ∑ i ∈ S, (toF (g i x) : F) = 0
      have hZ := smolL1_count (fun i => (toF (g i x) : F)) i0 (by simp [toF, hi0])
      have heq : (Finset.univ.filter fun c => bad c x) = Fintype.piFinset (fun _ : Fin l => Z) := by
        ext c; simp only [bad, s, Z, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun h => h.2, fun h => ⟨⟨i0, hi0⟩, h⟩⟩
      rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← mul_pow]
      exact Nat.pow_le_pow_left hZ l
    · have : (Finset.univ.filter fun c => bad c x) = ∅ := by
        ext c; simp only [bad, Finset.mem_filter]; simp [hor]
      simp [this]
  have key : ∃ c, (Ec c).card * 2 ^ l ≤ 2 ^ n := by
    have hsum : ∑ c, (Ec c).card * 2 ^ l ≤ ∑ _c : (Fin l → Finset (Fin m)), 2 ^ n := by
      have e1 : ∑ c, (Ec c).card * 2 ^ l
          = ∑ x : Cube n, (Finset.univ.filter fun c => bad c x).card * 2 ^ l := by
        simp only [Ec, Finset.card_filter, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [e1]
      calc ∑ x : Cube n, (Finset.univ.filter fun c => bad c x).card * 2 ^ l
          ≤ ∑ _x : Cube n, (2 ^ m) ^ l := Finset.sum_le_sum fun x _ => hx x
        _ = ∑ _c : (Fin l → Finset (Fin m)), 2 ^ n := by
          simp [Finset.card_univ, Fintype.card_finset, mul_comm]
    obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := key
  refine ⟨Ec c, 1 - ∏ j, (1 - (∑ i ∈ c j, MvPolynomial.X i) ^ (p - 1)), hc, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_one, zero_max]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ j, (1 - (∑ i ∈ c j, MvPolynomial.X i : MvPolynomial (Fin m) F) ^ (p - 1)).totalDegree
        ≤ ∑ _j : Fin l, (p - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (MvPolynomial.totalDegree_sub _ _).trans ?_
          rw [MvPolynomial.totalDegree_one, zero_max]
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          have : (∑ i ∈ c j, MvPolynomial.X i : MvPolynomial (Fin m) F).totalDegree ≤ 1 := by
            refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
            refine Finset.sup_le fun i _ => ?_
            simp
          calc (p - 1) * _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ this
            _ = p - 1 := mul_one _
      _ = (p - 1) * l := by simp [mul_comm]
  · intro x hxE
    have hpow : ∀ j, (s c j x) ^ (p - 1) = if s c j x = 0 then 0 else 1 := by
      intro j
      have : s c j x = (Nat.cast (∑ i ∈ c j, (if g i x then 1 else 0 : ℕ)) : F) := by
        rw [Nat.cast_sum]; simp only [s, toF]; refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [this]; exact smolL1_pow F p hp _
    have hev : MvPolynomial.eval (fun i => toF (g i x))
        (1 - ∏ j, (1 - (∑ i ∈ c j, MvPolynomial.X i) ^ (p - 1)))
        = 1 - ∏ j, (1 - (s c j x) ^ (p - 1)) := by
      simp [s, map_prod, map_sum]
    rw [hev]
    simp only [Ec, Finset.mem_filter, Finset.mem_univ, true_and, bad, not_and] at hxE
    by_cases hor : ∃ i, g i x = true
    · have hor' := hor
      obtain ⟨j, hj⟩ := not_forall.mp (hxE hor)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hpow j, if_neg hj, sub_self])]
      simp [OR, toF, hor']
    · have hs : ∀ j, s c j x = 0 := by
        intro j; push Not at hor
        simp [s, toF, hor]
      have : ∀ j, (1 - (s c j x) ^ (p - 1)) = 1 := by
        intro j; rw [hpow j, if_pos (hs j), sub_zero]
      simp only [this, Finset.prod_const_one, sub_self]
      simp [OR, toF, hor]

lemma smolAND_deg {σ τ F : Type*} [Field F] (f : σ → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ F) :
    (MvPolynomial.bind₁ f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc s i * (f i).totalDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = s i := mul_one _

theorem solution (F : Type*) [Field F] (p : ℕ) [CharP F p] (hp : p ≠ 0) :
    SmolenskyAC.IsNearlyFEasy F (p - 1) SmolenskyAC.AND := by
  intro n m g l
  obtain ⟨E, P, hE, hdeg, hP⟩ := smolL1_lemma_1 F p hp n m (fun i x => !g i x) l
  let f : Fin m → MvPolynomial (Fin m) F := fun i => 1 - MvPolynomial.X i
  refine ⟨E, 1 - MvPolynomial.bind₁ f P, hE, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_one, zero_max]
    refine (smolAND_deg f (fun i => ?_) P).trans hdeg
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp
  · intro x hx
    have h := hP x hx
    have he : MvPolynomial.eval (fun i => toF (g i x)) (MvPolynomial.bind₁ f P)
        = MvPolynomial.eval (fun i => toF (!g i x)) P := by
      rw [MvPolynomial.hom_bind₁]
      change MvPolynomial.eval₂ _ _ P = MvPolynomial.eval₂ _ _ P
      congr 1
      · ext a; simp
      funext i
      rcases hg : g i x <;> simp [f, toF, hg]
    rw [map_sub, map_one, he, h]
    by_cases hall : ∀ i, g i x = true
    · have : ¬ ∃ i, (!g i x) = true := by simp [hall]
      simp [OR, AND, toF, hall]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h1 : ∃ i, (!g i x) = true := ⟨i, by simpa using hi⟩
      have h2 : ¬ ∀ i, g i x = true := fun h => hi (h i)
      simp only [OR, AND, toF, h1, h2, decide_true, decide_false]
      simp
