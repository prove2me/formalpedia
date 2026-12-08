-- Prove2me | solution 1 for CityLWEForms.lwr_from_lwe
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:28.211564+00:00
-- url     : https://prove2.me/submissions/71052afe-2646-4518-94c8-38178e4fd2ac

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

namespace CityLWEForms

open Matrix

theorem prob_eq {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_nonneg' {Ω : Type} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

theorem prob_congr_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω → Prop)
    (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω)) : prob F = prob E := by
  classical
  simp only [prob_eq]
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun a _ => e a) (by intro a ha; simpa [← h] using ha)
    (by intro a _ b _ hab; exact e.injective hab)
    (by intro b hb; exact ⟨e.symm b, by simpa [h] using hb, by simp⟩)

theorem prob_fst {Ω R : Type} [Fintype Ω] [Fintype R] [Nonempty R] (E : Ω → Prop) :
    prob (fun x : Ω × R => E x.1) = prob E := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : Ω × R => E x.1)) = (Finset.univ.filter E) ×ˢ Finset.univ := by
    ext x; simp
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  push_cast
  rw [mul_div_mul_right _ _ hR]

theorem prob_pull {Ω Ω' R : Type} [Fintype Ω] [Fintype Ω'] [Fintype R] [Nonempty R]
    (e : Ω ≃ Ω' × R) (F : Ω → Prop) (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω).1) :
    prob F = prob E :=
  (prob_congr_equiv e F _ h).trans (prob_fst E)

theorem prob_and_indep {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop) :
    prob (fun x : X × Y => P x.1 ∧ Q x.2) = prob P * prob Q := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : X × Y => P x.1 ∧ Q x.2)) =
      (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by
    ext x; simp
  rw [h, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]

theorem prob_le_add {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, F ω → G ω ∨ Bad ω) : prob F ≤ prob G + prob Bad := by
  classical
  simp only [prob_eq]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) ∪ (Finset.univ.filter Bad) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact h x hx
  have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  exact_mod_cast h2

theorem prob_mono {Ω : Type} [Fintype Ω] (F G : Ω → Prop) (h : ∀ ω, F ω → G ω) :
    prob F ≤ prob G := by
  classical
  simp only [prob_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  exact_mod_cast Finset.card_le_card this

theorem prob_abs_sub_le {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, ¬ Bad ω → (F ω ↔ G ω)) : |prob F - prob G| ≤ prob Bad := by
  have h1 := prob_le_add F G Bad (fun ω hF => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).1 hF))
  have h2 := prob_le_add G F Bad (fun ω hG => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).2 hG))
  rw [abs_sub_le_iff]; constructor <;> linarith

theorem prob_snd_le {C Ω : Type} [Fintype C] [Fintype Ω] (E : Ω → Prop) :
    prob (fun x : C × Ω => E x.2) ≤ prob E := by
  classical
  rcases isEmpty_or_nonempty C with hC | hC
  · have : prob (fun x : C × Ω => E x.2) = 0 := by
      simp only [prob_eq]; simp
    rw [this]; exact prob_nonneg' E
  · exact le_of_eq (prob_pull (Equiv.prodComm C Ω) _ E (fun ω => Iff.rfl))

theorem prob_exists_le_sum {Ω ι : Type} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    prob (fun ω => ∃ i, E i ω) ≤ ∑ i, prob (E i) := by
  classical
  simp only [prob_eq]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter (fun ω => ∃ i, E i ω)) ⊆
      Finset.univ.biUnion (fun i => Finset.univ.filter (E i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have h2 := (Finset.card_le_card this).trans Finset.card_biUnion_le
  exact_mod_cast h2

/-- A border point has residue modulo `q / p` within `B` of an end of `[0, q/p)`. -/
theorem border_residue {p d B : ℕ} [NeZero (p * d)] (x : ZMod (p * d))
    (h : border p B x) : x.val % d < B ∨ d ≤ x.val % d + B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hB1, hB2⟩ := hcon
  have hq : p * d ≠ 0 := NeZero.ne _
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hq
  have hd0 : d ≠ 0 := right_ne_zero_of_mul hq
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  obtain ⟨dl, hdl, hne⟩ := h
  apply hne
  unfold rnd
  rw [Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hp0)]
  congr 1
  have hv := Nat.div_add_mod x.val d
  have hk : x.val / d < p := by
    rw [Nat.div_lt_iff_lt_mul hdpos]; exact x.val_lt
  have hk' : d * (x.val / d) + d ≤ p * d := by
    have : d * (x.val / d + 1) ≤ d * p := Nat.mul_le_mul_left d hk
    calc d * (x.val / d) + d = d * (x.val / d + 1) := by ring
      _ ≤ d * p := this
      _ = p * d := by ring
  have ht : (dl.valMinAbs.natAbs : ℤ) = |dl.valMinAbs| := Int.natCast_natAbs _
  have habs := abs_le.1 (le_refl |dl.valMinAbs|)
  set t := dl.valMinAbs with htdef
  set k := x.val / d with hkdef
  generalize hdk : d * k = dk at hv hk'
  have hw0 : 0 ≤ (x.val : ℤ) + t := by omega
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le hw0
  have hxd : x + dl = ((u : ℕ) : ZMod (p * d)) := by
    have h1 : (x : ZMod (p * d)) = ((x.val : ℤ) : ZMod (p * d)) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have h2 : (dl : ZMod (p * d)) = ((t : ℤ) : ZMod (p * d)) := by
      rw [htdef, ZMod.coe_valMinAbs]
    rw [h1, h2, ← Int.cast_add, hu, Int.cast_natCast]
  have hult : u < p * d := by omega
  rw [hxd, ZMod.val_natCast, Nat.mod_eq_of_lt hult]
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm, hdk]; omega
  · have : (k + 1) * d = dk + d := by rw [← hdk]; ring
    rw [this]; omega

open Classical in
theorem border_card {p d B : ℕ} [NeZero (p * d)] :
    (Finset.univ.filter (fun x : ZMod (p * d) => border p B x)).card ≤ 2 * B * p := by
  classical
  have hq : p * d ≠ 0 := NeZero.ne _
  have hd0 : d ≠ 0 := right_ne_zero_of_mul hq
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hsub : (Finset.univ.filter (fun x : ZMod (p * d) => border p B x)) ⊆
      (Finset.univ.filter (fun x : ZMod (p * d) => x.val % d < B)) ∪
        (Finset.univ.filter (fun x : ZMod (p * d) => d ≤ x.val % d + B)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact border_residue x hx
  have hk : ∀ x : ZMod (p * d), x.val / d < p := by
    intro x
    rw [Nat.div_lt_iff_lt_mul hdpos]; exact x.val_lt
  have h1 : (Finset.univ.filter (fun x : ZMod (p * d) => x.val % d < B)).card ≤ p * B := by
    have hc : (Finset.range p ×ˢ Finset.range B).card = p * B := by simp
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun x => (x.val / d, x.val % d))
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ⟨hk x, hx⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      apply ZMod.val_injective
      rw [← Nat.div_add_mod a.val d, ← Nat.div_add_mod b.val d, hab.1, hab.2]
  have h2 : (Finset.univ.filter (fun x : ZMod (p * d) => d ≤ x.val % d + B)).card ≤ p * B := by
    have hc : (Finset.range p ×ˢ Finset.range B).card = p * B := by simp
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun x => (x.val / d, d - 1 - x.val % d))
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      have := Nat.mod_lt x.val hdpos
      exact ⟨hk x, by omega⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      have ha := Nat.mod_lt a.val hdpos
      have hb := Nat.mod_lt b.val hdpos
      have : a.val % d = b.val % d := by omega
      apply ZMod.val_injective
      rw [← Nat.div_add_mod a.val d, ← Nat.div_add_mod b.val d, hab.1, this]
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc _ ≤ _ := this
    _ ≤ p * B + p * B := Nat.add_le_add h1 h2
    _ = 2 * B * p := by ring

theorem border_prob {q p B : ℕ} [NeZero q] (hp : p ∣ q) :
    prob (fun x : ZMod q => border p B x) ≤ (2 * B : ℝ) * p / q := by
  classical
  obtain ⟨d, rfl⟩ := hp
  rw [prob_eq, ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := border_card (p := p) (d := d) (B := B)
  exact_mod_cast this

theorem border_prob_inst {q n m p B : ℕ} [NeZero q] (hp : p ∣ q) :
    prob (fun x : Inst q n m => ∃ i, border p B (x.2 i)) ≤ (m : ℝ) * (2 * B) * p / q := by
  classical
  refine (prob_exists_le_sum (fun (i : Fin m) (x : Inst q n m) => border p B (x.2 i))).trans ?_
  have hi : ∀ i : Fin m, prob (fun x : Inst q n m => border p B (x.2 i)) ≤
      (2 * B : ℝ) * p / q := by
    intro i
    let e : Inst q n m ≃ ZMod q × (({j : Fin m // j ≠ i} → ZMod q) ×
        Matrix (Fin m) (Fin n) (ZMod q)) :=
      (Equiv.prodComm _ _).trans
        ((Equiv.prodCongr (Equiv.funSplitAt i (ZMod q)) (Equiv.refl _)).trans
          (Equiv.prodAssoc _ _ _))
    have := prob_pull e (fun x : Inst q n m => border p B (x.2 i))
      (fun x : ZMod q => border p B x) (fun x => Iff.rfl)
    rw [this]
    exact border_prob hp
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq; ring

theorem lwr_from_lwe_aux {q n m p B : ℕ} [NeZero q] {C : Type} [Fintype C] (hp : p ∣ q)
    (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q))
    (hB : ∀ ω, (χ.draw ω).valMinAbs.natAbs ≤ B) (D : C → LInst q p n m → Bool) :
    advLWR σ p D ≤
      advLWE σ χ (roundRed p D) + advLWE σ χ (borderRed (n := n) (m := m) p B) +
        (m : ℝ) * (2 * B) * p / q := by
  classical
  -- the bad event on the LWE coins
  let Bad : Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω) → Prop :=
    fun ω => ∃ i, border p B ((lweReal σ χ m ω).2 i)
  -- step 1: move the LWR real world to the LWE coin space
  have h1 : prob (fun x : C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω) =>
        D x.1 (lwrReal σ p m x.2) = true) =
      prob (fun x : C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω)) =>
        D x.1 (lwrReal σ p m (x.2.1, x.2.2.1)) = true) := by
    symm
    let e : C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω)) ≃
        (C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω)) × (Fin m → χ.Ω) :=
      { toFun := fun x => ((x.1, (x.2.1, x.2.2.1)), x.2.2.2)
        invFun := fun y => (y.1.1, (y.1.2.1, y.1.2.2, y.2))
        left_inv := by intro x; rfl
        right_inv := by intro y; rfl }
    exact prob_pull e _ _ (fun x => Iff.rfl)
  -- step 2: off the bad event, rounding before or after adding the error agrees
  have h2 : |prob (fun x : C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω)) =>
        D x.1 (lwrReal σ p m (x.2.1, x.2.2.1)) = true) -
      prob (fun x : C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω)) =>
        roundRed p D x.1 (lweReal σ χ m x.2) = true)| ≤
      prob (fun x : C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω)) => Bad x.2) := by
    apply prob_abs_sub_le
    rintro ⟨c, A, s, ε⟩ hbad
    have heq : lwrReal σ p m (A, s) = rndInst p (lweReal σ χ m (A, s, ε)) := by
      simp only [lwrReal, rndInst, lweReal]
      congr 1
      funext i
      have hnb : ¬ border p B ((A *ᵥ σ.draw s + fun i => χ.draw (ε i)) i) :=
        fun hb => hbad ⟨i, hb⟩
      unfold border at hnb
      push Not at hnb
      have := hnb (-(χ.draw (ε i))) (by rw [ZMod.natAbs_valMinAbs_neg]; exact hB _)
      rw [← this]
      congr 1
      simp
    simp only [roundRed, heq]
  have h3 : prob (fun x : C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω)) =>
      Bad x.2) ≤ prob Bad := prob_snd_le Bad
  -- step 3: the bad event is the border test
  have h4 : prob Bad = prob (fun x : Unit × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω ×
      (Fin m → χ.Ω)) => borderRed (n := n) (m := m) p B x.1 (lweReal σ χ m x.2) = true) := by
    symm
    apply prob_congr_equiv (Equiv.punitProd _)
    intro x
    simp [borderRed, Bad]
  have h5 : prob (fun x : Unit × Inst q n m => borderRed (n := n) (m := m) p B x.1 (id x.2) = true)
      = prob (fun x : Inst q n m => ∃ i, border p B (x.2 i)) := by
    apply prob_congr_equiv (Equiv.punitProd _)
    intro x
    simp [borderRed]
  have h6 := border_prob_inst (n := n) (m := m) (B := B) hp
  have hR : advLWE σ χ (roundRed p D) =
      |prob (fun x : C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω)) =>
        roundRed p D x.1 (lweReal σ χ m x.2) = true) -
      prob (fun x : C × Inst q n m => D x.1 (rndInst p x.2) = true)| := rfl
  have hBd : advLWE σ χ (borderRed (n := n) (m := m) p B) =
      |prob (fun x : Unit × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω ×
        (Fin m → χ.Ω)) => borderRed (n := n) (m := m) p B x.1 (lweReal σ χ m x.2) = true) -
      prob (fun x : Unit × Inst q n m =>
        borderRed (n := n) (m := m) p B x.1 (id x.2) = true)| := rfl
  have hL : advLWR σ p D =
      |prob (fun x : C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω) =>
        D x.1 (lwrReal σ p m x.2) = true) -
      prob (fun x : C × Inst q n m => D x.1 (rndInst p x.2) = true)| := rfl
  rw [hL, hR, hBd, h1, ← h4, h5]
  have t1 := abs_sub_le
    (prob (fun x : C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω)) =>
        D x.1 (lwrReal σ p m (x.2.1, x.2.2.1)) = true))
    (prob (fun x : C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω)) =>
        roundRed p D x.1 (lweReal σ χ m x.2) = true))
    (prob (fun x : C × Inst q n m => D x.1 (rndInst p x.2) = true))
  have t2 := le_abs_self (prob Bad - prob (fun x : Inst q n m => ∃ i, border p B (x.2 i)))
  linarith

end CityLWEForms

open CityLWEForms Matrix in
theorem solution {q n m p B : ℕ} [NeZero q] {C : Type} [Fintype C] (hp : p ∣ q)
    (σ : CityLWEForms.Dist (Fin n → ZMod q)) (χ : CityLWEForms.Dist (ZMod q))
    (hB : ∀ ω, (χ.draw ω).valMinAbs.natAbs ≤ B) (D : C → LInst q p n m → Bool) :
    advLWR σ p D ≤
      advLWE σ χ (roundRed p D) + advLWE σ χ (borderRed (n := n) (m := m) p B) +
        (m : ℝ) * (2 * B) * p / q :=
  CityLWEForms.lwr_from_lwe_aux hp σ χ hB D
