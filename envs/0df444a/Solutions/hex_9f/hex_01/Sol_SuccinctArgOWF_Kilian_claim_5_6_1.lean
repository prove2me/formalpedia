-- Prove2me | solution 1 for SuccinctArgOWF.Kilian.claim_5_6_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:03:02.523426+00:00
-- url     : https://prove2.me/submissions/661a1bd8-7300-4407-a855-d9fdb020a134

import Definitions.hex_fa.hex_87.Def_SuccinctArgOWF_Kilian_Recursive

section
set_option autoImplicit false

namespace SuccinctArgOWF.Kilian.Dev.Prob

open SuccinctArgOWF.Kilian

/-- The scalar inequality behind Claim 5.6.1. -/
theorem p_mul_pow (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : ℕ) :
    p * (1 - p) ^ Q ≤ 1 / ((Q : ℝ) + 1) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hsum : ((Q : ℝ) + 1) * (p * (1 - p) ^ Q) ≤ ∑ k ∈ Finset.range (Q + 1), p * (1 - p) ^ k := by
    have : ∀ k ∈ Finset.range (Q + 1), p * (1 - p) ^ Q ≤ p * (1 - p) ^ k := by
      intro k hk
      have hk' : k ≤ Q := by simp at hk; omega
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 hk') hp0
    have := Finset.sum_le_sum this
    simpa using this
  have hgeo : ∑ k ∈ Finset.range (Q + 1), p * (1 - p) ^ k = 1 - (1 - p) ^ (Q + 1) := by
    rw [← Finset.mul_sum]
    have := geom_sum_mul (1 - p) (Q + 1)
    have h2 : (∑ i ∈ Finset.range (Q + 1), (1 - p) ^ i) * (1 - p - 1)
        = (1 - p) ^ (Q + 1) - 1 := this
    nlinarith
  have hpow : 0 ≤ (1 - p) ^ (Q + 1) := pow_nonneg hq0 _
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Counting form: pairs (a,b) in `W` followed by `Q` independent trials `x` (each a full point)
none of which lands in `W` at the same `a`. -/
theorem count_bound {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (W : A → B → Prop) (Q : ℕ) :
    prob (fun p : (A × B) × (Fin Q → A × B) =>
        W p.1.1 p.1.2 ∧ ∀ q, ¬ W p.1.1 (p.2 q).2) ≤ 1 / ((Q : ℝ) + 1) := by
  classical
  let n : A → ℕ := fun a => (Finset.univ.filter fun b => W a b).card
  have hcard : (Finset.univ.filter (fun p : (A × B) × (Fin Q → A × B) =>
        W p.1.1 p.1.2 ∧ ∀ q, ¬ W p.1.1 (p.2 q).2)).card
      = ∑ a : A, n a * (Fintype.card A * (Fintype.card B - n a)) ^ Q := by
    have : (Finset.univ.filter (fun p : (A × B) × (Fin Q → A × B) =>
        W p.1.1 p.1.2 ∧ ∀ q, ¬ W p.1.1 (p.2 q).2))
      = (Finset.univ : Finset A).biUnion (fun a =>
          ((Finset.univ.filter fun b => W a b).image (fun b => (a, b))) ×ˢ
            Fintype.piFinset (fun _ : Fin Q =>
              (Finset.univ : Finset A) ×ˢ (Finset.univ.filter fun b => ¬ W a b))) := by
      ext ⟨⟨a, b⟩, f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, Finset.mem_image, Fintype.mem_piFinset]
      constructor
      · intro h
        exact ⟨a, ⟨b, h.1, rfl⟩, h.2⟩
      · rintro ⟨a', ⟨b', hb, e⟩, h⟩
        cases e
        exact ⟨hb, h⟩
    rw [this, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_product, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
      rw [Fintype.card_piFinset]
      have hc : (Finset.univ.filter fun b => ¬ W a b).card = Fintype.card B - n a := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset B)) (p := fun b => W a b)
        rw [Finset.card_univ] at this
        simp only [n]
        omega
      simp [hc, n]
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨⟨a, b⟩, f⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_image] at h1 h2
      obtain ⟨⟨_, _, e1⟩, _⟩ := h1
      obtain ⟨⟨_, _, e2⟩, _⟩ := h2
      exact hxy ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
  unfold prob
  convert_to ((∑ a : A, n a * (Fintype.card A * (Fintype.card B - n a)) ^ Q : ℕ) : ℝ) /
    (Fintype.card ((A × B) × (Fin Q → A × B)) : ℝ) ≤ 1 / ((Q : ℝ) + 1)
  · congr 1
    exact_mod_cast (by convert hcard)
  have hA : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hB : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have htot : (Fintype.card ((A × B) × (Fin Q → A × B)) : ℝ)
      = (Fintype.card A : ℝ) * Fintype.card B * ((Fintype.card A : ℝ) * Fintype.card B) ^ Q := by
    simp [Fintype.card_prod]
  rw [htot, div_le_iff₀ (by positivity)]
  push_cast
  have key : ∀ a : A, (n a : ℝ) * ((Fintype.card A : ℝ) * ((Fintype.card B - n a : ℕ) : ℝ)) ^ Q
      ≤ 1 / ((Q : ℝ) + 1) * ((Fintype.card B : ℝ) * ((Fintype.card A : ℝ) * Fintype.card B) ^ Q) := by
    intro a
    have hn : n a ≤ Fintype.card B := Finset.card_le_univ _
    set p : ℝ := (n a : ℝ) / Fintype.card B with hp
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      rw [hp, div_le_one hB]; exact_mod_cast hn
    have h1 : (n a : ℝ) = p * Fintype.card B := by rw [hp]; field_simp
    have h2 : ((Fintype.card B - n a : ℕ) : ℝ) = (1 - p) * Fintype.card B := by
      rw [Nat.cast_sub hn, h1]; ring
    rw [h2, h1]
    have := p_mul_pow p hp0 hp1 Q
    have e : p * (Fintype.card B : ℝ) * ((Fintype.card A : ℝ) * ((1 - p) * Fintype.card B)) ^ Q
        = (p * (1 - p) ^ Q) * ((Fintype.card B : ℝ) * ((Fintype.card A : ℝ) * Fintype.card B) ^ Q) := by
      rw [show (Fintype.card A : ℝ) * ((1 - p) * Fintype.card B)
          = (1 - p) * ((Fintype.card A : ℝ) * Fintype.card B) by ring, mul_pow]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have := Finset.sum_le_sum (s := Finset.univ) (fun a _ => key a)
  refine this.trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ]
  ring

end SuccinctArgOWF.Kilian.Dev.Prob

namespace SuccinctArgOWF.Kilian.Dev.Prob

open SuccinctArgOWF.Kilian

/-- `prob` is invariant under bijections of the sample space. -/
theorem prob_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (E : Y → Prop) :
    prob (fun x => E (e x)) = prob E := by
  classical
  unfold prob
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (by simp)

theorem prob_congr {X : Type} [Fintype X] (E F : X → Prop) (h : ∀ x, E x ↔ F x) :
    prob E = prob F := by
  have : E = F := funext fun x => propext (h x)
  rw [this]

/-- Averaging a bound over an independent first coordinate. -/
theorem prob_prod_le {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (E : X × Y → Prop) (c : ℝ) (h : ∀ x, prob (fun y => E (x, y)) ≤ c) : prob E ≤ c := by
  classical
  have hX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hsum : (Finset.univ.filter E).card = ∑ x : X, (Finset.univ.filter fun y => E (x, y)).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  unfold prob at h ⊢
  rw [hsum, Fintype.card_prod]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have : ∀ x : X, ((Finset.univ.filter fun y => E (x, y)).card : ℝ) ≤ c * Fintype.card Y := by
    intro x
    have := h x
    rwa [div_le_iff₀ hY] at this
  have := Finset.sum_le_sum (s := Finset.univ) (fun x _ => this x)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  nlinarith

end SuccinctArgOWF.Kilian.Dev.Prob

namespace SuccinctArgOWF.Kilian

open Dev.Prob

theorem chk_claim_5_6_1 :
    ∀ (Ci Co : ICommit) (J : ℕ → ℕ → ℕ × ℕ) (d : ℕ),
      1 ≤ Ci.ℓ → 1 ≤ Co.ℓ → Co.N = d → Ci.LocalVer d J →
      ∀ (t : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ A : Adv, A.RunsWithin t [] (Set.range (constr53 Ci Co J).selSched) →
      ∀ i : ℕ, 1 ≤ i → i < Ci.ℓ →
        prob (eventF Ci Co J A t (capQ Ci.ℓ ε) i) ≤ 1 / ((capQ Ci.ℓ ε : ℝ) + 1) := by
  intro Ci Co J d _ _ _ _ t ε _ _ A _ i _ _
  classical
  generalize capQ Ci.ℓ ε = Q
  have hne : Nonempty (constr53 Ci Co J).Coins := by
    exact ⟨fun j => ⟨((constr53 Ci Co J).R_ne j).choose, ((constr53 Ci Co J).R_ne j).choose_spec⟩⟩
  unfold eventF ExtrSpace
  refine prob_prod_le _ _ fun ω => ?_
  let P : Fin (constr53 Ci Co J).ℓ → Prop := fun k => k.1 < i * Co.ℓ
  let e := Equiv.piEquivPiSubtypeProd P (fun k => ↥((constr53 Ci Co J).R k))
  have hA : Nonempty ((k : {k // P k}) → ↥((constr53 Ci Co J).R k.1)) :=
    ⟨fun k => hne.some k.1⟩
  have hB : Nonempty ((k : {k // ¬ P k}) → ↥((constr53 Ci Co J).R k.1)) :=
    ⟨fun k => hne.some k.1⟩
  have key := count_bound (A := (k : {k // P k}) → ↥((constr53 Ci Co J).R k.1))
    (B := (k : {k // ¬ P k}) → ↥((constr53 Ci Co J).R k.1))
    (fun a b => hybWin Ci Co J Ci.ℓ A t ω (e.symm (a, b))) Q
  refine le_trans (le_of_eq ?_) key
  let e' : (constr53 Ci Co J).Coins × (Fin Q → (constr53 Ci Co J).Coins) ≃ _ :=
    Equiv.prodCongr e (Equiv.arrowCongr (Equiv.refl (Fin Q)) e)
  rw [← prob_equiv e']
  refine prob_congr _ _ fun x => ?_
  obtain ⟨s, f⟩ := x
  have h1 : e.symm ((e s).1, (e s).2) = s := e.symm_apply_apply s
  have h2 : ∀ q, e.symm ((e s).1, (e (f q)).2) = mixCoins Ci Co J i s (f q) := by
    intro q
    funext k
    by_cases hk : k.1 < i * Co.ℓ
    · simp [e, P, mixCoins, Equiv.piEquivPiSubtypeProd_symm_apply, hk]
    · simp [e, P, mixCoins, Equiv.piEquivPiSubtypeProd_symm_apply, hk]
  simp only [e', Equiv.prodCongr_apply, Prod.map, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.coe_refl, Function.comp_apply, id_eq, h1, h2]

end SuccinctArgOWF.Kilian
end

theorem solution : type_of% @SuccinctArgOWF.Kilian.chk_claim_5_6_1 := @SuccinctArgOWF.Kilian.chk_claim_5_6_1
