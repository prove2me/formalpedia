-- Prove2me | solution 1 for AlmostKing.Query.theorem_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:15:20.974743+00:00
-- url     : https://prove2.me/submissions/fd330ccf-3131-4e7f-9ff5-09a89995b4e0

import Mathlib
import Definitions.hex_be.hex_c7.Def_AlmostKing_Query_Regularity
open Classical
namespace AlmostKing.Query.T12
noncomputable def pairEnergy {V : Type*} (D : Digraph V) {k : ℕ} (g : Fin k → Finset V) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else
    (edgeCount D.Adj (g i) (g j) : ℝ) ^ 2 / (((g i).card : ℝ) * (g j).card)
noncomputable def famEnergy {V : Type*} (D : Digraph V) (𝒜 ℬ : Finset (Finset V)) : ℝ :=
  ∑ a ∈ 𝒜, ∑ b ∈ ℬ, (edgeCount D.Adj a b : ℝ) ^ 2 / ((a.card : ℝ) * b.card)
structure GoodFam {V : Type*} (X0 : Finset V) (𝒜 : Finset (Finset V)) (ℓ' : ℕ) (β : ℝ) (ℓ : ℕ) : Prop where
  sub : ∀ a ∈ 𝒜, a ⊆ X0
  card : ∀ a ∈ 𝒜, a.card = ℓ'
  disj : (𝒜 : Set (Finset V)).PairwiseDisjoint id
  cover : ((X0 \ 𝒜.sup id).card : ℝ) ≤ β * ℓ
  ne : 𝒜.Nonempty
lemma pe_ec_eq {V : Type*} (E : V → V → Prop) (X Y : Finset V) :
    (edgeCount E X Y : ℝ) = ∑ x ∈ X, ∑ y ∈ Y, if E x y then (1 : ℝ) else 0 := by
  unfold edgeCount crossing
  rw [Finset.card_filter, ← Finset.sum_product']
  push_cast
  rfl
lemma pe_ec_split_left {V : Type*} (E : V → V → Prop) {X X' : Finset V} (Y : Finset V)
    (hX : X' ⊆ X) : (edgeCount E X Y : ℝ) = edgeCount E X' Y + edgeCount E (X \ X') Y := by
  rw [pe_ec_eq, pe_ec_eq, pe_ec_eq, ← Finset.sum_sdiff hX]; ring
lemma pe_ec_split_right {V : Type*} (E : V → V → Prop) (X : Finset V) {Y Y' : Finset V}
    (hY : Y' ⊆ Y) : (edgeCount E X Y : ℝ) = edgeCount E X Y' + edgeCount E X (Y \ Y') := by
  rw [pe_ec_eq, pe_ec_eq, pe_ec_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by rw [← Finset.sum_sdiff hY]; ring)
lemma pe_ec_split {V : Type*} (E : V → V → Prop) {X X' Y Y' : Finset V}
    (hX : X' ⊆ X) (hY : Y' ⊆ Y) :
    (edgeCount E X Y : ℝ) = edgeCount E X' Y' + edgeCount E (X \ X') Y + edgeCount E X' (Y \ Y') := by
  rw [pe_ec_split_left E Y hX, pe_ec_split_right E X' hY]; ring
lemma pe_ec_mono {V : Type*} (E : V → V → Prop) {X X' Y Y' : Finset V}
    (hX : X' ⊆ X) (hY : Y' ⊆ Y) : edgeCount E X' Y' ≤ edgeCount E X Y := by
  unfold edgeCount crossing
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hX hY))
lemma pe_ec_nonneg {V : Type*} (E : V → V → Prop) (X Y : Finset V) :
    (0 : ℝ) ≤ edgeCount E X Y := Nat.cast_nonneg _
lemma pe_ec_DH {V : Type*} (D : Digraph V) (H : SimpleGraph V) (hDH : ∀ u v, D.Adj u v → H.Adj u v)
    (X Y : Finset V) : edgeCount D.Adj X Y ≤ edgeCount H.Adj X Y := by
  unfold edgeCount crossing
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun e _ h => hDH _ _ h))
lemma pe_ec_fam {V : Type*} (E : V → V → Prop) (𝒜 ℬ : Finset (Finset V))
    (h𝒜 : (𝒜 : Set (Finset V)).PairwiseDisjoint id) (hℬ : (ℬ : Set (Finset V)).PairwiseDisjoint id) :
    ∑ a ∈ 𝒜, ∑ b ∈ ℬ, (edgeCount E a b : ℝ) = edgeCount E (𝒜.sup id) (ℬ.sup id) := by
  rw [pe_ec_eq, Finset.sup_eq_biUnion, Finset.sup_eq_biUnion, Finset.sum_biUnion h𝒜]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm, Finset.sum_biUnion hℬ]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [pe_ec_eq, Finset.sum_comm]
  rfl
lemma pe_card_fam {V : Type*} (𝒜 : Finset (Finset V)) (ℓ' : ℕ) (hc : ∀ a ∈ 𝒜, a.card = ℓ')
    (h𝒜 : (𝒜 : Set (Finset V)).PairwiseDisjoint id) : (𝒜.sup id).card = 𝒜.card * ℓ' := by
  rw [Finset.sup_eq_biUnion, Finset.card_biUnion h𝒜]
  simp only [id]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
lemma pe_pad {V : Type} [Fintype V] (D : Digraph V) (H : SimpleGraph V) (μ p : ℝ) (hp : 0 < p)
    (hμ : 0 ≤ μ) (hH : IsUpperUniform H μ p) (hD : IsOrientation H D)
    (X0 Y0 : Finset V) (hdisj : Disjoint X0 Y0)
    (hX0 : μ * Fintype.card V + 1 ≤ (X0.card : ℝ)) (hY0 : μ * Fintype.card V + 1 ≤ (Y0.card : ℝ))
    (S T : Finset V) (hS : S ⊆ X0) (hT : T ⊆ Y0) :
    (edgeCount D.Adj S T : ℝ) ≤ (1 + μ) * p * max (S.card : ℝ) (μ * Fintype.card V + 1)
      * max (T.card : ℝ) (μ * Fintype.card V + 1) := by
  set c := μ * (Fintype.card V : ℝ) with hc
  have hc0 : 0 ≤ c := mul_nonneg hμ (Nat.cast_nonneg _)
  have hceil : (⌈c⌉₊ : ℝ) ≤ c + 1 := (Nat.ceil_lt_add_one hc0).le
  have hceil2 : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  have hsX : max S.card ⌈c⌉₊ ≤ X0.card := by
    refine max_le (Finset.card_le_card hS) ?_
    exact_mod_cast hceil.trans hX0
  have htY : max T.card ⌈c⌉₊ ≤ Y0.card := by
    refine max_le (Finset.card_le_card hT) ?_
    exact_mod_cast hceil.trans hY0
  obtain ⟨S', hSS', hS'X, hS'c⟩ := Finset.exists_subsuperset_card_eq hS (le_max_left _ _) hsX
  obtain ⟨T', hTT', hT'Y, hT'c⟩ := Finset.exists_subsuperset_card_eq hT (le_max_left _ _) htY
  have hS'r : (S'.card : ℝ) ≤ max (S.card : ℝ) (c + 1) := by
    rw [hS'c, Nat.cast_max]; exact max_le_max le_rfl hceil
  have hT'r : (T'.card : ℝ) ≤ max (T.card : ℝ) (c + 1) := by
    rw [hT'c, Nat.cast_max]; exact max_le_max le_rfl hceil
  have hS'b : c ≤ (S'.card : ℝ) := by
    rw [hS'c, Nat.cast_max]; exact hceil2.trans (le_max_right _ _)
  have hT'b : c ≤ (T'.card : ℝ) := by
    rw [hT'c, Nat.cast_max]; exact hceil2.trans (le_max_right _ _)
  have h1 : (edgeCount D.Adj S T : ℝ) ≤ edgeCount D.Adj S' T' := by exact_mod_cast pe_ec_mono _ hSS' hTT'
  have h2 : (edgeCount D.Adj S' T' : ℝ) ≤ edgeCount H.Adj S' T' := by
    exact_mod_cast pe_ec_DH D H hD.2.1 S' T'
  have h3 := hH S' T' (Finset.disjoint_of_subset_left hS'X (Finset.disjoint_of_subset_right hT'Y hdisj))
    hS'b hT'b
  have hk : 0 ≤ (1 + μ) * p := by positivity
  calc (edgeCount D.Adj S T : ℝ) ≤ (1 + μ) * p * S'.card * T'.card := h1.trans (h2.trans h3)
    _ ≤ (1 + μ) * p * max (S.card : ℝ) (c + 1) * max (T.card : ℝ) (c + 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hS'r hk) hT'r (Nat.cast_nonneg _)
        exact mul_nonneg hk ((Nat.cast_nonneg _).trans (le_max_left _ _))
lemma pe_defect {ι : Type*} (I J : Finset ι) (f : ι → ℝ) (hJI : J ⊆ I) (hJ : J.Nonempty) :
    (∑ s ∈ I, f s) ^ 2 / I.card + (∑ s ∈ J, f s - J.card * (∑ s ∈ I, f s) / I.card) ^ 2 / J.card
      ≤ ∑ s ∈ I, f s ^ 2 := by
  have hIc : (0 : ℝ) < I.card := by exact_mod_cast (hJ.mono hJI).card_pos
  have hJc : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  set m := (∑ s ∈ I, f s) / I.card with hm
  have key : ∑ s ∈ I, (f s - m) ^ 2 = ∑ s ∈ I, f s ^ 2 - (∑ s ∈ I, f s) ^ 2 / I.card := by
    have : ∑ s ∈ I, (f s - m) ^ 2 = ∑ s ∈ I, f s ^ 2 - 2 * m * ∑ s ∈ I, f s + I.card * m ^ 2 := by
      rw [Finset.sum_congr rfl (fun s _ => (by ring : (f s - m) ^ 2 = f s ^ 2 - 2 * m * f s + m ^ 2)),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [this, hm]; field_simp; ring
  have hsub : ∑ s ∈ J, (f s - m) ^ 2 ≤ ∑ s ∈ I, (f s - m) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hJI (fun _ _ _ => sq_nonneg _)
  have hcs := sq_sum_le_card_mul_sum_sq (s := J) (f := fun s => f s - m)
  have hJsum : ∑ s ∈ J, (f s - m) = ∑ s ∈ J, f s - J.card * (∑ s ∈ I, f s) / I.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm]; ring
  rw [hJsum] at hcs
  have : (∑ s ∈ J, f s - J.card * (∑ s ∈ I, f s) / I.card) ^ 2 / J.card ≤ ∑ s ∈ J, (f s - m) ^ 2 := by
    rw [div_le_iff₀ hJc]; linarith
  linarith
lemma pe_dens (e e' a a' b b' p β ℓ c : ℝ) (hc : 0 < c) (hp : 0 ≤ p) (hβ : 0 ≤ β)
    (he'0 : 0 ≤ e') (he' : e' ≤ e) (hee : e - e' ≤ 4 * p * β * ℓ ^ 2) (he2 : e ≤ 2 * p * a * b)
    (ha' : 0 < a') (haa : a' ≤ a) (hb' : 0 < b') (hbb : b' ≤ b) (haℓ : a ≤ ℓ) (hbℓ : b ≤ ℓ)
    (hda : a - a' ≤ β * ℓ) (hdb : b - b' ≤ β * ℓ) (hca : c * ℓ ≤ a') (hcb : c * ℓ ≤ b') :
    |e' / (a' * b') - e / (a * b)| ≤ 4 * p * β / c ^ 2 := by
  have ha : 0 < a := ha'.trans_le haa
  have hb : 0 < b := hb'.trans_le hbb
  have hℓ : 0 < ℓ := ha.trans_le haℓ
  have hab' : 0 < a' * b' := mul_pos ha' hb'
  have hab : 0 < a * b := mul_pos ha hb
  have hcℓ : c ^ 2 * ℓ ^ 2 ≤ a' * b' := by
    have := mul_le_mul hca hcb (by positivity) ha'.le
    nlinarith
  have hcℓpos : 0 < c ^ 2 * ℓ ^ 2 := by positivity
  have he0 : 0 ≤ e := he'0.trans he'
  have hsub : a' * b' ≤ a * b := mul_le_mul haa hbb hb'.le ha.le
  have hq : e / (a * b) ≤ e / (a' * b') := div_le_div_of_nonneg_left he0 hab' hsub
  have hfrac : 4 * p * β * ℓ ^ 2 / (a' * b') ≤ 4 * p * β / c ^ 2 := by
    rw [div_le_div_iff₀ hab' (by positivity)]
    have : 0 ≤ 4 * p * β := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcℓ this]
  rw [abs_le]
  constructor
  · have h1 : (e - 4 * p * β * ℓ ^ 2) / (a' * b') ≤ e' / (a' * b') :=
      div_le_div_of_nonneg_right (by linarith) hab'.le
    rw [sub_div] at h1
    linarith
  · have h1 : e' / (a' * b') ≤ e / (a' * b') := div_le_div_of_nonneg_right he' hab'.le
    have hdiff : a * b - a' * b' ≤ 2 * β * ℓ ^ 2 := by
      have e1 : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
      have e2 : a * (b - b') ≤ ℓ * (β * ℓ) :=
        mul_le_mul haℓ hdb (by linarith) hℓ.le
      have e3 : b' * (a - a') ≤ ℓ * (β * ℓ) :=
        mul_le_mul (hbb.trans hbℓ) hda (by linarith) hℓ.le
      nlinarith
    have hd2 : e / (a * b) ≤ 2 * p := by
      rw [div_le_iff₀ hab]; linarith
    have hkey : e / (a' * b') - e / (a * b) = e / (a * b) * ((a * b - a' * b') / (a' * b')) := by
      field_simp
    have hr : (a * b - a' * b') / (a' * b') ≤ 2 * β / c ^ 2 := by
      rw [div_le_div_iff₀ hab' (by positivity)]
      have : 0 ≤ 2 * β := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hcℓ this]
    have hr0 : 0 ≤ (a * b - a' * b') / (a' * b') := div_nonneg (by linarith) hab'.le
    have : e / (a * b) * ((a * b - a' * b') / (a' * b')) ≤ 2 * p * (2 * β / c ^ 2) :=
      mul_le_mul hd2 hr hr0 (by positivity)
    have : 2 * p * (2 * β / c ^ 2) = 4 * p * β / c ^ 2 := by ring
    linarith
lemma pe_sq (E e p β ℓ : ℝ) (hE : 0 ≤ E) (he : 0 ≤ e) (hp : 0 ≤ p) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hℓ : 0 < ℓ) (hdiff : e - E ≤ 4 * p * β * ℓ ^ 2) (he2 : e ≤ 2 * p * ℓ ^ 2) :
    e ^ 2 / (ℓ * ℓ) - 16 * p ^ 2 * β * ℓ ^ 2 ≤ E ^ 2 / (ℓ * ℓ) := by
  have hℓ2 : 0 < ℓ * ℓ := mul_pos hℓ hℓ
  have key : e ^ 2 - 16 * p ^ 2 * β * ℓ ^ 4 ≤ E ^ 2 := by
    set x := 4 * p * β * ℓ ^ 2 with hx
    have hx0 : 0 ≤ x := by positivity
    rcases le_total x e with h | h
    · have h1 : e - x ≤ E := by linarith
      have h2 : (e - x) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      have h3 : 2 * e * x ≤ 16 * p ^ 2 * β * ℓ ^ 4 := by
        have : 2 * e * x ≤ 2 * (2 * p * ℓ ^ 2) * x := by
          apply mul_le_mul_of_nonneg_right _ hx0; linarith
        calc 2 * e * x ≤ 2 * (2 * p * ℓ ^ 2) * x := this
          _ = 16 * p ^ 2 * β * ℓ ^ 4 := by rw [hx]; ring
      nlinarith
    · have h1 : e ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ he h 2
      have h2 : x ^ 2 ≤ 16 * p ^ 2 * β * ℓ ^ 4 := by
        rw [hx]
        have : β ^ 2 ≤ β := by nlinarith
        have h16 : 0 ≤ 16 * p ^ 2 * ℓ ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h16]
      nlinarith [sq_nonneg E]
  have h16 : 16 * p ^ 2 * β * ℓ ^ 2 = 16 * p ^ 2 * β * ℓ ^ 4 / (ℓ * ℓ) := by
    field_simp
  rw [h16, ← sub_div]
  exact div_le_div_of_nonneg_right key hℓ2.le
lemma pe_fam_formula {V : Type*} (D : Digraph V) (𝒜 ℬ : Finset (Finset V)) (ℓ' : ℕ)
    (h𝒜 : ∀ a ∈ 𝒜, a.card = ℓ') (hℬ : ∀ b ∈ ℬ, b.card = ℓ') :
    famEnergy D 𝒜 ℬ = (∑ s ∈ 𝒜 ×ˢ ℬ, (edgeCount D.Adj s.1 s.2 : ℝ) ^ 2) / ((ℓ' : ℝ) * ℓ') := by
  unfold famEnergy
  rw [Finset.sum_product, Finset.sum_div]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [h𝒜 a ha, hℬ b hb]
lemma pe_sum_fam {V : Type*} (E : V → V → Prop) (𝒜 ℬ : Finset (Finset V))
    (h𝒜 : (𝒜 : Set (Finset V)).PairwiseDisjoint id) (hℬ : (ℬ : Set (Finset V)).PairwiseDisjoint id) :
    ∑ s ∈ 𝒜 ×ˢ ℬ, (edgeCount E s.1 s.2 : ℝ) = edgeCount E (𝒜.sup id) (ℬ.sup id) := by
  rw [Finset.sum_product]; exact pe_ec_fam E 𝒜 ℬ h𝒜 hℬ
lemma pe_sup_sub {V : Type*} (X0 : Finset V) (𝒜 : Finset (Finset V)) (h : ∀ a ∈ 𝒜, a ⊆ X0) :
    𝒜.sup id ⊆ X0 := Finset.sup_le (fun a ha => h a ha)
lemma pe_common {V : Type} [Fintype V] (D : Digraph V) (H : SimpleGraph V)
    (μ p β : ℝ) (hp : 0 < p) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hH : IsUpperUniform H μ p) (hD : IsOrientation H D)
    (X0 Y0 : Finset V) (hdisj : Disjoint X0 Y0) (ℓ : ℕ) (hX0 : X0.card = ℓ) (hY0 : Y0.card = ℓ)
    (hℓ : μ * Fintype.card V + 1 ≤ β * ℓ)
    (𝒜 ℬ : Finset (Finset V)) (ℓ' : ℕ) (hℓ' : 0 < ℓ')
    (h𝒜 : GoodFam X0 𝒜 ℓ' β ℓ) (hℬ : GoodFam Y0 ℬ ℓ' β ℓ) :
    (0 : ℝ) < ℓ ∧ (edgeCount D.Adj X0 Y0 : ℝ) ≤ 2 * p * (ℓ : ℝ) * ℓ ∧
    (edgeCount D.Adj X0 Y0 : ℝ) - edgeCount D.Adj (𝒜.sup id) (ℬ.sup id) ≤ 4 * p * β * (ℓ : ℝ) ^ 2 ∧
    (ℓ : ℝ) - β * ℓ ≤ ((𝒜.sup id).card : ℝ) ∧ (ℓ : ℝ) - β * ℓ ≤ ((ℬ.sup id).card : ℝ) ∧
    ((𝒜.sup id).card : ℝ) ≤ ℓ ∧ ((ℬ.sup id).card : ℝ) ≤ ℓ ∧
    (edgeCount D.Adj X0 Y0 : ℝ) ^ 2 / ((ℓ : ℝ) * ℓ) - 16 * p ^ 2 * β * (ℓ : ℝ) ^ 2 ≤
      (edgeCount D.Adj (𝒜.sup id) (ℬ.sup id) : ℝ) ^ 2 /
        (((𝒜.sup id).card : ℝ) * (ℬ.sup id).card) := by
  set N := (Fintype.card V : ℝ)
  have hN : 0 ≤ μ * N := mul_nonneg hμ.le (Nat.cast_nonneg _)
  have hβℓ1 : 1 ≤ β * ℓ := by linarith
  have hℓpos : (0 : ℝ) < ℓ := by
    by_contra h; push Not at h
    have : β * ℓ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le h
    linarith
  have hβℓℓ : β * ℓ ≤ ℓ := by
    have := mul_le_mul_of_nonneg_right (hβ1.trans (by norm_num : (1:ℝ)/4 ≤ 1)) hℓpos.le
    linarith
  have hX0r : μ * N + 1 ≤ (X0.card : ℝ) := by rw [hX0]; linarith
  have hY0r : μ * N + 1 ≤ (Y0.card : ℝ) := by rw [hY0]; linarith
  set U := 𝒜.sup id with hU
  set W := ℬ.sup id with hW
  have hUX : U ⊆ X0 := pe_sup_sub X0 𝒜 h𝒜.sub
  have hWY : W ⊆ Y0 := pe_sup_sub Y0 ℬ hℬ.sub
  have hUc : (U.card : ℝ) ≤ ℓ := by rw [← hX0]; exact_mod_cast Finset.card_le_card hUX
  have hWc : (W.card : ℝ) ≤ ℓ := by rw [← hY0]; exact_mod_cast Finset.card_le_card hWY
  have hUc2 : (ℓ : ℝ) - β * ℓ ≤ U.card := by
    have h1 := h𝒜.cover
    rw [Finset.card_sdiff_of_subset hUX, Nat.cast_sub (Finset.card_le_card hUX), hX0] at h1
    linarith
  have hWc2 : (ℓ : ℝ) - β * ℓ ≤ W.card := by
    have h1 := hℬ.cover
    rw [Finset.card_sdiff_of_subset hWY, Nat.cast_sub (Finset.card_le_card hWY), hY0] at h1
    linarith
  have pad := pe_pad D H μ p hp hμ.le hH hD X0 Y0 hdisj hX0r hY0r
  have hmax : ∀ x y : ℝ, x ≤ y → μ * N + 1 ≤ y → max x (μ * N + 1) ≤ y :=
    fun x y h1 h2 => max_le h1 h2
  have h1μ : 0 ≤ 1 + μ := by linarith
  have he2 : (edgeCount D.Adj X0 Y0 : ℝ) ≤ 2 * p * (ℓ : ℝ) * ℓ := by
    have h := pad X0 Y0 subset_rfl subset_rfl
    have ha := hmax (X0.card : ℝ) ℓ (by rw [hX0]) (by linarith)
    have hb := hmax (Y0.card : ℝ) ℓ (by rw [hY0]) (by linarith)
    calc (edgeCount D.Adj X0 Y0 : ℝ) ≤ (1 + μ) * p * ℓ * ℓ := by
          refine h.trans ?_
          apply mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb
            (by positivity) (by positivity)
      _ ≤ 2 * p * ℓ * ℓ := by
          apply mul_le_mul_of_nonneg_right _ hℓpos.le
          apply mul_le_mul_of_nonneg_right _ hℓpos.le
          exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  have hdiff : (edgeCount D.Adj X0 Y0 : ℝ) - edgeCount D.Adj U W ≤ 4 * p * β * (ℓ : ℝ) ^ 2 := by
    rw [pe_ec_split D.Adj hUX hWY]
    have hS : ((X0 \ U).card : ℝ) ≤ β * ℓ := h𝒜.cover
    have hT : ((Y0 \ W).card : ℝ) ≤ β * ℓ := hℬ.cover
    have e1 := pad (X0 \ U) Y0 Finset.sdiff_subset subset_rfl
    have e2 := pad U (Y0 \ W) hUX Finset.sdiff_subset
    have ha1 := hmax _ _ hS hℓ
    have hb1 := hmax (Y0.card : ℝ) ℓ (by rw [hY0]) (by linarith)
    have ha2 := hmax (U.card : ℝ) ℓ hUc (by linarith)
    have hb2 := hmax _ _ hT hℓ
    have k1 : (edgeCount D.Adj (X0 \ U) Y0 : ℝ) ≤ (1 + μ) * p * (β * ℓ) * ℓ :=
      e1.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by positivity)) hb1
        (by positivity) (by positivity))
    have k2 : (edgeCount D.Adj U (Y0 \ W) : ℝ) ≤ (1 + μ) * p * ℓ * (β * ℓ) :=
      e2.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by positivity)) hb2
        (by positivity) (by positivity))
    have hq : 0 ≤ p * β * ℓ * ℓ := by positivity
    have h2μ : 1 + μ ≤ 2 := by linarith
    have t1 : (1 + μ) * p * (β * ℓ) * ℓ ≤ 2 * (p * β * ℓ * ℓ) := by
      rw [show (1 + μ) * p * (β * ℓ) * ℓ = (1 + μ) * (p * β * ℓ * ℓ) by ring]
      exact mul_le_mul_of_nonneg_right h2μ hq
    have t2 : (1 + μ) * p * ℓ * (β * ℓ) ≤ 2 * (p * β * ℓ * ℓ) := by
      rw [show (1 + μ) * p * ℓ * (β * ℓ) = (1 + μ) * (p * β * ℓ * ℓ) by ring]
      exact mul_le_mul_of_nonneg_right h2μ hq
    have hsq : 4 * p * β * (ℓ : ℝ) ^ 2 = 4 * (p * β * ℓ * ℓ) := by ring
    rw [hsq]
    linarith
  refine ⟨hℓpos, he2, hdiff, hUc2, hWc2, hUc, hWc, ?_⟩
  have hβℓ4 : β * ℓ ≤ 1 / 4 * ℓ := mul_le_mul_of_nonneg_right hβ1 hℓpos.le
  have hUpos : (0 : ℝ) < U.card := by linarith
  have hWpos : (0 : ℝ) < W.card := by linarith
  have hUW : (U.card : ℝ) * W.card ≤ ℓ * ℓ := mul_le_mul hUc hWc hWpos.le hℓpos.le
  have hE0 : (0 : ℝ) ≤ edgeCount D.Adj U W := Nat.cast_nonneg _
  have hsq := pe_sq (edgeCount D.Adj U W) (edgeCount D.Adj X0 Y0) p β ℓ hE0 (Nat.cast_nonneg _)
    hp.le hβ.le (by linarith) hℓpos hdiff (by rw [sq]; linarith)
  refine hsq.trans ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hUpos hWpos) hUW
theorem pair_energy_base {V : Type} [Fintype V] (D : Digraph V) (H : SimpleGraph V)
    (μ p β : ℝ) (hp : 0 < p) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hH : IsUpperUniform H μ p) (hD : IsOrientation H D)
    (X0 Y0 : Finset V) (hdisj : Disjoint X0 Y0) (ℓ : ℕ) (hX0 : X0.card = ℓ) (hY0 : Y0.card = ℓ)
    (hℓ : μ * Fintype.card V + 1 ≤ β * ℓ)
    (𝒜 ℬ : Finset (Finset V)) (ℓ' : ℕ) (hℓ' : 0 < ℓ')
    (h𝒜 : GoodFam X0 𝒜 ℓ' β ℓ) (hℬ : GoodFam Y0 ℬ ℓ' β ℓ) :
    (edgeCount D.Adj X0 Y0 : ℝ) ^ 2 / ((ℓ : ℝ) * ℓ) - 16 * p ^ 2 * β * (ℓ : ℝ) ^ 2 ≤
      famEnergy D 𝒜 ℬ := by
  obtain ⟨-, -, -, -, -, -, -, hc⟩ :=
    pe_common D H μ p β hp hμ hμ1 hβ hβ1 hH hD X0 Y0 hdisj ℓ hX0 hY0 hℓ 𝒜 ℬ ℓ' hℓ' h𝒜 hℬ
  refine hc.trans ?_
  rw [pe_fam_formula D 𝒜 ℬ ℓ' h𝒜.card hℬ.card, ← pe_sum_fam D.Adj 𝒜 ℬ h𝒜.disj hℬ.disj,
    pe_card_fam 𝒜 ℓ' h𝒜.card h𝒜.disj, pe_card_fam ℬ ℓ' hℬ.card hℬ.disj]
  have hA : (0 : ℝ) < 𝒜.card := by exact_mod_cast h𝒜.ne.card_pos
  have hB : (0 : ℝ) < ℬ.card := by exact_mod_cast hℬ.ne.card_pos
  have hl : (0 : ℝ) < ℓ' := by exact_mod_cast hℓ'
  have hcs := sq_sum_le_card_mul_sum_sq (s := 𝒜 ×ˢ ℬ)
    (f := fun s : Finset V × Finset V => (edgeCount D.Adj s.1 s.2 : ℝ))
  rw [Finset.card_product] at hcs
  push_cast at hcs ⊢
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hcs (le_of_lt (mul_pos hl hl))
  calc _ = (∑ s ∈ 𝒜 ×ˢ ℬ, (edgeCount D.Adj s.1 s.2 : ℝ)) ^ 2 * ((ℓ' : ℝ) * ℓ') := rfl
    _ ≤ _ := this
    _ = _ := by ring
lemma pe_refine_sdiff {V : Type*} (X0 X : Finset V) (𝒜 : Finset (Finset V)) (hX : X ⊆ X0)
    (hrefX : ∀ a ∈ 𝒜, a ⊆ X ∨ Disjoint a X) :
    X \ (𝒜.filter (· ⊆ X)).sup id ⊆ X0 \ 𝒜.sup id := by
  intro x hx
  rw [Finset.mem_sdiff] at hx ⊢
  refine ⟨hX hx.1, fun hxU => hx.2 ?_⟩
  obtain ⟨a, ha, hxa⟩ := Finset.mem_sup.1 hxU
  rcases hrefX a ha with h | h
  · exact Finset.mem_sup.2 ⟨a, Finset.mem_filter.2 ⟨ha, h⟩, hxa⟩
  · exact absurd hx.1 (Finset.disjoint_left.1 h hxa)
lemma pe_algebra (S E i j w : ℝ) (hi : 0 < i) (hj : 0 < j) (hw : 0 < w) :
    ((E ^ 2 / i) + (S - j * E / i) ^ 2 / j) / w =
      E ^ 2 / (i * w) + (j * w) * (S / (j * w) - E / (i * w)) ^ 2 := by
  field_simp
lemma pe_dev (x y x' y' a : ℝ) (h : a < |x - y|) (h1 : |x - x'| ≤ a / 4)
    (h2 : |y - y'| ≤ a / 4) : a / 2 ≤ |x' - y'| := by
  have := abs_sub_abs_le_abs_sub (x - y) (x' - y')
  have h3 : |(x - y) - (x' - y')| ≤ |x - x'| + |y - y'| := by
    rw [show (x - y) - (x' - y') = (x - x') + -(y - y') by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith
set_option maxHeartbeats 1000000 in
theorem pair_energy_gain {V : Type} [Fintype V] (D : Digraph V) (H : SimpleGraph V)
    (μ p α β : ℝ) (hp : 0 < p) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hα : 0 < α) (hα2 : α ≤ 1 / 2)
    (hβ : 0 < β) (hβα : β ≤ α ^ 5 / 2048)
    (hH : IsUpperUniform H μ p) (hD : IsOrientation H D)
    (X0 Y0 : Finset V) (hdisj : Disjoint X0 Y0) (ℓ : ℕ) (hX0 : X0.card = ℓ) (hY0 : Y0.card = ℓ)
    (hℓ : μ * Fintype.card V + 1 ≤ β * ℓ)
    (𝒜 ℬ : Finset (Finset V)) (ℓ' : ℕ) (hℓ' : 0 < ℓ')
    (h𝒜 : GoodFam X0 𝒜 ℓ' β ℓ) (hℬ : GoodFam Y0 ℬ ℓ' β ℓ)
    (X Y : Finset V) (hX : X ⊆ X0) (hY : Y ⊆ Y0)
    (hXc : α * ℓ < (X.card : ℝ)) (hYc : α * ℓ < (Y.card : ℝ))
    (hdev : α * p < |density D.Adj X Y - density D.Adj X0 Y0|)
    (hrefX : ∀ a ∈ 𝒜, a ⊆ X ∨ Disjoint a X) (hrefY : ∀ b ∈ ℬ, b ⊆ Y ∨ Disjoint b Y) :
    (edgeCount D.Adj X0 Y0 : ℝ) ^ 2 / ((ℓ : ℝ) * ℓ) - 16 * p ^ 2 * β * (ℓ : ℝ) ^ 2
        + α ^ 4 * p ^ 2 * (ℓ : ℝ) ^ 2 / 16 ≤
      famEnergy D 𝒜 ℬ := by
  have hα1 : α ≤ 1 := by linarith
  have hα5 : α ^ 5 ≤ α ^ 3 / 4 := by
    have : α ^ 2 ≤ 1 / 4 := by nlinarith
    have h3 : 0 ≤ α ^ 3 := by positivity
    nlinarith
  have hβα3 : 64 * β ≤ α ^ 3 := by nlinarith
  have hα3 : α ^ 3 ≤ α := by
    have : α ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hβα1 : 2 * β ≤ α := by nlinarith
  have hβ1 : β ≤ 1 / 4 := by nlinarith
  obtain ⟨hℓpos, he2, hdiff, hUc2, hWc2, hUc, hWc, hc⟩ :=
    pe_common D H μ p β hp hμ hμ1 hβ hβ1 hH hD X0 Y0 hdisj ℓ hX0 hY0 hℓ 𝒜 ℬ ℓ' hℓ' h𝒜 hℬ
  set N := (Fintype.card V : ℝ)
  have hN : 0 ≤ μ * N := mul_nonneg hμ.le (Nat.cast_nonneg _)
  have hβℓℓ : β * ℓ ≤ ℓ := by nlinarith
  have hX0r : μ * N + 1 ≤ (X0.card : ℝ) := by rw [hX0]; linarith
  have hY0r : μ * N + 1 ≤ (Y0.card : ℝ) := by rw [hY0]; linarith
  have pad := pe_pad D H μ p hp hμ.le hH hD X0 Y0 hdisj hX0r hY0r
  set U := 𝒜.sup id with hU
  set W := ℬ.sup id with hW
  set 𝒜X := 𝒜.filter (· ⊆ X) with h𝒜X
  set ℬY := ℬ.filter (· ⊆ Y) with hℬY
  set X' := 𝒜X.sup id with hX'
  set Y' := ℬY.sup id with hY'
  have hX'X : X' ⊆ X := Finset.sup_le (fun a ha => (Finset.mem_filter.1 ha).2)
  have hY'Y : Y' ⊆ Y := Finset.sup_le (fun a ha => (Finset.mem_filter.1 ha).2)
  have hsdX : X \ X' ⊆ X0 \ U := pe_refine_sdiff X0 X 𝒜 hX hrefX
  have hsdY : Y \ Y' ⊆ Y0 \ W := pe_refine_sdiff Y0 Y ℬ hY hrefY
  have hXX' : ((X \ X').card : ℝ) ≤ β * ℓ :=
    le_trans (by exact_mod_cast Finset.card_le_card hsdX) h𝒜.cover
  have hYY' : ((Y \ Y').card : ℝ) ≤ β * ℓ :=
    le_trans (by exact_mod_cast Finset.card_le_card hsdY) hℬ.cover
  have hXcard : (X.card : ℝ) - X'.card ≤ β * ℓ := by
    rw [Finset.card_sdiff_of_subset hX'X, Nat.cast_sub (Finset.card_le_card hX'X)] at hXX'; exact hXX'
  have hYcard : (Y.card : ℝ) - Y'.card ≤ β * ℓ := by
    rw [Finset.card_sdiff_of_subset hY'Y, Nat.cast_sub (Finset.card_le_card hY'Y)] at hYY'; exact hYY'
  have hXℓ : (X.card : ℝ) ≤ ℓ := by rw [← hX0]; exact_mod_cast Finset.card_le_card hX
  have hYℓ : (Y.card : ℝ) ≤ ℓ := by rw [← hY0]; exact_mod_cast Finset.card_le_card hY
  have hβℓα : β * ℓ ≤ α / 2 * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓpos.le
  have hX'big : α / 2 * ℓ ≤ (X'.card : ℝ) := by linarith
  have hY'big : α / 2 * ℓ ≤ (Y'.card : ℝ) := by linarith
  have hX'pos : (0 : ℝ) < X'.card := lt_of_lt_of_le (by positivity) hX'big
  have hY'pos : (0 : ℝ) < Y'.card := lt_of_lt_of_le (by positivity) hY'big
  have hX'le : (X'.card : ℝ) ≤ X.card := by exact_mod_cast Finset.card_le_card hX'X
  have hY'le : (Y'.card : ℝ) ≤ Y.card := by exact_mod_cast Finset.card_le_card hY'Y
  have hmax : ∀ x y : ℝ, x ≤ y → μ * N + 1 ≤ y → max x (μ * N + 1) ≤ y :=
    fun x y h1 h2 => max_le h1 h2
  have h1μ : 0 ≤ 1 + μ := by linarith
  have hβℓα' : β * ℓ ≤ α * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓpos.le
  have hαℓ : μ * N + 1 ≤ α * ℓ := by linarith
  have heXY : (edgeCount D.Adj X Y : ℝ) ≤ 2 * p * X.card * Y.card := by
    have h := pad X Y hX hY
    have ha := hmax (X.card : ℝ) X.card le_rfl (by linarith)
    have hb := hmax (Y.card : ℝ) Y.card le_rfl (by linarith)
    calc (edgeCount D.Adj X Y : ℝ) ≤ (1 + μ) * p * X.card * Y.card := by
          refine h.trans ?_
          apply mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb
            (by positivity) (by positivity)
      _ ≤ 2 * p * X.card * Y.card := by
          have : 0 ≤ p * X.card * Y.card := by positivity
          rw [show (1 + μ) * p * X.card * Y.card = (1 + μ) * (p * X.card * Y.card) by ring,
            show 2 * p * X.card * Y.card = 2 * (p * X.card * Y.card) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) this
  have hdiffXY : (edgeCount D.Adj X Y : ℝ) - edgeCount D.Adj X' Y' ≤ 4 * p * β * (ℓ : ℝ) ^ 2 := by
    rw [pe_ec_split D.Adj hX'X hY'Y]
    have e1 := pad (X \ X') Y (Finset.sdiff_subset.trans hX) hY
    have e2 := pad X' (Y \ Y') (hX'X.trans hX) (Finset.sdiff_subset.trans hY)
    have ha1 := hmax _ _ hXX' hℓ
    have hb1 := hmax (Y.card : ℝ) ℓ hYℓ (by linarith)
    have ha2 := hmax (X'.card : ℝ) ℓ (hX'le.trans hXℓ) (by linarith)
    have hb2 := hmax _ _ hYY' hℓ
    have k1 : (edgeCount D.Adj (X \ X') Y : ℝ) ≤ (1 + μ) * p * (β * ℓ) * ℓ :=
      e1.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by positivity)) hb1
        (by positivity) (by positivity))
    have k2 : (edgeCount D.Adj X' (Y \ Y') : ℝ) ≤ (1 + μ) * p * ℓ * (β * ℓ) :=
      e2.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by positivity)) hb2
        (by positivity) (by positivity))
    have hq : 0 ≤ p * β * ℓ * ℓ := by positivity
    have h2μ : 1 + μ ≤ 2 := by linarith
    have t1 : (1 + μ) * p * (β * ℓ) * ℓ ≤ 2 * (p * β * ℓ * ℓ) := by
      rw [show (1 + μ) * p * (β * ℓ) * ℓ = (1 + μ) * (p * β * ℓ * ℓ) by ring]
      exact mul_le_mul_of_nonneg_right h2μ hq
    have t2 : (1 + μ) * p * ℓ * (β * ℓ) ≤ 2 * (p * β * ℓ * ℓ) := by
      rw [show (1 + μ) * p * ℓ * (β * ℓ) = (1 + μ) * (p * β * ℓ * ℓ) by ring]
      exact mul_le_mul_of_nonneg_right h2μ hq
    have hsq : 4 * p * β * (ℓ : ℝ) ^ 2 = 4 * (p * β * ℓ * ℓ) := by ring
    rw [hsq]
    linarith
  have hXY'mono : (edgeCount D.Adj X' Y' : ℝ) ≤ edgeCount D.Adj X Y := by
    exact_mod_cast pe_ec_mono D.Adj hX'X hY'Y
  have hUWmono : (edgeCount D.Adj U W : ℝ) ≤ edgeCount D.Adj X0 Y0 := by
    exact_mod_cast pe_ec_mono D.Adj (pe_sup_sub X0 𝒜 h𝒜.sub) (pe_sup_sub Y0 ℬ hℬ.sub)
  have hd1 := pe_dens (edgeCount D.Adj X Y) (edgeCount D.Adj X' Y') X.card X'.card Y.card Y'.card
    p β ℓ (α / 2) (by positivity) hp.le hβ.le (Nat.cast_nonneg _) hXY'mono hdiffXY heXY hX'pos hX'le
    hY'pos hY'le hXℓ hYℓ hXcard hYcard hX'big hY'big
  have hβℓ4 : β * ℓ ≤ 1 / 4 * ℓ := mul_le_mul_of_nonneg_right hβ1 hℓpos.le
  have hUpos : (0 : ℝ) < U.card := by linarith
  have hWpos : (0 : ℝ) < W.card := by linarith
  have hd2 := pe_dens (edgeCount D.Adj X0 Y0) (edgeCount D.Adj U W) ℓ U.card ℓ W.card
    p β ℓ (1 / 2) (by norm_num) hp.le hβ.le (Nat.cast_nonneg _) hUWmono hdiff (by linarith)
    hUpos hUc hWpos hWc le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
  have hdXY : density D.Adj X Y = (edgeCount D.Adj X Y : ℝ) / (X.card * Y.card) := rfl
  have hdX0 : density D.Adj X0 Y0 = (edgeCount D.Adj X0 Y0 : ℝ) / (ℓ * ℓ) := by
    unfold density; rw [hX0, hY0]
  rw [hdXY, hdX0] at hdev
  obtain ⟨d', hd'⟩ : ∃ d', d' = (edgeCount D.Adj X' Y' : ℝ) / (X'.card * Y'.card) := ⟨_, rfl⟩
  obtain ⟨dU, hdU⟩ : ∃ dU, dU = (edgeCount D.Adj U W : ℝ) / (U.card * W.card) := ⟨_, rfl⟩
  rw [← hd'] at hd1
  rw [← hdU] at hd2
  have hb1 : 4 * p * β / (α / 2) ^ 2 ≤ α * p / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hβα3 hp.le
    have e1 : α * p / 4 * (α / 2) ^ 2 = p * α ^ 3 / 16 := by ring
    rw [e1]; linarith
  have hb2 : 4 * p * β / (1 / 2) ^ 2 ≤ α * p / 4 := by
    have h := mul_le_mul_of_nonneg_left (hβα3.trans hα3) hp.le
    have e1 : 4 * p * β / (1 / 2) ^ 2 = 16 * (p * β) := by ring
    rw [e1]; linarith
  have hdevU : α * p / 2 ≤ |d' - dU| :=
    pe_dev _ _ _ _ _ hdev (by rw [abs_sub_comm]; exact hd1.trans hb1) (by rw [abs_sub_comm]; exact hd2.trans hb2)
  set f : Finset V × Finset V → ℝ := fun s => (edgeCount D.Adj s.1 s.2 : ℝ)
  have hJI : 𝒜X ×ˢ ℬY ⊆ 𝒜 ×ˢ ℬ := Finset.product_subset_product
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h𝒜Xd : (𝒜X : Set (Finset V)).PairwiseDisjoint id :=
    h𝒜.disj.subset (fun a ha => (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1)
  have hℬYd : (ℬY : Set (Finset V)).PairwiseDisjoint id :=
    hℬ.disj.subset (fun a ha => (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1)
  have h𝒜Xc : ∀ a ∈ 𝒜X, a.card = ℓ' := fun a ha => h𝒜.card a (Finset.mem_filter.1 ha).1
  have hℬYc : ∀ b ∈ ℬY, b.card = ℓ' := fun b hb => hℬ.card b (Finset.mem_filter.1 hb).1
  have hX'c : (X'.card : ℝ) = 𝒜X.card * ℓ' := by exact_mod_cast pe_card_fam 𝒜X ℓ' h𝒜Xc h𝒜Xd
  have hY'c : (Y'.card : ℝ) = ℬY.card * ℓ' := by exact_mod_cast pe_card_fam ℬY ℓ' hℬYc hℬYd
  have hUc' : (U.card : ℝ) = 𝒜.card * ℓ' := by exact_mod_cast pe_card_fam 𝒜 ℓ' h𝒜.card h𝒜.disj
  have hWc' : (W.card : ℝ) = ℬ.card * ℓ' := by exact_mod_cast pe_card_fam ℬ ℓ' hℬ.card hℬ.disj
  have hl : (0 : ℝ) < ℓ' := by exact_mod_cast hℓ'
  have hAX : (0 : ℝ) < 𝒜X.card := by
    by_contra h; push Not at h
    have h0 : (𝒜X.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hX'c, h0, zero_mul] at hX'pos; exact lt_irrefl _ hX'pos
  have hBY : (0 : ℝ) < ℬY.card := by
    by_contra h; push Not at h
    have h0 : (ℬY.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hY'c, h0, zero_mul] at hY'pos; exact lt_irrefl _ hY'pos
  have hJne : (𝒜X ×ˢ ℬY).Nonempty := by
    rw [Finset.nonempty_product]
    exact ⟨Finset.card_pos.1 (by exact_mod_cast hAX), Finset.card_pos.1 (by exact_mod_cast hBY)⟩
  have hdef := pe_defect (𝒜 ×ˢ ℬ) (𝒜X ×ˢ ℬY) f hJI hJne
  have hSI : ∑ s ∈ 𝒜 ×ˢ ℬ, f s = edgeCount D.Adj U W := pe_sum_fam D.Adj 𝒜 ℬ h𝒜.disj hℬ.disj
  have hSJ : ∑ s ∈ 𝒜X ×ˢ ℬY, f s = edgeCount D.Adj X' Y' := pe_sum_fam D.Adj 𝒜X ℬY h𝒜Xd hℬYd
  rw [hSI, hSJ, Finset.card_product, Finset.card_product] at hdef
  push_cast at hdef
  have hfam : famEnergy D 𝒜 ℬ = (∑ s ∈ 𝒜 ×ˢ ℬ, f s ^ 2) / ((ℓ' : ℝ) * ℓ') :=
    pe_fam_formula D 𝒜 ℬ ℓ' h𝒜.card hℬ.card
  have hA : (0 : ℝ) < 𝒜.card := by exact_mod_cast h𝒜.ne.card_pos
  have hB : (0 : ℝ) < ℬ.card := by exact_mod_cast hℬ.ne.card_pos
  have hmain : (edgeCount D.Adj U W : ℝ) ^ 2 / (U.card * W.card) +
      (X'.card * Y'.card) * (d' - dU) ^ 2 ≤ famEnergy D 𝒜 ℬ := by
    rw [hfam]
    have h := div_le_div_of_nonneg_right hdef (le_of_lt (mul_pos hl hl))
    rw [pe_algebra _ _ _ _ _ (mul_pos hA hB) (mul_pos hAX hBY) (mul_pos hl hl)] at h
    have eq1 : (edgeCount D.Adj U W : ℝ) ^ 2 / (U.card * W.card) =
        (edgeCount D.Adj U W : ℝ) ^ 2 / (𝒜.card * ℬ.card * (ℓ' * ℓ')) := by
      rw [hUc', hWc']; ring
    have eq2 : (X'.card * Y'.card : ℝ) * (d' - dU) ^ 2 =
        (𝒜X.card * ℬY.card * (ℓ' * ℓ')) * ((edgeCount D.Adj X' Y' : ℝ) / (𝒜X.card * ℬY.card * (ℓ' * ℓ'))
          - (edgeCount D.Adj U W : ℝ) / (𝒜.card * ℬ.card * (ℓ' * ℓ'))) ^ 2 := by
      rw [hd', hdU, hX'c, hY'c, hUc', hWc']; ring
    rw [eq1, eq2]; exact h
  have hgain : α ^ 4 * p ^ 2 * (ℓ : ℝ) ^ 2 / 16 ≤ (X'.card * Y'.card) * (d' - dU) ^ 2 := by
    have h1 : (α / 2 * ℓ) * (α / 2 * ℓ) ≤ (X'.card : ℝ) * Y'.card :=
      mul_le_mul hX'big hY'big (by positivity) hX'pos.le
    have h2 : (α * p / 2) ^ 2 ≤ (d' - dU) ^ 2 := by
      rw [← sq_abs (d' - dU)]; exact pow_le_pow_left₀ (by positivity) hdevU 2
    calc α ^ 4 * p ^ 2 * (ℓ : ℝ) ^ 2 / 16 = ((α / 2 * ℓ) * (α / 2 * ℓ)) * (α * p / 2) ^ 2 := by ring
      _ ≤ _ := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  linarith
theorem st_chop {V : Type} (ℓ' : ℕ) (hℓ' : 0 < ℓ') : ∀ S : Finset V,
    ∃ 𝒜 : Finset (Finset V), (∀ a ∈ 𝒜, a ⊆ S ∧ a.card = ℓ') ∧
      (𝒜 : Set (Finset V)).PairwiseDisjoint id ∧ (S \ 𝒜.sup id).card < ℓ' := by
  intro S
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | _ N ih =>
    by_cases hS : S.card < ℓ'
    · exact ⟨∅, by simp, by simp, by simpa using hS⟩
    · push Not at hS
      obtain ⟨a, haS, hac⟩ := Finset.exists_subset_card_eq hS
      have hlt : (S \ a).card < N := by
        rw [Finset.card_sdiff_of_subset haS]; omega
      obtain ⟨𝒜, h1, h2, h3⟩ := ih _ hlt (S \ a) rfl
      have hdis : ∀ b ∈ 𝒜, Disjoint a b := by
        intro b hb
        exact Finset.disjoint_of_subset_right (h1 b hb).1 Finset.disjoint_sdiff
      refine ⟨insert a 𝒜, ?_, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact ⟨haS, hac⟩
        · exact ⟨(h1 b hb).1.trans Finset.sdiff_subset, (h1 b hb).2⟩
      · rw [Finset.coe_insert]
        exact h2.insert (fun b hb _ => hdis b hb)
      · rw [Finset.sup_insert, id, ← sdiff_sdiff_left]
        exact h3
theorem refine_part {V : Type} (S : Finset V) (F : Finset (Finset V))
    (ℓ' : ℕ) (hℓ' : 0 < ℓ') :
    ∃ 𝒜 : Finset (Finset V), (∀ a ∈ 𝒜, a ⊆ S ∧ a.card = ℓ') ∧
      (𝒜 : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ a ∈ 𝒜, ∀ X ∈ F, a ⊆ X ∨ Disjoint a X) ∧
      (S \ 𝒜.sup id).card ≤ 2 ^ F.card * ℓ' := by
  induction F using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨𝒜, h1, h2, h3⟩ := st_chop ℓ' hℓ' S
    exact ⟨𝒜, h1, h2, by simp, by simp; omega⟩
  | insert X F hX ih =>
    obtain ⟨𝒜₁, a1, a2, a3, a4⟩ := ih (S ∩ X)
    obtain ⟨𝒜₂, b1, b2, b3, b4⟩ := ih (S \ X)
    refine ⟨𝒜₁ ∪ 𝒜₂, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.1 ha with ha | ha
      · exact ⟨(a1 a ha).1.trans Finset.inter_subset_left, (a1 a ha).2⟩
      · exact ⟨(b1 a ha).1.trans Finset.sdiff_subset, (b1 a ha).2⟩
    · rw [Finset.coe_union]
      refine a2.union b2 ?_
      intro a ha b hb _
      refine Finset.disjoint_of_subset_left (a1 a ha).1
        (Finset.disjoint_of_subset_right (b1 b hb).1 ?_)
      rw [Finset.disjoint_left]
      intro v hv hv'
      exact (Finset.mem_sdiff.1 hv').2 (Finset.mem_inter.1 hv).2
    · intro a ha Y hY
      rcases Finset.mem_insert.1 hY with rfl | hY
      · rcases Finset.mem_union.1 ha with ha | ha
        · exact Or.inl ((a1 a ha).1.trans Finset.inter_subset_right)
        · exact Or.inr (Finset.disjoint_of_subset_left (b1 a ha).1 Finset.sdiff_disjoint)
      · rcases Finset.mem_union.1 ha with ha | ha
        · exact a3 a ha Y hY
        · exact b3 a ha Y hY
    · have hsub : S \ (𝒜₁ ∪ 𝒜₂).sup id ⊆ ((S ∩ X) \ 𝒜₁.sup id) ∪ ((S \ X) \ 𝒜₂.sup id) := by
        intro v hv
        simp only [Finset.sup_union, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
          Finset.sup_eq_union] at hv ⊢
        by_cases hvX : v ∈ X
        · left; exact ⟨⟨hv.1, hvX⟩, fun h => hv.2 (Or.inl h)⟩
        · right; exact ⟨⟨hv.1, hvX⟩, fun h => hv.2 (Or.inr h)⟩
      calc (S \ (𝒜₁ ∪ 𝒜₂).sup id).card
          ≤ (((S ∩ X) \ 𝒜₁.sup id) ∪ ((S \ X) \ 𝒜₂.sup id)).card := Finset.card_le_card hsub
        _ ≤ ((S ∩ X) \ 𝒜₁.sup id).card + ((S \ X) \ 𝒜₂.sup id).card := Finset.card_union_le _ _
        _ ≤ 2 ^ F.card * ℓ' + 2 ^ F.card * ℓ' := Nat.add_le_add a4 b4
        _ = 2 ^ (insert X F).card * ℓ' := by
          rw [Finset.card_insert_of_notMem hX, pow_succ]; ring
theorem st_kl_le {n k ℓ : ℕ} (V₀ : Finset (Fin n)) (g : Fin k → Finset (Fin n))
    (hpart : IsPartition V₀ g) (hcard : ∀ i, (g i).card = ℓ) : k * ℓ ≤ n := by
  have hd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint g :=
    fun i _ j _ hij => hpart.2.1 i j hij
  have h1 := Finset.card_biUnion hd
  have h2 : (Finset.univ.biUnion g).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega
theorem st_witness {V : Type*} (D : Digraph V) (α p : ℝ) (X Y : Finset V) (h1 : Disjoint X Y)
    (h2 : X.Nonempty) (h3 : Y.Nonempty) (h : ¬ IsRegular D α p X Y) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, α * X.card < (X'.card : ℝ) ∧ α * Y.card < (Y'.card : ℝ) ∧
      α * p < |density D.Adj X' Y' - density D.Adj X Y| := by
  unfold IsRegular at h
  push Not at h
  obtain ⟨X', hX', Y', hY', a, b, c⟩ := h h1 h2 h3
  exact ⟨X', hX', Y', hY', a, b, c⟩
theorem st_irr_eq {V : Type*} {k : ℕ} (D : Digraph V) (g : Fin k → Finset V) (α p : ℝ) :
    (irregularPairs D g α p : ℝ) =
      ∑ i, ∑ j, if (i ≠ j ∧ ¬ IsRegular D α p (g i) (g j)) then (1 : ℝ) else 0 := by
  unfold irregularPairs
  rw [Finset.card_filter]
  push_cast
  rw [← Finset.univ_product_univ, Finset.sum_product]
theorem st_reindex {V : Type*} (D : Digraph V) (P : Finset (Finset V)) :
    pairEnergy D (fun t : Fin P.card => (P.equivFin.symm t).1) =
      ∑ a ∈ P, ∑ b ∈ P, if a = b then 0 else
        (edgeCount D.Adj a b : ℝ) ^ 2 / ((a.card : ℝ) * b.card) := by
  unfold pairEnergy
  set G : Finset V → Finset V → ℝ := fun a b => if a = b then 0 else
        (edgeCount D.Adj a b : ℝ) ^ 2 / ((a.card : ℝ) * b.card) with hG
  have hT : ∀ t t' : Fin P.card,
      (if t = t' then (0:ℝ) else (edgeCount D.Adj (P.equivFin.symm t).1 (P.equivFin.symm t').1 : ℝ) ^ 2 /
        (((P.equivFin.symm t).1.card : ℝ) * (P.equivFin.symm t').1.card)) =
      G (P.equivFin.symm t).1 (P.equivFin.symm t').1 := by
    intro t t'
    by_cases h : t = t'
    · subst h; simp [hG]
    · have h' : (P.equivFin.symm t).1 ≠ (P.equivFin.symm t').1 :=
        fun h' => h (P.equivFin.symm.injective (Subtype.ext h'))
      simp [hG, h, h']
  simp_rw [hT]
  rw [Equiv.sum_comp P.equivFin.symm (fun x => ∑ t', G x.1 (P.equivFin.symm t').1)]
  have hin : ∀ x : P, ∑ t', G x.1 (P.equivFin.symm t').1 = ∑ y : P, G x.1 y.1 :=
    fun x => Equiv.sum_comp P.equivFin.symm (fun y => G x.1 y.1)
  rw [Finset.sum_congr rfl (fun x _ => hin x)]
  rw [Finset.sum_coe_sort P (fun a => ∑ y : P, G a y.1)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact Finset.sum_coe_sort P (fun b => G a b)
theorem st_energy_ge {V : Type*} {k : ℕ} (D : Digraph V) (𝒜 : Fin k → Finset (Finset V))
    (hu : ∀ i j a, a ∈ 𝒜 i → a ∈ 𝒜 j → i = j) :
    ∑ i, ∑ j, (if i = j then 0 else famEnergy D (𝒜 i) (𝒜 j)) ≤
      ∑ a ∈ Finset.univ.biUnion 𝒜, ∑ b ∈ Finset.univ.biUnion 𝒜, if a = b then 0 else
        (edgeCount D.Adj a b : ℝ) ^ 2 / ((a.card : ℝ) * b.card) := by
  have hd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint 𝒜 := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro a hi hj
    exact hij (hu i j a hi hj)
  rw [Finset.sum_biUnion hd]
  simp_rw [Finset.sum_biUnion hd]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hij : i = j
  · rw [if_pos hij]
    refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
    split_ifs
    · exact le_refl _
    · positivity
  · rw [if_neg hij]
    unfold famEnergy
    refine le_of_eq (Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_)))
    have hab : a ≠ b := by
      rintro rfl
      exact hij (hu i j a ha hb)
    rw [if_neg hab]
theorem step (α β : ℝ) (hα : 0 < α) (hα2 : α ≤ 1 / 2) (hβ : 0 < β) (hβα : β ≤ α ^ 5 / 2048)
    {n : ℕ} (μ p : ℝ) (hp : 0 < p) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (H : SimpleGraph (Fin n)) (hH : IsUpperUniform H μ p) (D : Digraph (Fin n))
    (hD : IsOrientation H D) {k ℓ : ℕ} (V₀ : Finset (Fin n)) (g : Fin k → Finset (Fin n))
    (hpart : IsPartition V₀ g) (hcard : ∀ i, (g i).card = ℓ)
    (hℓ : μ * n + 1 ≤ β * ℓ) (hfl : 2 * (4 : ℝ) ^ k ≤ β * ℓ) (hcov : (n : ℝ) ≤ 2 * k * ℓ)
    (hirr : α * (k : ℝ) ^ 2 < irregularPairs D g α p) :
    ∃ (k' ℓ' : ℕ) (V₀' : Finset (Fin n)) (g' : Fin k' → Finset (Fin n)),
      IsPartition V₀' g' ∧ (∀ i, (g' i).card = ℓ') ∧ k ≤ k' ∧
      (k' : ℝ) ≤ k * (2 * (4 : ℝ) ^ k / β) ∧ β * ℓ / (2 * (4 : ℝ) ^ k) ≤ (ℓ' : ℝ) ∧
      (V₀'.card : ℝ) ≤ V₀.card + β * n ∧
      pairEnergy D g + α ^ 5 / 128 * p ^ 2 * (n : ℝ) ^ 2 ≤ pairEnergy D g' := by
  have hα1 : α ≤ 1 := by linarith
  have hα5 : α ^ 5 ≤ 1 := pow_le_one₀ hα.le hα1
  have hβ1 : β ≤ 1 / 4 := by linarith
  have hμn : 0 ≤ μ * n := by positivity
  have hβℓ : 1 ≤ β * ℓ := by linarith
  have hℓpos' : (0 : ℝ) < ℓ := by
    by_contra h; push Not at h
    nlinarith
  have hℓpos : 0 < ℓ := by exact_mod_cast hℓpos'
  have hkl : k * ℓ ≤ n := st_kl_le V₀ g hpart hcard
  have hne : ∀ i, (g i).Nonempty := fun i => Finset.card_pos.1 (by rw [hcard]; exact hℓpos)
  have hw : ∀ i j : Fin k, ∃ X' Y' : Finset (Fin n), X' ⊆ g i ∧ Y' ⊆ g j ∧
      ((i ≠ j ∧ ¬ IsRegular D α p (g i) (g j)) → α * ℓ < (X'.card : ℝ) ∧ α * ℓ < (Y'.card : ℝ) ∧
        α * p < |density D.Adj X' Y' - density D.Adj (g i) (g j)|) := by
    intro i j
    by_cases hc : i ≠ j ∧ ¬ IsRegular D α p (g i) (g j)
    · obtain ⟨X', hX', Y', hY', a, b, c⟩ :=
        st_witness D α p (g i) (g j) (hpart.2.1 i j hc.1) (hne i) (hne j) hc.2
      rw [hcard] at a b
      exact ⟨X', Y', hX', hY', fun _ => ⟨a, b, c⟩⟩
    · exact ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, fun h => absurd h hc⟩
  choose wX wY hwX hwY hw using hw
  let F : Fin k → Finset (Finset (Fin n)) := fun i =>
    Finset.univ.image (fun j => wX i j) ∪ Finset.univ.image (fun j => wY j i)
  have hFc : ∀ i, 2 ^ (F i).card ≤ 4 ^ k := by
    intro i
    have h1 : (F i).card ≤ 2 * k := by
      refine (Finset.card_union_le _ _).trans ?_
      have e1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := fun j => wX i j)
      have e2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := fun j => wY j i)
      simp only [Finset.card_univ, Fintype.card_fin] at e1 e2
      omega
    calc 2 ^ (F i).card ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) h1
      _ = 4 ^ k := by rw [pow_mul]; norm_num
  have h4pos : (0 : ℝ) < 4 ^ k := by positivity
  set ℓ' : ℕ := ⌊β * ℓ / 4 ^ k⌋₊ with hℓ'def
  have hx2 : 2 ≤ β * ℓ / 4 ^ k := by rw [le_div_iff₀ h4pos]; linarith
  have hℓ'le : (ℓ' : ℝ) ≤ β * ℓ / 4 ^ k := Nat.floor_le (by positivity)
  have hℓ'gt : β * ℓ / 4 ^ k < ℓ' + 1 := Nat.lt_floor_add_one _
  have hℓ'lb : β * ℓ / (2 * 4 ^ k) ≤ ℓ' := by
    have : β * ℓ / (2 * 4 ^ k) = (β * ℓ / 4 ^ k) / 2 := by rw [div_div, mul_comm (2:ℝ)]
    rw [this]; linarith
  have hℓ'pos : 0 < ℓ' := by
    have : (0 : ℝ) < ℓ' := by linarith
    exact_mod_cast this
  have hℓ'4 : (4 : ℝ) ^ k * ℓ' ≤ β * ℓ := by
    rw [le_div_iff₀ h4pos] at hℓ'le; linarith
  choose 𝒜 h𝒜1 h𝒜2 h𝒜3 h𝒜4 using fun i => refine_part (g i) (F i) ℓ' hℓ'pos
  have hpne : ∀ i, ∀ a ∈ 𝒜 i, a.Nonempty := fun i a ha =>
    Finset.card_pos.1 (by rw [(h𝒜1 i a ha).2]; exact hℓ'pos)
  have huniq : ∀ i j a, a ∈ 𝒜 i → a ∈ 𝒜 j → i = j := by
    intro i j a hi hj
    by_contra hij
    obtain ⟨v, hv⟩ := hpne i a hi
    exact Finset.disjoint_left.1 (hpart.2.1 i j hij) ((h𝒜1 i a hi).1 hv) ((h𝒜1 j a hj).1 hv)
  have hleftN := fun i => (h𝒜4 i).trans (Nat.mul_le_mul_right ℓ' (hFc i))
  have hGF : ∀ i, GoodFam (g i) (𝒜 i) ℓ' β ℓ := by
    intro i
    refine ⟨fun a ha => (h𝒜1 i a ha).1, fun a ha => (h𝒜1 i a ha).2, h𝒜2 i, ?_, ?_⟩
    · have h4 : ((4 ^ k * ℓ' : ℕ) : ℝ) ≤ β * ℓ := by push_cast; linarith
      exact le_trans (Nat.cast_le.2 (hleftN i)) h4
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h3 := hleftN i
      rw [h] at h3
      simp only [Finset.sup_empty, Finset.bot_eq_empty, Finset.sdiff_empty, hcard] at h3
      have h5 : (ℓ : ℝ) ≤ (4 : ℝ) ^ k * ℓ' := by exact_mod_cast h3
      nlinarith
  have h𝒜ne : ∀ i, (𝒜 i).Nonempty := fun i => (hGF i).ne
  have h𝒜card : ∀ i, (𝒜 i).card * ℓ' ≤ ℓ := by
    intro i
    have hsup : ((𝒜 i).sup id).card = (𝒜 i).card * ℓ' := by
      rw [Finset.sup_eq_biUnion, Finset.card_biUnion (h𝒜2 i)]
      rw [Finset.sum_congr rfl (fun a ha => show (id a).card = ℓ' from (h𝒜1 i a ha).2)]
      simp
    have hs : (𝒜 i).sup id ⊆ g i := Finset.sup_le (fun a ha => (h𝒜1 i a ha).1)
    rw [← hsup, ← hcard i]
    exact Finset.card_le_card hs
  set P : Finset (Finset (Fin n)) := Finset.univ.biUnion 𝒜 with hP
  have hPd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint 𝒜 := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro a hi hj
    exact hij (huniq i j a hi hj)
  have hmemP : ∀ a, a ∈ P ↔ ∃ i, a ∈ 𝒜 i := by intro a; simp [P]
  have hPcard : P.card = ∑ i, (𝒜 i).card := Finset.card_biUnion hPd
  have hgP : ∀ t : Fin P.card, ∃ i, (P.equivFin.symm t).1 ∈ 𝒜 i :=
    fun t => (hmemP _).1 (P.equivFin.symm t).2
  refine ⟨P.card, ℓ', Finset.univ.filter (fun v => ∀ a ∈ P, v ∉ a),
    fun t => (P.equivFin.symm t).1, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hℓ'lb, ?_, ?_⟩
  · intro t
    rw [Finset.disjoint_left]
    intro v hv
    exact (Finset.mem_filter.1 hv).2 _ (P.equivFin.symm t).2
  · intro t t' htt
    have hab : (P.equivFin.symm t).1 ≠ (P.equivFin.symm t').1 :=
      fun h => htt (P.equivFin.symm.injective (Subtype.ext h))
    obtain ⟨i, hi⟩ := hgP t
    obtain ⟨j, hj⟩ := hgP t'
    by_cases hij : i = j
    · subst hij
      exact h𝒜2 i hi hj hab
    · exact Finset.disjoint_of_subset_left (h𝒜1 i _ hi).1
        (Finset.disjoint_of_subset_right (h𝒜1 j _ hj).1 (hpart.2.1 i j hij))
  · intro v
    by_cases h : ∀ a ∈ P, v ∉ a
    · left; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    · right
      push Not at h
      obtain ⟨a, ha, hv⟩ := h
      exact ⟨P.equivFin ⟨a, ha⟩, by simpa using hv⟩
  · intro t
    obtain ⟨i, hi⟩ := hgP t
    exact (h𝒜1 i _ hi).2
  · rw [hPcard]
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i, (𝒜 i).card := Finset.sum_le_sum (fun i _ => Finset.card_pos.2 (h𝒜ne i))
  · have hc : ∀ i, ((𝒜 i).card : ℝ) ≤ 2 * 4 ^ k / β := by
      intro i
      set c := (𝒜 i).card
      have e1 : (c : ℝ) * (β * ℓ / (2 * 4 ^ k)) ≤ ℓ :=
        le_trans (mul_le_mul_of_nonneg_left hℓ'lb (by positivity)) (by exact_mod_cast h𝒜card i)
      have e2 : (c : ℝ) * β * ℓ ≤ 2 * 4 ^ k * ℓ := by
        rw [show (c : ℝ) * (β * ℓ / (2 * 4 ^ k)) = c * β * ℓ / (2 * 4 ^ k) by ring,
          div_le_iff₀ (by positivity)] at e1
        linarith
      have e3 : (c : ℝ) * β ≤ 2 * 4 ^ k := le_of_mul_le_mul_right e2 hℓpos'
      rw [le_div_iff₀ hβ]; linarith
    rw [hPcard]
    push_cast
    calc ∑ i, ((𝒜 i).card : ℝ) ≤ ∑ _i : Fin k, 2 * 4 ^ k / β := Finset.sum_le_sum (fun i _ => hc i)
      _ = k * (2 * 4 ^ k / β) := by simp
  · have hsub : Finset.univ.filter (fun v => ∀ a ∈ P, v ∉ a) ⊆
        V₀ ∪ Finset.univ.biUnion (fun i => g i \ (𝒜 i).sup id) := by
      intro v hv
      have hv' := (Finset.mem_filter.1 hv).2
      rcases hpart.2.2 v with h | ⟨i, hi⟩
      · exact Finset.mem_union_left _ h
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
        refine Finset.mem_sdiff.2 ⟨hi, ?_⟩
        intro hs
        rw [Finset.mem_sup] at hs
        obtain ⟨a, ha, hva⟩ := hs
        exact hv' a ((hmemP a).2 ⟨i, ha⟩) hva
    have hcardN := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hsumN : ∑ i, (g i \ (𝒜 i).sup id).card ≤ ∑ _i : Fin k, 4 ^ k * ℓ' :=
      Finset.sum_le_sum (fun i _ => by convert hleftN i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsumN
    have hR : ((Finset.univ.filter (fun v => ∀ a ∈ P, v ∉ a)).card : ℝ) ≤
        V₀.card + k * ((4 : ℝ) ^ k * ℓ') := by exact_mod_cast hcardN.trans (Nat.add_le_add_left hsumN _)
    have hklR : (k : ℝ) * ℓ ≤ n := by exact_mod_cast hkl
    have : (k : ℝ) * ((4 : ℝ) ^ k * ℓ') ≤ β * n := by
      calc (k : ℝ) * ((4 : ℝ) ^ k * ℓ') ≤ k * (β * ℓ) := mul_le_mul_of_nonneg_left hℓ'4 (by positivity)
        _ = β * (k * ℓ) := by ring
        _ ≤ β * n := mul_le_mul_of_nonneg_left hklR hβ.le
    linarith
  · 
    have hge : (∑ i, ∑ j, if i = j then (0:ℝ) else famEnergy D (𝒜 i) (𝒜 j)) ≤
        pairEnergy D (fun t : Fin P.card => (P.equivFin.symm t).1) := by
      rw [st_reindex D P]
      convert st_energy_ge D 𝒜 huniq
    set Lc : ℝ := 16 * p ^ 2 * β * (ℓ : ℝ) ^ 2 with hLc
    set Gc : ℝ := α ^ 4 * p ^ 2 * (ℓ : ℝ) ^ 2 / 16 with hGc
    have hℓV : μ * Fintype.card (Fin n) + 1 ≤ β * ℓ := by simpa using hℓ
    have hpair : ∀ i j : Fin k,
        ((if i = j then 0 else
          (edgeCount D.Adj (g i) (g j) : ℝ) ^ 2 / (((g i).card : ℝ) * (g j).card))
          - (if i = j then 0 else Lc)
          + (if (i ≠ j ∧ ¬ IsRegular D α p (g i) (g j)) then Gc else 0)) ≤
        (if i = j then 0 else famEnergy D (𝒜 i) (𝒜 j)) := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · rw [if_neg hij, if_neg hij, if_neg hij]
        simp only [hcard]
        by_cases hreg : IsRegular D α p (g i) (g j)
        · have := pair_energy_base D H μ p β hp hμ hμ1 hβ hβ1 hH hD (g i) (g j)
            (hpart.2.1 i j hij) ℓ (hcard i) (hcard j) hℓV (𝒜 i) (𝒜 j) ℓ' hℓ'pos (hGF i) (hGF j)
          have hc : ¬ (i ≠ j ∧ ¬ IsRegular D α p (g i) (g j)) := fun h => h.2 hreg
          rw [if_neg hc]
          linarith
        · obtain ⟨h1, h2, h3⟩ := hw i j ⟨hij, hreg⟩
          have hrefX : ∀ a ∈ 𝒜 i, a ⊆ wX i j ∨ Disjoint a (wX i j) := fun a ha =>
            h𝒜3 i a ha _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          have hrefY : ∀ b ∈ 𝒜 j, b ⊆ wY i j ∨ Disjoint b (wY i j) := fun b hb =>
            h𝒜3 j b hb _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
          have := pair_energy_gain D H μ p α β hp hμ hμ1 hα hα2 hβ hβα hH hD (g i) (g j)
            (hpart.2.1 i j hij) ℓ (hcard i) (hcard j) hℓV (𝒜 i) (𝒜 j) ℓ' hℓ'pos (hGF i) (hGF j)
            (wX i j) (wY i j) (hwX i j) (hwY i j) h1 h2 h3 hrefX hrefY
          rw [if_pos ⟨hij, hreg⟩]
          linarith
    have hsumT := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpair i j))
    have hsplit : (∑ i : Fin k, ∑ j : Fin k,
        ((if i = j then 0 else
          (edgeCount D.Adj (g i) (g j) : ℝ) ^ 2 / (((g i).card : ℝ) * (g j).card))
          - (if i = j then 0 else Lc)
          + (if (i ≠ j ∧ ¬ IsRegular D α p (g i) (g j)) then Gc else 0))) =
        pairEnergy D g - (∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else Lc))
          + Gc * (irregularPairs D g α p : ℝ) := by
      rw [st_irr_eq, Finset.mul_sum]
      unfold pairEnergy
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> ring
    have hL : (∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else Lc)) ≤ (k : ℝ) ^ 2 * Lc := by
      have hLc0 : 0 ≤ Lc := by positivity
      calc (∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else Lc)) ≤ ∑ _i : Fin k, ∑ _j : Fin k, Lc :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by split_ifs <;> linarith))
        _ = (k : ℝ) ^ 2 * Lc := by simp; ring
    set Q : ℝ := α ^ 5 * p ^ 2 * (k : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 with hQ
    have e1 : (k : ℝ) ^ 2 * Lc ≤ Q / 128 := by
      have : (k : ℝ) ^ 2 * Lc = (16 * p ^ 2 * ℓ ^ 2 * k ^ 2) * β := by rw [hLc]; ring
      rw [this]
      calc (16 * p ^ 2 * (ℓ : ℝ) ^ 2 * k ^ 2) * β ≤ (16 * p ^ 2 * ℓ ^ 2 * k ^ 2) * (α ^ 5 / 2048) :=
            mul_le_mul_of_nonneg_left hβα (by positivity)
        _ = Q / 128 := by rw [hQ]; ring
    have e2 : Q / 16 ≤ Gc * (irregularPairs D g α p : ℝ) := by
      have : Q / 16 = Gc * (α * (k : ℝ) ^ 2) := by rw [hQ, hGc]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hirr.le (by positivity)
    have e3 : α ^ 5 / 128 * p ^ 2 * (n : ℝ) ^ 2 ≤ Q / 32 := by
      have hn2 : (n : ℝ) ^ 2 ≤ (2 * k * ℓ) ^ 2 := pow_le_pow_left₀ (by positivity) hcov 2
      calc α ^ 5 / 128 * p ^ 2 * (n : ℝ) ^ 2 ≤ α ^ 5 / 128 * p ^ 2 * (2 * k * ℓ) ^ 2 :=
            mul_le_mul_of_nonneg_left hn2 (by positivity)
        _ = Q / 32 := by rw [hQ]; ring
    have hQ0 : 0 ≤ Q := by positivity
    linarith [hsumT, hsplit, hge]
lemma gl_part_card {n k : ℕ} {V₀ : Finset (Fin n)} {g : Fin k → Finset (Fin n)}
    (h : IsPartition V₀ g) : V₀.card + ∑ i, (g i).card = n := by
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint g :=
    fun i _ j _ hij => h.2.1 i j hij
  rw [← Finset.card_biUnion hdisj,
    ← Finset.card_union_of_disjoint ((Finset.disjoint_biUnion_right _ _ _).2 fun i _ => h.1 i)]
  have : V₀ ∪ Finset.univ.biUnion g = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact h.2.2 v
  rw [this, Finset.card_univ, Fintype.card_fin]
lemma gl_part_card_eq {n k ℓ : ℕ} {V₀ : Finset (Fin n)} {g : Fin k → Finset (Fin n)}
    (h : IsPartition V₀ g) (hc : ∀ i, (g i).card = ℓ) : V₀.card + k * ℓ = n := by
  have := gl_part_card h
  simpa [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using this
lemma gl_energy_nonneg {V : Type*} (D : Digraph V) {k : ℕ} (g : Fin k → Finset V) :
    0 ≤ pairEnergy D g := by
  unfold pairEnergy
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  split_ifs
  · exact le_rfl
  · positivity
lemma gl_edge_mono {V : Type*} {E F : V → V → Prop} (h : ∀ u v, E u v → F u v)
    (X Y : Finset V) : edgeCount E X Y ≤ edgeCount F X Y := by
  unfold edgeCount crossing
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, h _ _ hx.2⟩
theorem energy_le {n : ℕ} (μ p : ℝ) (hp : 0 < p) (hμ : 0 < μ)
    (H : SimpleGraph (Fin n)) (hH : IsUpperUniform H μ p) (D : Digraph (Fin n))
    (hD : IsOrientation H D) {k : ℕ} (V₀ : Finset (Fin n)) (g : Fin k → Finset (Fin n))
    (hpart : IsPartition V₀ g) (hbig : ∀ i, μ * n ≤ ((g i).card : ℝ)) :
    pairEnergy D g ≤ (1 + μ) ^ 2 * p ^ 2 * (n : ℝ) ^ 2 := by
  have hterm : ∀ i j, (if i = j then (0:ℝ) else
      (edgeCount D.Adj (g i) (g j) : ℝ) ^ 2 / (((g i).card : ℝ) * (g j).card)) ≤
      (1 + μ) ^ 2 * p ^ 2 * (((g i).card : ℝ) * (g j).card) := by
    intro i j
    split_ifs with hij
    · positivity
    · have hHij := hH (g i) (g j) (hpart.2.1 i j hij)
        (by rw [Fintype.card_fin]; exact hbig i) (by rw [Fintype.card_fin]; exact hbig j)
      have hDH : (edgeCount D.Adj (g i) (g j) : ℝ) ≤ edgeCount H.Adj (g i) (g j) := by
        exact_mod_cast gl_edge_mono (fun u v h => hD.2.1 u v h) _ _
      have he : (edgeCount D.Adj (g i) (g j) : ℝ) ≤ (1 + μ) * p * ((g i).card * (g j).card) := by
        linarith
      set ab : ℝ := ((g i).card : ℝ) * (g j).card
      have hab : 0 ≤ ab := by positivity
      rcases hab.eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [div_le_iff₀ hpos]
        have h0e : (0:ℝ) ≤ edgeCount D.Adj (g i) (g j) := by positivity
        calc (edgeCount D.Adj (g i) (g j) : ℝ) ^ 2 ≤ ((1 + μ) * p * ab) ^ 2 :=
              pow_le_pow_left₀ h0e he 2
          _ = (1 + μ) ^ 2 * p ^ 2 * ab * ab := by ring
  have hsum : (∑ i, ((g i).card : ℝ)) ≤ n := by
    have := gl_part_card hpart
    have h2 : (∑ i, (g i).card) ≤ n := by omega
    exact_mod_cast h2
  have hs0 : 0 ≤ (∑ i, ((g i).card : ℝ)) := by positivity
  calc pairEnergy D g ≤ ∑ i, ∑ j, (1 + μ) ^ 2 * p ^ 2 * (((g i).card : ℝ) * (g j).card) := by
        unfold pairEnergy
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (1 + μ) ^ 2 * p ^ 2 * ((∑ i, ((g i).card : ℝ)) * (∑ j, ((g j).card : ℝ))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
    _ ≤ (1 + μ) ^ 2 * p ^ 2 * ((n : ℝ) * n) := by
        gcongr
    _ = (1 + μ) ^ 2 * p ^ 2 * (n : ℝ) ^ 2 := by ring
lemma gl_reg_mono {V : Type*} (D : Digraph V) {α τ p : ℝ} (h : α ≤ τ) (hp : 0 ≤ p)
    {X Y : Finset V} (hr : IsRegular D α p X Y) : IsRegular D τ p X Y := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨h1, h2, h3, fun X' hX' Y' hY' hx hy => ?_⟩
  have hx' : α * X.card < (X'.card : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by positivity)) hx
  have hy' : α * Y.card < (Y'.card : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by positivity)) hy
  exact (h4 X' hX' Y' hY' hx' hy').trans (mul_le_mul_of_nonneg_right h hp)
lemma gl_irr_mono {V : Type*} (D : Digraph V) {k : ℕ} (g : Fin k → Finset V) {α τ p : ℝ}
    (h : α ≤ τ) (hp : 0 ≤ p) : irregularPairs D g τ p ≤ irregularPairs D g α p := by
  unfold irregularPairs
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter] at he ⊢
  exact ⟨he.1, he.2.1, fun hr => he.2.2 (gl_reg_mono D h hp hr)⟩
lemma gl_initial (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    ∃ (V₀ : Finset (Fin n)) (g : Fin m → Finset (Fin n)),
      IsPartition V₀ g ∧ (∀ i, (g i).card = n / m) ∧ V₀.card < m := by
  set q := n / m with hq
  have hq0 : 0 < q := Nat.div_pos hmn hm
  have hmq : m * q ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self n m
  have hdm : m * q + n % m = n := Nat.div_add_mod n m
  have hmod := Nat.mod_lt n hm
  refine ⟨Finset.univ.filter (fun v : Fin n => m * q ≤ v.val),
    fun i => Finset.univ.filter (fun v : Fin n => i.val * q ≤ v.val ∧ v.val < i.val * q + q),
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    have : (i.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q i.isLt
    rw [add_mul, one_mul] at this
    omega
  · intro i j hij
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have : (i.val + 1) * q ≤ j.val * q := Nat.mul_le_mul_right q h
      rw [add_mul, one_mul] at this
      omega
    · have : (j.val + 1) * q ≤ i.val * q := Nat.mul_le_mul_right q h
      rw [add_mul, one_mul] at this
      omega
  · intro v
    by_cases hv : m * q ≤ v.val
    · left; simpa using hv
    · right
      push Not at hv
      refine ⟨⟨v.val / q, (Nat.div_lt_iff_lt_mul hq0).2 hv⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Nat.div_mul_le_self v.val q, Nat.lt_div_mul_add hq0⟩
  · intro i
    have hmap : (Finset.univ.filter (fun v : Fin n => i.val * q ≤ v.val ∧ v.val < i.val * q + q)).map
        Fin.valEmbedding = Finset.Ico (i.val * q) (i.val * q + q) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_Ico]
      constructor
      · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have : (i.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q i.isLt
        rw [add_mul, one_mul] at this
        exact ⟨⟨x, by omega⟩, ⟨h1, h2⟩, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]
    omega
  · have hmap : (Finset.univ.filter (fun v : Fin n => m * q ≤ v.val)).map Fin.valEmbedding =
        Finset.Ico (m * q) n := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_Ico]
      constructor
      · rintro ⟨v, h1, rfl⟩; exact ⟨h1, v.isLt⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]
    omega
noncomputable def gl_K (m : ℕ) (β : ℝ) : ℕ → ℕ
  | 0 => m
  | t + 1 => ⌈(gl_K m β t : ℝ) * (2 * (4 : ℝ) ^ (gl_K m β t) / β)⌉₊
noncomputable def gl_c (m : ℕ) (β : ℝ) : ℕ → ℝ
  | 0 => 1 / (2 * m)
  | t + 1 => β * gl_c m β t / (2 * (4 : ℝ) ^ (gl_K m β t))
lemma gl_K_succ (m : ℕ) (β : ℝ) (t : ℕ) :
    gl_K m β (t + 1) = ⌈(gl_K m β t : ℝ) * (2 * (4 : ℝ) ^ (gl_K m β t) / β)⌉₊ := rfl
lemma gl_c_succ (m : ℕ) (β : ℝ) (t : ℕ) :
    gl_c m β (t + 1) = β * gl_c m β t / (2 * (4 : ℝ) ^ (gl_K m β t)) := rfl
lemma gl_K_mono (m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) : Monotone (gl_K m β) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [gl_K_succ]
  have h1 : (1 : ℝ) ≤ 2 * (4 : ℝ) ^ (gl_K m β t) / β := by
    rw [le_div_iff₀ hβ]
    have : (1 : ℝ) ≤ (4 : ℝ) ^ (gl_K m β t) := one_le_pow₀ (by norm_num)
    linarith
  exact (Nat.cast_le (α := ℝ)).mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) h1).trans (Nat.le_ceil _))
lemma gl_c_pos (m : ℕ) (hm : 0 < m) {β : ℝ} (hβ : 0 < β) : ∀ t, 0 < gl_c m β t
  | 0 => by
    show 0 < 1 / (2 * (m : ℝ))
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  | t + 1 => by
    rw [gl_c_succ]
    have := gl_c_pos m hm hβ t
    positivity
lemma gl_c_anti (m : ℕ) (hm : 0 < m) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    Antitone (gl_c m β) := by
  apply antitone_nat_of_succ_le
  intro t
  rw [gl_c_succ, div_le_iff₀ (by positivity)]
  have hc := gl_c_pos m hm hβ t
  have : (1 : ℝ) ≤ (4 : ℝ) ^ (gl_K m β t) := one_le_pow₀ (by norm_num)
  nlinarith
def gl_St (n m : ℕ) (D : Digraph (Fin n)) (p α β : ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ) (t : ℕ) : Prop :=
  ∃ (k ℓ : ℕ) (V₀ : Finset (Fin n)) (g : Fin k → Finset (Fin n)),
    IsPartition V₀ g ∧ (∀ i, (g i).card = ℓ) ∧ m ≤ k ∧ k ≤ K t ∧ c t * n ≤ ℓ ∧
    (V₀.card : ℝ) ≤ m + t * β * n ∧ (t : ℝ) * (α ^ 5 / 128 * p ^ 2 * (n : ℝ) ^ 2) ≤ pairEnergy D g
theorem theorem_12' : ∀ τ : ℝ, 0 < τ → ∀ m : ℕ, 0 < m →
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∃ M : ℕ, m ≤ M ∧ ∃ N₀ : ℕ,
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ n : ℕ, N₀ ≤ n →
    ∀ H : SimpleGraph (Fin n), IsUpperUniform H μ p →
    ∀ D : Digraph (Fin n), IsOrientation H D →
    ∃ k ℓ : ℕ, ∃ V₀ : Finset (Fin n), ∃ groups : Fin k → Finset (Fin n),
      m ≤ k ∧ k ≤ M ∧ IsPartition V₀ groups ∧
      (∀ i, (groups i).Nonempty) ∧ (∀ i, (groups i).card = ℓ) ∧
      (irregularPairs D groups τ p : ℝ) ≤ τ * (k : ℝ)^2 ∧
      (V₀.card : ℝ) ≤ τ * n := by
  intro τ hτ m hm
  set α : ℝ := min τ (1 / 2) with hαdef
  have hα0 : 0 < α := lt_min hτ (by norm_num)
  have hα2 : α ≤ 1 / 2 := min_le_right _ _
  have hατ : α ≤ τ := min_le_left _ _
  have hα1 : α ≤ 1 := by linarith
  set β : ℝ := α ^ 6 / 2048 with hβdef
  have hβ0 : 0 < β := by positivity
  have h65 : α ^ 6 ≤ α ^ 5 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hα1
  have hβα : β ≤ α ^ 5 / 2048 := by rw [hβdef]; linarith
  have hβ1 : β ≤ 1 := by
    have : α ^ 5 ≤ 1 := pow_le_one₀ hα0.le hα1
    linarith
  set T : ℕ := ⌊512 / α ^ 5⌋₊ + 1 with hTdef
  have hT : 512 / α ^ 5 < (T : ℝ) := by rw [hTdef]; push_cast; exact Nat.lt_floor_add_one _
  have h4 : 4 < (T : ℝ) * (α ^ 5 / 128) := by
    have hα5 : (0 : ℝ) < α ^ 5 := by positivity
    have := (div_lt_iff₀ hα5).mp hT
    linarith
  have hTle : (T : ℝ) ≤ 512 / α ^ 5 + 1 := by
    rw [hTdef]; push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 512 / α ^ 5 by positivity)]
  have hTβ : (T : ℝ) * β ≤ α / 2 := by
    have h6 : α ^ 6 ≤ α := pow_le_of_le_one hα0.le hα1 (by norm_num)
    calc (T : ℝ) * β ≤ (512 / α ^ 5 + 1) * β := mul_le_mul_of_nonneg_right hTle hβ0.le
      _ = α / 4 + α ^ 6 / 2048 := by rw [hβdef]; field_simp; ring
      _ ≤ α / 2 := by linarith
  set K := gl_K m β with hKdef
  set c := gl_c m β with hcdef
  have hKmono : Monotone K := gl_K_mono m hβ0 hβ1
  have hcanti : Antitone c := gl_c_anti m hm hβ0 hβ1
  have hcpos : ∀ t, 0 < c t := gl_c_pos m hm hβ0
  have hcT := hcpos T
  set μ : ℝ := min (1 / 2) (β * c T / 2) with hμdef
  have hμ0 : 0 < μ := lt_min (by norm_num) (by positivity)
  have hμ1 : μ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hμh : μ ≤ 1 / 2 := min_le_left _ _
  have hμc : μ ≤ β * c T / 2 := min_le_right _ _
  set N₀ : ℕ := max (max m ⌈2 * (m : ℝ) / α⌉₊) ⌈(2 * (4 : ℝ) ^ (K T) + 2) / (β * c T)⌉₊
    with hN₀
  refine ⟨μ, hμ0, hμ1, K T, (show K 0 ≤ K T from hKmono (Nat.zero_le T)), N₀, ?_⟩
  intro p hp hp1 n hn H hH D hD
  have hnm : m ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hm hnm
  have hmα : (m : ℝ) ≤ α * n / 2 := by
    have h1 : ⌈2 * (m : ℝ) / α⌉₊ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have h2 : 2 * (m : ℝ) / α ≤ n := (Nat.ceil_le).1 h1
    rw [div_le_iff₀ hα0] at h2
    linarith
  have hbig : 2 * (4 : ℝ) ^ (K T) + 2 ≤ β * c T * n := by
    have h1 : ⌈(2 * (4 : ℝ) ^ (K T) + 2) / (β * c T)⌉₊ ≤ n := le_trans (le_max_right _ _) hn
    have h2 := (Nat.ceil_le).1 h1
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hP : 0 < p ^ 2 * (n : ℝ) ^ 2 := by positivity
  by_contra hgoal
  have hV₀bd : ∀ t : ℕ, t ≤ T → (m : ℝ) + t * β * n ≤ α * n := by
    intro t ht
    have : (t : ℝ) * β * n ≤ T * β * n := by
      have : (t : ℝ) ≤ T := by exact_mod_cast ht
      have hn0 : (0 : ℝ) ≤ n := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hβ0.le) hn0
    have h2 : (T : ℝ) * β * n ≤ α / 2 * n := mul_le_mul_of_nonneg_right hTβ (by positivity)
    linarith
  have hst : ∀ t, t ≤ T → gl_St n m D p α β K c t := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨V₀, g, hpart, hcard, hV₀⟩ := gl_initial n m hm hnm
      refine ⟨m, n / m, V₀, g, hpart, hcard, le_rfl, le_rfl, ?_, ?_, ?_⟩
      · have hnat : n ≤ 2 * m * (n / m) := by
          have hdm := Nat.div_add_mod n m
          have hmod := Nat.mod_lt n hm
          have : m ≤ m * (n / m) := Nat.le_mul_of_pos_right m (Nat.div_pos hnm hm)
          rw [mul_assoc]; omega
        have hmr : (0 : ℝ) < m := by exact_mod_cast hm
        show 1 / (2 * (m : ℝ)) * n ≤ ((n / m : ℕ) : ℝ)
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        have : ((n : ℕ) : ℝ) ≤ ((2 * m * (n / m) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      · push_cast
        have : (V₀.card : ℝ) < m := by exact_mod_cast hV₀
        linarith
      · push_cast; rw [zero_mul]; exact gl_energy_nonneg D g
    | succ t ih =>
      intro ht
      obtain ⟨k, ℓ, V₀, g, hpart, hcard, hmk, hkK, hℓc, hV₀, hE⟩ := ih (by omega)
      have htT : t ≤ T := by omega
      have hcTt : c T ≤ c t := hcanti htT
      have hℓT : c T * n ≤ ℓ := le_trans (mul_le_mul_of_nonneg_right hcTt (by positivity)) hℓc
      have hβℓ : β * c T * n ≤ β * ℓ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hℓT hβ0.le
      have hV₀α : (V₀.card : ℝ) ≤ α * n := le_trans hV₀ (hV₀bd t htT)
      have hℓpos : (0 : ℝ) < ℓ := lt_of_lt_of_le (mul_pos (hcpos t) (by linarith)) hℓc
      by_cases hirr : (irregularPairs D g α p : ℝ) ≤ α * (k : ℝ) ^ 2
      · exfalso
        apply hgoal
        refine ⟨k, ℓ, V₀, g, hmk, hkK.trans (hKmono htT), hpart, ?_, hcard, ?_, ?_⟩
        · intro i
          apply Finset.card_pos.mp
          rw [hcard i]; exact_mod_cast hℓpos
        · have h1 : (irregularPairs D g τ p : ℝ) ≤ irregularPairs D g α p := by
            exact_mod_cast gl_irr_mono D g hατ hp.le
          have h2 : α * (k : ℝ) ^ 2 ≤ τ * (k : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hατ (by positivity)
          linarith
        · have : α * (n : ℝ) ≤ τ * n := mul_le_mul_of_nonneg_right hατ (by positivity)
          linarith
      · push Not at hirr
        have hkT : k ≤ K T := hkK.trans (hKmono htT)
        have h4 : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (K T) := pow_le_pow_right₀ (by norm_num) hkT
        have hℓ1 : μ * n + 1 ≤ β * ℓ := by
          have : μ * n ≤ β * c T / 2 * n := mul_le_mul_of_nonneg_right hμc (by positivity)
          have h4' : (0 : ℝ) ≤ (4 : ℝ) ^ (K T) := by positivity
          linarith
        have hfl : 2 * (4 : ℝ) ^ k ≤ β * ℓ := by linarith
        have hcov : (n : ℝ) ≤ 2 * k * ℓ := by
          have h := gl_part_card_eq hpart hcard
          have h' : (V₀.card : ℝ) + k * ℓ = n := by exact_mod_cast h
          have h2 : (2 : ℝ) * k * ℓ = 2 * (k * ℓ) := by ring
          have h3 : α * (n : ℝ) ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right hα2 (by positivity)
          linarith
        obtain ⟨k', ℓ', V₀', g', hpart', hcard', hkk', hk', hℓ', hV₀', hE'⟩ :=
          step α β hα0 hα2 hβ0 hβα μ p hp hμ0 (by linarith) H hH D hD V₀ g hpart hcard
            hℓ1 hfl hcov hirr
        refine ⟨k', ℓ', V₀', g', hpart', hcard', hmk.trans hkk', ?_, ?_, ?_, ?_⟩
        · show k' ≤ gl_K m β (t + 1)
          rw [gl_K_succ]
          have h4t : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (K t) := pow_le_pow_right₀ (by norm_num) hkK
          have hkr : (k : ℝ) ≤ K t := by exact_mod_cast hkK
          have : (k : ℝ) * (2 * (4 : ℝ) ^ k / β) ≤ (K t : ℝ) * (2 * (4 : ℝ) ^ (K t) / β) := by
            gcongr
          exact (Nat.cast_le (α := ℝ)).mp (hk'.trans (this.trans (Nat.le_ceil _)))
        · show gl_c m β (t + 1) * n ≤ ℓ'
          rw [gl_c_succ]
          have h4t : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (K t) := pow_le_pow_right₀ (by norm_num) hkK
          have : β * c t / (2 * (4 : ℝ) ^ (K t)) * n = β * (c t * n) / (2 * (4 : ℝ) ^ (K t)) := by
            ring
          rw [this]
          refine le_trans ?_ hℓ'
          gcongr
        · push_cast; linarith
        · push_cast; linarith
  obtain ⟨k, ℓ, V₀, g, hpart, hcard, -, -, hℓc, -, hE⟩ := hst T le_rfl
  have hle := energy_le μ p hp hμ0 H hH D hD V₀ g hpart (fun i => by
    rw [hcard i]
    have : μ * n ≤ c T * n := by
      have : μ ≤ c T := by
        have : β * c T / 2 ≤ c T := by
          have := mul_le_mul_of_nonneg_right hβ1 hcT.le
          linarith
        linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith)
  have h1μ : (1 + μ) ^ 2 ≤ 4 := by
    have : (1 + μ) ^ 2 ≤ (1 + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    norm_num at this ⊢; linarith
  have hA : (1 + μ) ^ 2 * p ^ 2 * (n : ℝ) ^ 2 ≤ 4 * (p ^ 2 * (n : ℝ) ^ 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1μ hP.le
  have hB : 4 * (p ^ 2 * (n : ℝ) ^ 2) < (T : ℝ) * (α ^ 5 / 128 * p ^ 2 * (n : ℝ) ^ 2) := by
    have := mul_lt_mul_of_pos_right h4 hP
    linarith
  linarith
end AlmostKing.Query.T12
theorem solution : ∀ τ : ℝ, 0 < τ → ∀ m : ℕ, 0 < m →
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∃ M : ℕ, m ≤ M ∧ ∃ N₀ : ℕ,
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ n : ℕ, N₀ ≤ n →
    ∀ H : SimpleGraph (Fin n), AlmostKing.Query.IsUpperUniform H μ p →
    ∀ D : Digraph (Fin n), AlmostKing.Query.IsOrientation H D →
    ∃ k ℓ : ℕ, ∃ V₀ : Finset (Fin n), ∃ groups : Fin k → Finset (Fin n),
      m ≤ k ∧ k ≤ M ∧ AlmostKing.Query.IsPartition V₀ groups ∧
      (∀ i, (groups i).Nonempty) ∧ (∀ i, (groups i).card = ℓ) ∧
      (AlmostKing.Query.irregularPairs D groups τ p : ℝ) ≤ τ * (k : ℝ)^2 ∧
      (V₀.card : ℝ) ≤ τ * n :=
  AlmostKing.Query.T12.theorem_12'
