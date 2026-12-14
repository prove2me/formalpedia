-- Prove2me | solution 1 for TrDegJac.lemma_4_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:29:45.437043+00:00
-- url     : https://prove2.me/submissions/251020a0-9b87-4143-997f-93e28f44ec56

import Mathlib
import Definitions.hex_4f.hex_e7.Def_TrDegJac_RatFn
import Definitions.hex_ce.hex_e9.Def_TrDegJac_adjoinFamily

set_option autoImplicit false

open TrDegJac

namespace P2M_9b45b5b2.RankBound

open MvPolynomial Filter Topology

/-- Exponent vectors of total degree at most `t`. -/
def S (n t : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (t + 1)).filter (fun α => ∑ i, α i ≤ t)

/-- Exponent vectors of weighted degree at most `t` (weights `d`). -/
def B (n : ℕ) (d : Fin n → ℕ) (t : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (t + 1)).filter (fun β => ∑ i, d i * β i ≤ t)

lemma card_S_le (n t : ℕ) : (S n t).card ≤ (t + 1) ^ n := by
  unfold S
  refine (Finset.card_filter_le _ _).trans ?_
  simp

lemma one_le_card_S (n t : ℕ) : 1 ≤ (S n t).card := by
  apply Finset.card_pos.mpr
  refine ⟨fun _ => 0, ?_⟩
  simp [S]

lemma card_S_le_mul_card_B (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ) :
    (S n t).card ≤ (∏ i, d i) * (B n d t).card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun α : Fin n → ℕ => fun i => α i / d i)
    ?_ _ ?_
  · intro α hα
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hα
    simp only [B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i => ?_, ?_⟩
    · have h1 : α i / d i ≤ α i := Nat.div_le_self _ _
      have h2 := hα.1 i
      omega
    · calc ∑ i, d i * (α i / d i) ≤ ∑ i, α i :=
            Finset.sum_le_sum (fun i _ => Nat.mul_div_le (α i) (d i))
        _ ≤ t := hα.2
  · intro β _
    have h1 : ((S n t).filter (fun α => (fun i => α i / d i) = β)).card ≤
        (Fintype.piFinset fun i => Finset.range (d i)).card := by
      refine Finset.card_le_card_of_injOn (fun α => fun i => α i % d i) ?_ ?_
      · intro α _
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
        exact fun i => Nat.mod_lt _ (hd i)
      · intro α hα α' hα' h
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hα hα'
        funext i
        have e1 := Nat.div_add_mod (α i) (d i)
        have e2 := Nat.div_add_mod (α' i) (d i)
        have e3 : α i / d i = α' i / d i := by
          have := congrFun (hα.2.trans hα'.2.symm) i
          exact this
        have e4 : α i % d i = α' i % d i := congrFun h i
        rw [← e1, ← e2, e3, e4]
    simpa using h1

lemma iterate_bound (n k P e : ℕ) (h : ∀ t, k * (S n t).card ≤ P * (S n (t + e)).card) :
    ∀ j : ℕ, k ^ j * (S n 0).card ≤ P ^ j * (S n (j * e)).card := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc k ^ (j + 1) * (S n 0).card = k * (k ^ j * (S n 0).card) := by ring
      _ ≤ k * (P ^ j * (S n (j * e)).card) := Nat.mul_le_mul_left _ ih
      _ = P ^ j * (k * (S n (j * e)).card) := by ring
      _ ≤ P ^ j * (P * (S n (j * e + e)).card) := Nat.mul_le_mul_left _ (h _)
      _ = P ^ (j + 1) * (S n ((j + 1) * e)).card := by
        rw [show (j + 1) * e = j * e + e by ring]; ring

lemma le_of_pow_le (k P e n : ℕ) (h : ∀ j : ℕ, k ^ j ≤ P ^ j * (j * e + 1) ^ n) : k ≤ P := by
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos P with hP | hP
  · have h1 := h 1
    simp [hP] at h1
    omega
  · have hPr : (0 : ℝ) < P := by exact_mod_cast hP
    have hkr : (0 : ℝ) < k := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hr : (1 : ℝ) < (k : ℝ) / P := by
      rw [one_lt_div hPr]; exact_mod_cast hlt
    have ht := tendsto_pow_const_div_const_pow_of_one_lt n hr
    have hc : (0 : ℝ) < 1 / ((e : ℝ) + 1) ^ n := by positivity
    have hev := ht.eventually (gt_mem_nhds hc)
    obtain ⟨j, hj1, hj2⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
    have hkj : ((k : ℝ)) ^ j ≤ (P : ℝ) ^ j * ((j : ℝ) * e + 1) ^ n := by exact_mod_cast h j
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj2
    have hb : ((j : ℝ) * e + 1) ^ n ≤ ((e : ℝ) + 1) ^ n * (j : ℝ) ^ n := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    have hpos1 : (0 : ℝ) < ((k : ℝ) / P) ^ j := by positivity
    have hpos2 : (0 : ℝ) < ((e : ℝ) + 1) ^ n := by positivity
    rw [div_lt_div_iff₀ hpos1 hpos2, div_pow] at hj1
    have hPj : (0 : ℝ) < (P : ℝ) ^ j := by positivity
    rw [one_mul] at hj1
    have : (j : ℝ) ^ n * ((e : ℝ) + 1) ^ n * (P : ℝ) ^ j < (k : ℝ) ^ j := by
      have := hj1
      rw [lt_div_iff₀ hPj] at this
      linarith
    nlinarith

lemma mem_span_of_totalDegree_le {F : Type*} [Field F] {n : ℕ}
    [DecidableEq (MvPolynomial (Fin n) F)] (T : ℕ)
    (p : MvPolynomial (Fin n) F) (hp : p.totalDegree ≤ T) :
    p ∈ Submodule.span F (((S n T).image (fun α =>
      (monomial (Finsupp.equivFunOnFinite.symm α) (1 : F) : MvPolynomial (Fin n) F))) :
        Set (MvPolynomial (Fin n) F)) := by
  rw [← MvPolynomial.support_sum_monomial_coeff p]
  refine Submodule.sum_mem _ (fun α hα => ?_)
  have hα' : (⇑α) ∈ S n T := by
    have h1 := MvPolynomial.le_totalDegree hα
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i => ?_, by omega⟩
    have : α i ≤ ∑ j, α j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h2 : monomial α (coeff α p) = coeff α p • monomial α (1 : F) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h2]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨⇑α, hα', by simp⟩

lemma count_le {F : Type*} [Field F] {n : ℕ} (f : Fin n → MvPolynomial (Fin n) F)
    (hf : AlgebraicIndependent F f) {ι : Type*} [Fintype ι] (g : ι → MvPolynomial (Fin n) F)
    (hg : LinearIndependent (adjoinFamily f) (fun j => toRatFn (g j))) (e : ℕ)
    (he : ∀ j, (g j).totalDegree ≤ e) (t : ℕ) :
    (B n (fun i => (f i).totalDegree) t).card * Fintype.card ι ≤ (S n (t + e)).card := by
  classical
  set K := adjoinFamily f
  set d : Fin n → ℕ := fun i => (f i).totalDegree with hd
  let mf : (Fin n → ℕ) → MvPolynomial (Fin n) F := fun β => ∏ i, f i ^ β i
  have hmf_lin : LinearIndependent F mf := by
    have h1 : LinearIndependent F (fun β : Fin n → ℕ =>
        (monomial (Finsupp.equivFunOnFinite.symm β) (1 : F) : MvPolynomial (Fin n) F)) := by
      have := (MvPolynomial.basisMonomials (Fin n) F).linearIndependent
      rw [MvPolynomial.coe_basisMonomials] at this
      exact this.comp _ Finsupp.equivFunOnFinite.symm.injective
    have h2 := h1.map' (MvPolynomial.aeval f).toLinearMap (LinearMap.ker_eq_bot.mpr hf)
    have h3 : mf = (MvPolynomial.aeval f).toLinearMap ∘ (fun β : Fin n → ℕ =>
        (monomial (Finsupp.equivFunOnFinite.symm β) (1 : F) : MvPolynomial (Fin n) F)) := by
      funext β
      rw [Function.comp_apply, AlgHom.toLinearMap_apply, MvPolynomial.aeval_monomial, map_one,
        one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      rfl
    rw [h3]
    exact h2
  have hgen : ∀ i, toRatFn (f i) ∈ K := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hmem : ∀ β : Fin n → ℕ, toRatFn (mf β) ∈ K := by
    intro β
    simp only [mf, map_prod, map_pow]
    exact prod_mem (fun i _ => pow_mem (hgen i) _)
  let bK : (B n d t) → K := fun β => ⟨toRatFn (mf β), hmem β⟩
  let ι0 := IsScalarTower.toAlgHom F (MvPolynomial (Fin n) F) (RatFn F n)
  have hι0 : Function.Injective ι0 := IsFractionRing.injective (MvPolynomial (Fin n) F) (RatFn F n)
  have hbK : LinearIndependent F bK := by
    apply LinearIndependent.of_comp (K.val.toLinearMap)
    have h1 : LinearIndependent F (fun β : B n d t => mf β) :=
      hmf_lin.comp _ Subtype.val_injective
    have h2 := h1.map' ι0.toLinearMap (LinearMap.ker_eq_bot.mpr hι0)
    have h3 : (K.val.toLinearMap : K →ₗ[F] RatFn F n) ∘ bK =
        ι0.toLinearMap ∘ fun β : B n d t => mf β := by
      funext β; rfl
    rw [h3]
    exact h2
  have hprod := linearIndependent_smul hbK hg
  let v : (B n d t) × ι → MvPolynomial (Fin n) F := fun p => mf p.1 * g p.2
  have hv : LinearIndependent F v := by
    apply LinearIndependent.of_comp ι0.toLinearMap
    have h3 : (ι0.toLinearMap ∘ v) = fun p => bK p.1 • toRatFn (g p.2) := by
      funext p
      rw [Function.comp_apply, AlgHom.toLinearMap_apply, Algebra.smul_def,
        IntermediateField.algebraMap_apply]
      simp only [v, bK, ι0, IsScalarTower.coe_toAlgHom', map_mul]
    rw [h3]
    exact hprod
  let W : Finset (MvPolynomial (Fin n) F) := (S n (t + e)).image
    (fun α => monomial (Finsupp.equivFunOnFinite.symm α) (1 : F))
  have hspan : Set.range v ≤ Submodule.span F (W : Set (MvPolynomial (Fin n) F)) := by
    rintro _ ⟨⟨β, j⟩, rfl⟩
    apply mem_span_of_totalDegree_le
    have hβ := β.2
    simp only [B, Finset.mem_filter] at hβ
    calc (v (β, j)).totalDegree ≤ (mf β).totalDegree + (g j).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ (∑ i, (β : Fin n → ℕ) i * d i) + e := by
          gcongr
          · calc (mf β).totalDegree ≤ ∑ i, (f i ^ (β : Fin n → ℕ) i).totalDegree :=
                  MvPolynomial.totalDegree_finsetProd _ _
              _ ≤ ∑ i, (β : Fin n → ℕ) i * d i :=
                  Finset.sum_le_sum (fun i _ => MvPolynomial.totalDegree_pow _ _)
          · exact he j
      _ ≤ t + e := by
          have : ∑ i, (β : Fin n → ℕ) i * d i = ∑ i, d i * (β : Fin n → ℕ) i := by
            simp [mul_comm]
          omega
  have hle := linearIndependent_le_span' v hv (W : Set (MvPolynomial (Fin n) F)) hspan
  rw [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_coe] at hle
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at hle
  have h3 : (B n d t).card * Fintype.card ι ≤ W.card := by exact_mod_cast hle
  exact h3.trans Finset.card_image_le



theorem rank_le_prod {F : Type*} [Field F] {n : ℕ} (f : Fin n → MvPolynomial (Fin n) F)
    (hf : AlgebraicIndependent F f) :
    Module.rank (adjoinFamily f) (RatFn F n) ≤ ((∏ i, (f i).totalDegree : ℕ) : Cardinal) := by
  classical
  set K := adjoinFamily f with hK
  set d : Fin n → ℕ := fun i => (f i).totalDegree with hd
  have hdpos : ∀ i, 0 < d i := by
    intro i
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 : f i = MvPolynomial.C ((f i).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    apply hf.transcendental i
    rw [h1]
    exact isAlgebraic_algebraMap _
  apply rank_le
  intro s hs
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin n) F)) s
  have hb' : ∀ a : s, ∃ y : MvPolynomial (Fin n) F,
      toRatFn y = ((b : MvPolynomial (Fin n) F)) • (a : RatFn F n) := fun a => hb a a.2
  choose g hg using hb'
  set c : RatFn F n := toRatFn (b : MvPolynomial (Fin n) F) with hc_def
  have hc : c ≠ 0 := by
    intro h0
    have : (b : MvPolynomial (Fin n) F) = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin n) F) (RatFn F n) (by rw [map_zero]; exact h0)
    exact nonZeroDivisors.coe_ne_zero b this
  have hlin : LinearIndependent K (fun a : s => toRatFn (g a)) := by
    have h1 := hs.map' (LinearMap.mulLeft K c)
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hc))
    have h2 : (fun a : s => toRatFn (g a)) =
        (LinearMap.mulLeft K c) ∘ (fun a : s => (a : RatFn F n)) := by
      funext a
      rw [hg a, Function.comp_apply, LinearMap.mulLeft_apply, Algebra.smul_def]
    rw [h2]; exact h1
  set e := ∑ a : s, (g a).totalDegree
  have he : ∀ a, (g a).totalDegree ≤ e := fun a =>
    Finset.single_le_sum (f := fun a => (g a).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  have hC2 := count_le f hf g hlin e he
  have hC1 := card_S_le_mul_card_B n d hdpos
  set k := Fintype.card s
  set P := ∏ i, d i
  have hstep : ∀ t, k * (S n t).card ≤ P * (S n (t + e)).card := by
    intro t
    calc k * (S n t).card ≤ k * (P * (B n d t).card) := Nat.mul_le_mul_left _ (hC1 t)
      _ = P * ((B n d t).card * k) := by ring
      _ ≤ P * (S n (t + e)).card := Nat.mul_le_mul_left _ (hC2 t)
  have hiter := iterate_bound n k P e hstep
  have hpow : ∀ j : ℕ, k ^ j ≤ P ^ j * (j * e + 1) ^ n := by
    intro j
    calc k ^ j ≤ k ^ j * (S n 0).card := Nat.le_mul_of_pos_right _ (one_le_card_S n 0)
      _ ≤ P ^ j * (S n (j * e)).card := hiter j
      _ ≤ P ^ j * (j * e + 1) ^ n := Nat.mul_le_mul_left _ (card_S_le n _)
  have hkP := le_of_pow_le k P e n hpow
  have hsk : s.card = k := (Fintype.card_coe s).symm
  rw [hsk]
  exact_mod_cast hkP

end P2M_9b45b5b2.RankBound

namespace P2M_9b45b5b2.Greedy

section

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}

/-- the field `F(S0, x_s)` -/
noncomputable def Ks (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (S0 : Set L) (xs : Fin n → L) (s : Finset (Fin n)) : IntermediateField F L :=
  IntermediateField.adjoin F (S0 ∪ xs '' (s : Set (Fin n)))

/-- the degree `[K_s(x_j) : K_s]`, as the degree of the minimal polynomial -/
noncomputable def degf (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (S0 : Set L) (xs : Fin n → L) (s : Finset (Fin n)) (j : Fin n) : ℕ :=
  (minpoly (Ks F S0 xs s) (xs j)).natDegree

lemma base_le_Ks (S0 : Set L) (xs : Fin n → L) (s : Finset (Fin n)) :
    IntermediateField.adjoin F S0 ≤ Ks F S0 xs s :=
  IntermediateField.adjoin.mono F _ _ Set.subset_union_left

lemma Ks_mono (S0 : Set L) (xs : Fin n → L) {s t : Finset (Fin n)} (h : s ⊆ t) :
    Ks F S0 xs s ≤ Ks F S0 xs t :=
  IntermediateField.adjoin.mono F _ _
    (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.mpr h)))

lemma Ks_empty (S0 : Set L) (xs : Fin n → L) :
    Ks F S0 xs ∅ = IntermediateField.adjoin F S0 := by
  simp [Ks]

lemma mem_Ks (S0 : Set L) (xs : Fin n → L) {s : Finset (Fin n)} {j : Fin n} (h : j ∈ s) :
    xs j ∈ Ks F S0 xs s :=
  IntermediateField.subset_adjoin F _ (Or.inr ⟨j, h, rfl⟩)

lemma minpoly_le {E E' : IntermediateField F L} (h : E ≤ E') (x : L) (hx : IsIntegral E x) :
    IsIntegral E' x ∧ (minpoly E' x).natDegree ≤ (minpoly E x).natDegree := by
  set φ : E →+* E' := (IntermediateField.inclusion h).toRingHom with hφ
  set p : Polynomial E' := (minpoly E x).map φ with hp
  have hcomp : (algebraMap E' L).comp φ = algebraMap E L := by
    ext a
    rfl
  have hpx : Polynomial.aeval x p = 0 := by
    rw [hp, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def,
      minpoly.aeval]
  have hmon : p.Monic := (minpoly.monic hx).map φ
  have hint : IsIntegral E' x := ⟨p, hmon, by rwa [Polynomial.aeval_def] at hpx⟩
  refine ⟨hint, ?_⟩
  calc (minpoly E' x).natDegree ≤ p.natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd E' x hpx) hmon.ne_zero
    _ = (minpoly E x).natDegree := Polynomial.natDegree_map φ

lemma tower (S0 : Set L) (xs : Fin n → L) (s : Finset (Fin n)) (c : Fin n)
    (hx : IsIntegral (Ks F S0 xs s) (xs c)) :
    IntermediateField.relfinrank (IntermediateField.adjoin F S0) (Ks F S0 xs (insert c s)) =
      IntermediateField.relfinrank (IntermediateField.adjoin F S0) (Ks F S0 xs s) *
        degf F S0 xs s c := by
  have hle : Ks F S0 xs s ≤ Ks F S0 xs (insert c s) := Ks_mono S0 xs (Finset.subset_insert c s)
  rw [← IntermediateField.relfinrank_mul_relfinrank (base_le_Ks S0 xs s) hle]
  congr 1
  have heq : IntermediateField.extendScalars hle =
      IntermediateField.adjoin (Ks F S0 xs s) {xs c} := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.extendScalars_restrictScalars]
    unfold Ks
    rw [IntermediateField.adjoin_adjoin_left]
    congr 1
    rw [Finset.coe_insert, Set.image_insert_eq]
    ext y
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle, heq, IntermediateField.adjoin.finrank hx]
  rfl

/-- greedy choice of the next variable -/
noncomputable def next (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (S0 : Set L) (xs : Fin n → L) (d : Fin n) (s : Finset (Fin n)) : Fin n :=
  if h : sᶜ.Nonempty then
    Classical.choose (Finset.exists_max_image sᶜ (fun j => degf F S0 xs s j) h)
  else d

lemma next_spec (S0 : Set L) (xs : Fin n → L) (d : Fin n) (s : Finset (Fin n))
    (h : sᶜ.Nonempty) :
    next F S0 xs d s ∉ s ∧ ∀ j ∉ s, degf F S0 xs s j ≤ degf F S0 xs s (next F S0 xs d s) := by
  have hc := Classical.choose_spec (Finset.exists_max_image sᶜ (fun j => degf F S0 xs s j) h)
  have hn : next F S0 xs d s =
      Classical.choose (Finset.exists_max_image sᶜ (fun j => degf F S0 xs s j) h) := by
    rw [next, dif_pos h]
  rw [hn]
  exact ⟨Finset.mem_compl.mp hc.1, fun j hj => hc.2 j (Finset.mem_compl.mpr hj)⟩

/-- the sets of chosen variables -/
noncomputable def Tseq (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (S0 : Set L) (xs : Fin n → L) (d : Fin n) : ℕ → Finset (Fin n)
  | 0 => ∅
  | k + 1 => insert (next F S0 xs d (Tseq F S0 xs d k)) (Tseq F S0 xs d k)

/-- the chosen variables -/
noncomputable def cseq (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (S0 : Set L) (xs : Fin n → L) (d : Fin n) (k : ℕ) : Fin n :=
  next F S0 xs d (Tseq F S0 xs d k)

lemma Tseq_succ (S0 : Set L) (xs : Fin n → L) (d : Fin n) (k : ℕ) :
    Tseq F S0 xs d (k + 1) = insert (cseq F S0 xs d k) (Tseq F S0 xs d k) := rfl

theorem greedy (S0 : Set L) [FiniteDimensional (IntermediateField.adjoin F S0) L]
    (xs : Fin n → L) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ j : Fin n,
      let K : IntermediateField F L :=
        IntermediateField.adjoin F (S0 ∪ {y | ∃ ℓ : Fin n, ℓ.val + 1 < k ∧ y = xs (σ ℓ)})
      Module.rank K (IntermediateField.adjoin K {xs j}) ^ k ≤
        Module.rank (IntermediateField.adjoin F S0) L := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨1, fun k hk1 hkn => absurd hkn (by omega)⟩
  have hD : 0 < Module.finrank (IntermediateField.adjoin F S0) L := Module.finrank_pos
  have hint : ∀ s j, IsIntegral (Ks F S0 xs s) (xs j) := fun s j =>
    (minpoly_le (base_le_Ks S0 xs s) (xs j)
      (IsIntegral.of_finite (IntermediateField.adjoin F S0) (xs j))).1
  have hdeg_mono : ∀ s t j, s ⊆ t → degf F S0 xs t j ≤ degf F S0 xs s j := fun s t j h =>
    (minpoly_le (Ks_mono S0 xs h) (xs j) (hint s j)).2
  have hdeg_pos : ∀ s j, 1 ≤ degf F S0 xs s j := fun s j => minpoly.natDegree_pos (hint s j)
  have hdeg_one : ∀ s j, j ∈ s → degf F S0 xs s j = 1 := by
    intro s j hj
    have h1 : xs j = algebraMap (Ks F S0 xs s) L ⟨xs j, mem_Ks S0 xs hj⟩ := rfl
    unfold degf
    rw [h1, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
  set d : Fin n := ⟨0, hn⟩ with hd
  have hcompl : ∀ k, (Tseq F S0 xs d k).card = k → k < n → (Tseq F S0 xs d k)ᶜ.Nonempty := by
    intro k h1 hk
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, h1]
    omega
  have hcard : ∀ k, k ≤ n → (Tseq F S0 xs d k).card = k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hnot : cseq F S0 xs d k ∉ Tseq F S0 xs d k :=
        (next_spec S0 xs d _ (hcompl k h1 (by omega))).1
      rw [Tseq_succ, Finset.card_insert_of_notMem hnot, h1]
  have hcompl' : ∀ k, k < n → (Tseq F S0 xs d k)ᶜ.Nonempty := fun k hk =>
    hcompl k (hcard k hk.le) hk
  have hspec : ∀ k, k < n → cseq F S0 xs d k ∉ Tseq F S0 xs d k ∧
      ∀ j ∉ Tseq F S0 xs d k, degf F S0 xs (Tseq F S0 xs d k) j ≤
        degf F S0 xs (Tseq F S0 xs d k) (cseq F S0 xs d k) := fun k hk =>
    next_spec S0 xs d _ (hcompl' k hk)
  have hmono : ∀ ℓ k, ℓ ≤ k → Tseq F S0 xs d ℓ ⊆ Tseq F S0 xs d k := by
    intro ℓ k hlk
    induction k, hlk using Nat.le_induction with
    | base => exact subset_rfl
    | succ k _ ih =>
      exact ih.trans (by rw [Tseq_succ]; exact Finset.subset_insert _ _)
  have hmem : ∀ ℓ k, ℓ < k → cseq F S0 xs d ℓ ∈ Tseq F S0 xs d k := by
    intro ℓ k hlk
    apply hmono (ℓ + 1) k hlk
    rw [Tseq_succ]
    exact Finset.mem_insert_self _ _
  have himage : ∀ k, Tseq F S0 xs d k = (Finset.range k).image (cseq F S0 xs d) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Tseq_succ, ih, Finset.range_add_one, Finset.image_insert]
  have hanti : ∀ m, m + 1 < n → degf F S0 xs (Tseq F S0 xs d (m + 1)) (cseq F S0 xs d (m + 1)) ≤
      degf F S0 xs (Tseq F S0 xs d m) (cseq F S0 xs d m) := by
    intro m hm
    have h1 := hdeg_mono (Tseq F S0 xs d m) (Tseq F S0 xs d (m + 1)) (cseq F S0 xs d (m + 1))
      (hmono m (m + 1) (by omega))
    have h2 : cseq F S0 xs d (m + 1) ∉ Tseq F S0 xs d m := fun h =>
      (hspec (m + 1) hm).1 (hmono m (m + 1) (by omega) h)
    exact h1.trans ((hspec m (by omega)).2 _ h2)
  have hanti' : ∀ m k, m ≤ k → k < n →
      degf F S0 xs (Tseq F S0 xs d k) (cseq F S0 xs d k) ≤
        degf F S0 xs (Tseq F S0 xs d m) (cseq F S0 xs d m) := by
    intro m k hmk
    induction k, hmk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k _ ih =>
      intro hk
      exact (hanti k hk).trans (ih (by omega))
  have hrel : ∀ k, IntermediateField.relfinrank (IntermediateField.adjoin F S0)
      (Ks F S0 xs (Tseq F S0 xs d k)) =
        ∏ m ∈ Finset.range k, degf F S0 xs (Tseq F S0 xs d m) (cseq F S0 xs d m) := by
    intro k
    induction k with
    | zero =>
      rw [Finset.prod_range_zero]
      show IntermediateField.relfinrank (IntermediateField.adjoin F S0) (Ks F S0 xs ∅) = 1
      rw [Ks_empty, IntermediateField.relfinrank_self]
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih, Tseq_succ,
        tower S0 xs (Tseq F S0 xs d k) (cseq F S0 xs d k) (hint _ _)]
  have hrelD : ∀ s, IntermediateField.relfinrank (IntermediateField.adjoin F S0) (Ks F S0 xs s) ≤
      Module.finrank (IntermediateField.adjoin F S0) L := fun s =>
    Nat.le_of_dvd hD (IntermediateField.relfinrank_dvd_finrank_top_of_le (base_le_Ks S0 xs s))
  have hcinj : Function.Injective (fun ℓ : Fin n => cseq F S0 xs d ℓ.val) := by
    intro ℓ ℓ' h0
    have h : cseq F S0 xs d ℓ.val = cseq F S0 xs d ℓ'.val := h0
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hlt
    · have h1 := hmem ℓ.val ℓ'.val hlt
      rw [h] at h1
      exact (hspec ℓ'.val ℓ'.isLt).1 h1
    · have h1 := hmem ℓ'.val ℓ.val hlt
      rw [← h] at h1
      exact (hspec ℓ.val ℓ.isLt).1 h1
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hcinj), fun k hk1 hkn j => ?_⟩
  intro K
  have hK : K = Ks F S0 xs (Tseq F S0 xs d (k - 1)) := by
    show IntermediateField.adjoin F _ = IntermediateField.adjoin F _
    congr 1
    congr 1
    ext y
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      refine ⟨cseq F S0 xs d ℓ.val, ?_, rfl⟩
      rw [Finset.mem_coe, himage]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    · rintro ⟨j', hj', rfl⟩
      rw [Finset.mem_coe, himage, Finset.mem_image] at hj'
      obtain ⟨m, hm, rfl⟩ := hj'
      rw [Finset.mem_range] at hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      show m + 1 < k
      omega
  clear_value K
  subst hK
  have hmain : degf F S0 xs (Tseq F S0 xs d (k - 1)) j ^ k ≤
      Module.finrank (IntermediateField.adjoin F S0) L := by
    have ha : degf F S0 xs (Tseq F S0 xs d (k - 1)) j ≤
        degf F S0 xs (Tseq F S0 xs d (k - 1)) (cseq F S0 xs d (k - 1)) := by
      by_cases hj : j ∈ Tseq F S0 xs d (k - 1)
      · rw [hdeg_one _ _ hj]
        exact hdeg_pos _ _
      · exact (hspec (k - 1) (by omega)).2 j hj
    have hprod : degf F S0 xs (Tseq F S0 xs d (k - 1)) (cseq F S0 xs d (k - 1)) ^ k ≤
        ∏ m ∈ Finset.range k, degf F S0 xs (Tseq F S0 xs d m) (cseq F S0 xs d m) := by
      have := Finset.pow_card_le_prod (Finset.range k)
        (fun m => degf F S0 xs (Tseq F S0 xs d m) (cseq F S0 xs d m))
        (degf F S0 xs (Tseq F S0 xs d (k - 1)) (cseq F S0 xs d (k - 1)))
        (fun m hm => hanti' m (k - 1) (by rw [Finset.mem_range] at hm; omega) (by omega))
      rwa [Finset.card_range] at this
    calc degf F S0 xs (Tseq F S0 xs d (k - 1)) j ^ k
        ≤ degf F S0 xs (Tseq F S0 xs d (k - 1)) (cseq F S0 xs d (k - 1)) ^ k :=
          Nat.pow_le_pow_left ha k
      _ ≤ ∏ m ∈ Finset.range k, degf F S0 xs (Tseq F S0 xs d m) (cseq F S0 xs d m) := hprod
      _ = IntermediateField.relfinrank (IntermediateField.adjoin F S0)
            (Ks F S0 xs (Tseq F S0 xs d k)) := (hrel k).symm
      _ ≤ Module.finrank (IntermediateField.adjoin F S0) L := hrelD _
  haveI : FiniteDimensional (Ks F S0 xs (Tseq F S0 xs d (k - 1)))
      (IntermediateField.adjoin (Ks F S0 xs (Tseq F S0 xs d (k - 1))) {xs j}) :=
    IntermediateField.adjoin.finiteDimensional (hint _ j)
  rw [← Module.finrank_eq_rank (Ks F S0 xs (Tseq F S0 xs d (k - 1)))
      (IntermediateField.adjoin (Ks F S0 xs (Tseq F S0 xs d (k - 1))) {xs j}),
    IntermediateField.adjoin.finrank (hint _ j),
    ← Module.finrank_eq_rank (IntermediateField.adjoin F S0) L]
  have hmain' : (minpoly (Ks F S0 xs (Tseq F S0 xs d (k - 1))) (xs j)).natDegree ^ k ≤
      Module.finrank (IntermediateField.adjoin F S0) L := hmain
  exact_mod_cast hmain'

end

end P2M_9b45b5b2.Greedy

theorem solution {F : Type*} [Field F] {n : ℕ} (f : Fin n → MvPolynomial (Fin n) F)
    (hf : AlgebraicIndependent F f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ j : Fin n,
      let K : IntermediateField F (RatFn F n) :=
        IntermediateField.adjoin F
          (Set.range (fun i => toRatFn (f i)) ∪
            {y | ∃ ℓ : Fin n, ℓ.val + 1 < k ∧ y = toRatFn (MvPolynomial.X (σ ℓ) : MvPolynomial (Fin n) F)})
      Module.rank K (IntermediateField.adjoin K {toRatFn (MvPolynomial.X j : MvPolynomial (Fin n) F)}) ^ k ≤
        Module.rank (adjoinFamily f) (RatFn F n) := by
  have hrank := P2M_9b45b5b2.RankBound.rank_le_prod f hf
  haveI hfin : FiniteDimensional (IntermediateField.adjoin F (Set.range (fun i => toRatFn (f i))))
      (RatFn F n) :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank (Cardinal.nat_lt_aleph0 _))
  exact P2M_9b45b5b2.Greedy.greedy (Set.range (fun i => toRatFn (f i)))
    (fun i => toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F))

#print axioms solution
