-- Prove2me | solution 1 for SensLabelCover.DH.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:55:41.072172+00:00
-- url     : https://prove2.me/submissions/5224e9e2-d814-45f6-a947-32c1ef12b1f5

import Mathlib
import Definitions.hex_0a.hex_e5.Def_SensLabelCover_DH_Sensitivity

namespace Sol
open SensLabelCover.DH
open scoped BigOperators

lemma toReal_le_one {α : Type} (μ : PMF α) (x : α) : (μ x).toReal ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one μ x)
  simpa using this

lemma sum_toReal {α : Type} [Fintype α] (μ : PMF α) : ∑ x, (μ x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top μ x)]
  have := PMF.tsum_coe μ
  rw [tsum_fintype] at this
  rw [this]; simp

lemma expect_bdd {α : Type} [Fintype α] (f : α → ℝ) (γ : PMF α) :
    -(∑ x, |f x|) ≤ expect γ f := by
  unfold expect
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum; intro x _
  have h1 := toReal_le_one γ x
  have h0 : 0 ≤ (γ x).toReal := ENNReal.toReal_nonneg
  have h2 : -((γ x).toReal * |f x|) ≤ (γ x).toReal * f x := by nlinarith [neg_abs_le (f x)]
  nlinarith [abs_nonneg (f x)]

lemma bdd {O : Type} [Fintype O] (d : O → O → ℝ) (μ ν : PMF O) :
    BddBelow ((fun γ : PMF (O × O) => expect γ (fun p => d p.1 p.2)) '' {γ | IsCoupling μ ν γ}) :=
  ⟨-(∑ x : O × O, |d x.1 x.2|), by rintro _ ⟨γ, _, rfl⟩; exact expect_bdd _ γ⟩

lemma prod_coupling {O : Type} (μ ν : PMF O) :
    IsCoupling μ ν (μ.bind fun x => ν.map (Prod.mk x)) := by
  constructor
  · rw [PMF.map_bind]
    simp only [PMF.map_comp]
    have : ∀ x : O, ν.map (Prod.fst ∘ Prod.mk x) = PMF.pure x := fun x => by
      have : (Prod.fst ∘ Prod.mk x : O → O) = Function.const O x := rfl
      rw [this, PMF.map_const]
    simp only [this, PMF.bind_pure]
  · rw [PMF.map_bind]
    simp only [PMF.map_comp]
    have : ∀ x : O, ν.map (Prod.snd ∘ Prod.mk x) = ν := fun x => by
      have : (Prod.snd ∘ Prod.mk x : O → O) = id := rfl
      rw [this, PMF.map_id]
    simp only [this, PMF.bind_const]

lemma emd_le {O : Type} [Fintype O] (d : O → O → ℝ) (μ ν : PMF O) (γ : PMF (O × O))
    (h : IsCoupling μ ν γ) : emd d μ ν ≤ expect γ (fun p => d p.1 p.2) :=
  csInf_le (bdd d μ ν) ⟨γ, h, rfl⟩

lemma approx {O : Type} [Fintype O] (d : O → O → ℝ) (μ ν : PMF O) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ, IsCoupling μ ν γ ∧ expect γ (fun p => d p.1 p.2) < emd d μ ν + ε := by
  have hne : ((fun γ : PMF (O × O) => expect γ (fun p => d p.1 p.2)) ''
      {γ | IsCoupling μ ν γ}).Nonempty := ⟨_, _, prod_coupling μ ν, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (emd d μ ν) hε)
  exact ⟨γ, hγ, h⟩

lemma glue {A OX : Type} (π : PMF A) (κ : A → PMF (OX × OX)) (P Q : A → PMF OX)
    (hκ : ∀ a, IsCoupling (P a) (Q a) (κ a)) : IsCoupling (π.bind P) (π.bind Q) (π.bind κ) := by
  constructor
  · rw [PMF.map_bind]; congr 1; funext a; exact (hκ a).1
  · rw [PMF.map_bind]; congr 1; funext a; exact (hκ a).2

lemma expect_bind {A B : Type} [Fintype A] [Fintype B] (π : PMF A) (κ : A → PMF B) (f : B → ℝ) :
    expect (π.bind κ) f = ∑ a, (π a).toReal * expect (κ a) f := by
  unfold expect
  simp only [PMF.bind_apply, tsum_fintype]
  have : ∀ b, (∑ a, π a * κ a b).toReal = ∑ a, (π a).toReal * (κ a b).toReal := by
    intro b
    rw [ENNReal.toReal_sum (fun a _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    simp [ENNReal.toReal_mul]
  simp only [this, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

lemma core {A OX : Type} [Fintype A] [Fintype OX] (dX : OX → OX → ℝ) (π : PMF A)
    (P Q : A → PMF OX) (c : A → ℝ) (h : ∀ a, emd dX (P a) (Q a) ≤ c a) :
    emd dX (π.bind P) (π.bind Q) ≤ ∑ a, (π a).toReal * c a := by
  apply le_of_forall_pos_le_add; intro ε hε
  choose κ hκ hcost using fun a => approx dX (P a) (Q a) ε hε
  refine (emd_le dX _ _ _ (glue π κ P Q hκ)).trans ?_
  rw [expect_bind]
  calc ∑ a, (π a).toReal * expect (κ a) (fun p => dX p.1 p.2)
      ≤ ∑ a, (π a).toReal * (c a + ε) := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (by linarith [hcost a, h a]) ENNReal.toReal_nonneg
    _ = ∑ a, (π a).toReal * c a + ε := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Lipschitz lifting. -/
lemma lip {OX OY : Type} [Fintype OX] [Fintype OY] (dX : OX → OX → ℝ) (dY : OY → OY → ℝ)
    (R : OY → PMF OX) (CR : ℝ) (hLip : ∀ y y' : OY, emd dX (R y) (R y') ≤ CR * dY y y')
    (μ ν : PMF OY) : emd dX (μ.bind R) (ν.bind R) ≤ CR * emd dY μ ν := by
  have key : ∀ γ : PMF (OY × OY), IsCoupling μ ν γ →
      emd dX (μ.bind R) (ν.bind R) ≤ CR * expect γ (fun p => dY p.1 p.2) := by
    intro γ hγ
    have h1 : μ.bind R = γ.bind (fun p => R p.1) := by rw [← hγ.1, PMF.bind_map]; rfl
    have h2 : ν.bind R = γ.bind (fun p => R p.2) := by rw [← hγ.2, PMF.bind_map]; rfl
    rw [h1, h2]
    refine (core dX γ _ _ (fun p => CR * dY p.1 p.2) (fun p => hLip p.1 p.2)).trans (le_of_eq ?_)
    unfold expect; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; ring
  rcases le_or_gt 0 CR with hC | hC
  · apply le_of_forall_pos_le_add; intro δ hδ
    obtain ⟨γ, hγ, hc⟩ := approx dY μ ν (δ / (CR + 1)) (by positivity)
    have h3 : CR * (δ / (CR + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    have := key γ hγ
    nlinarith
  · have := key _ (prod_coupling μ ν)
    have h4 := emd_le dY μ ν _ (prod_coupling μ ν)
    nlinarith


lemma expect_pure {B : Type} [Fintype B] (b : B) (f : B → ℝ) : expect (PMF.pure b) f = f b := by
  classical
  unfold expect
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx; simp [PMF.pure_apply, hx]
  · intro h; exact absurd (Finset.mem_univ b) h

lemma expect_map {A B : Type} [Fintype A] [Fintype B] (p : PMF A) (h : A → B) (f : B → ℝ) :
    expect (p.map h) f = expect p (f ∘ h) := by
  rw [← PMF.bind_pure_comp, expect_bind]
  unfold expect
  apply Finset.sum_congr rfl; intro a _
  have := expect_pure (h a) f
  unfold expect at this
  simp only [Function.comp] at this ⊢
  rw [this]

lemma marg {O : Type} [Fintype O] (γ : PMF (O × O)) (y0 : O) :
    (γ.map Prod.fst) y0 = ∑ z, γ (y0, z) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single y0]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ y0) h

open Classical in
lemma map_mk_apply {O : Type} [Fintype O] (p : PMF O) (y y0 z0 : O) :
    (p.map (Prod.mk y)) (y0, z0) = if y = y0 then p z0 else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  by_cases h : y = y0
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single z0]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ z0) h
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro a _
    simp [Prod.ext_iff, Ne.symm h]

lemma disint {O : Type} [Fintype O] (ν : PMF O) (γ : PMF (O × O)) (hγ : γ.map Prod.fst = ν) :
    ∃ K : O → PMF O, ν.bind (fun y => (K y).map (Prod.mk y)) = γ := by
  classical
  have hm : ∀ y, ν y = ∑ z, γ (y, z) := fun y => by rw [← hγ, marg]
  refine ⟨fun y => if h : ν y = 0 then PMF.pure y else
    PMF.ofFintype (fun z => γ (y, z) / ν y) (by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← hm y]
      exact ENNReal.mul_inv_cancel h (PMF.apply_ne_top ν y)), ?_⟩
  ext ⟨y0, z0⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single y0]
  · rw [map_mk_apply, if_pos rfl]
    by_cases h : ν y0 = 0
    · rw [h, zero_mul]
      have h0 := hm y0
      rw [h] at h0
      exact ((Finset.sum_eq_zero_iff.1 h0.symm) z0 (Finset.mem_univ _)).symm
    · simp only [dif_neg h, PMF.ofFintype_apply]
      exact ENNReal.mul_div_cancel h (PMF.apply_ne_top ν y0)
  · intro b _ hb
    rw [map_mk_apply, if_neg hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ y0) h

lemma tri {O : Type} [Fintype O] (d : O → O → ℝ) (hd : IsPseudoCost d) (μ ν ρ : PMF O) :
    emd d μ ρ ≤ emd d μ ν + emd d ν ρ := by
  apply le_of_forall_pos_le_add; intro ε hε
  obtain ⟨γ1, hγ1, hc1⟩ := approx d μ ν (ε / 2) (by positivity)
  obtain ⟨γ2, hγ2, hc2⟩ := approx d ν ρ (ε / 2) (by positivity)
  obtain ⟨K, hK⟩ := disint ν γ2 hγ2.1
  have hρ : ν.bind K = ρ := by
    rw [← hγ2.2, ← hK, PMF.map_bind]
    congr 1; funext y
    rw [PMF.map_comp]
    have : (Prod.snd ∘ Prod.mk y : O → O) = id := rfl
    rw [this, PMF.map_id]
  have hcoup : IsCoupling μ ρ (γ1.bind (fun p => (K p.2).map (Prod.mk p.1))) := by
    constructor
    · rw [PMF.map_bind]
      have : (fun p : O × O => ((K p.2).map (Prod.mk p.1)).map Prod.fst)
          = PMF.pure ∘ Prod.fst := by
        funext p
        rw [PMF.map_comp]
        have : (Prod.fst ∘ Prod.mk p.1 : O → O) = Function.const O p.1 := rfl
        rw [this, PMF.map_const]; rfl
      rw [this, PMF.bind_pure_comp, hγ1.1]
    · rw [PMF.map_bind]
      have : (fun p : O × O => ((K p.2).map (Prod.mk p.1)).map Prod.snd) = K ∘ Prod.snd := by
        funext p
        rw [PMF.map_comp]
        have : (Prod.snd ∘ Prod.mk p.1 : O → O) = id := rfl
        rw [this, PMF.map_id]; rfl
      rw [this, ← PMF.bind_map, hγ1.2, hρ]
  refine (emd_le d _ _ _ hcoup).trans ?_
  rw [expect_bind]
  -- G y = E_{K y} d(y, ·)
  have hstep : ∀ p : O × O, expect ((K p.2).map (Prod.mk p.1)) (fun q => d q.1 q.2)
      ≤ d p.1 p.2 + expect ((K p.2).map (Prod.mk p.2)) (fun q => d q.1 q.2) := by
    intro p
    rw [expect_map, expect_map]
    unfold expect
    have h1 : d p.1 p.2 = ∑ z, ((K p.2) z).toReal * d p.1 p.2 := by
      rw [← Finset.sum_mul, sum_toReal, one_mul]
    rw [h1, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro z _
    simp only [Function.comp]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hd.triangle _ _ _) ENNReal.toReal_nonneg
  have h2 : expect γ2 (fun q => d q.1 q.2)
      = ∑ y, (ν y).toReal * expect ((K y).map (Prod.mk y)) (fun q => d q.1 q.2) := by
    rw [← hK, expect_bind]
  have h3 : ∑ p : O × O, (γ1 p).toReal *
        expect ((K p.2).map (Prod.mk p.2)) (fun q => d q.1 q.2)
      = ∑ y, (ν y).toReal * expect ((K y).map (Prod.mk y)) (fun q => d q.1 q.2) := by
    have := expect_map γ1 Prod.snd
      (fun y => expect ((K y).map (Prod.mk y)) (fun q => d q.1 q.2))
    rw [hγ1.2] at this
    unfold expect at this ⊢
    exact this.symm
  calc ∑ p : O × O, (γ1 p).toReal * expect ((K p.2).map (Prod.mk p.1)) (fun q => d q.1 q.2)
      ≤ ∑ p : O × O, (γ1 p).toReal *
          (d p.1 p.2 + expect ((K p.2).map (Prod.mk p.2)) (fun q => d q.1 q.2)) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hstep p) ENNReal.toReal_nonneg
    _ = expect γ1 (fun q => d q.1 q.2) + expect γ2 (fun q => d q.1 q.2) := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [h3, ← h2]; rfl
    _ ≤ emd d μ ν + emd d ν ρ + ε := by linarith

lemma emd_self {O : Type} [Fintype O] (d : O → O → ℝ) (hd : IsPseudoCost d) (μ : PMF O) :
    emd d μ μ ≤ 0 := by
  have hc : IsCoupling μ μ (μ.map fun x => (x, x)) := by
    constructor
    · rw [PMF.map_comp]; exact PMF.map_id μ
    · rw [PMF.map_comp]; exact PMF.map_id μ
  refine (emd_le d μ μ _ hc).trans (le_of_eq ?_)
  rw [expect_map]; unfold expect
  apply Finset.sum_eq_zero; intro x _
  simp [hd.self]

lemma path_trans {S : Type} (adj : S → S → Prop) {n k : ℕ} {I J L : S}
    (h2 : SwapPath adj k J L) : SwapPath adj n I J → SwapPath adj (n + k) I L := by
  induction h2 with
  | refl => intro h1; exact h1
  | step _ hadj ih => intro h1; exact SwapPath.step (ih h1) hadj


lemma expect_ub {α : Type} [Fintype α] (f : α → ℝ) (γ : PMF α) : expect γ f ≤ ∑ x, |f x| := by
  unfold expect
  apply Finset.sum_le_sum; intro x _
  have h1 := toReal_le_one γ x
  have h0 : 0 ≤ (γ x).toReal := ENNReal.toReal_nonneg
  have h2 : (γ x).toReal * f x ≤ (γ x).toReal * |f x| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) h0
  nlinarith [abs_nonneg (f x)]

lemma emd_ub {O : Type} [Fintype O] (d : O → O → ℝ) (μ ν : PMF O) :
    emd d μ ν ≤ ∑ x : O × O, |d x.1 x.2| :=
  (emd_le d μ ν _ (prod_coupling μ ν)).trans (expect_ub _ _)

lemma cost_nonneg {O : Type} (d : O → O → ℝ) (hd : IsPseudoCost d) (x y : O) : 0 ≤ d x y := by
  have := hd.triangle x y x
  rw [hd.self, hd.symm y x] at this
  linarith

lemma emd_nonneg {O : Type} [Fintype O] (d : O → O → ℝ) (hd : IsPseudoCost d) (μ ν : PMF O) :
    0 ≤ emd d μ ν := by
  unfold emd
  have hne : ((fun γ : PMF (O × O) => expect γ fun p => d p.1 p.2) ''
      {γ | IsCoupling μ ν γ}).Nonempty := ⟨_, _, prod_coupling μ ν, rfl⟩
  apply le_csInf hne
  rintro _ ⟨γ, _, rfl⟩
  unfold expect
  exact Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg (cost_nonneg d hd _ _)

lemma sens_bdd {S O : Type} [Fintype O] (adj : S → S → Prop) (d : O → O → ℝ) (𝓕 : Set S)
    (A : S → PMF O) : BddAbove {x : ℝ | ∃ I ∈ 𝓕, ∃ J, adj I J ∧ x = emd d (A I) (A J)} :=
  ⟨∑ x : O × O, |d x.1 x.2|, by rintro _ ⟨I, _, J, _, rfl⟩; exact emd_ub d _ _⟩

lemma sens_nonneg {S O : Type} [Fintype O] (adj : S → S → Prop) (d : O → O → ℝ)
    (hd : IsPseudoCost d) (𝓕 : Set S) (A : S → PMF O) : 0 ≤ swapSens adj d 𝓕 A := by
  unfold swapSens
  apply Real.sSup_nonneg
  rintro _ ⟨I, _, J, _, rfl⟩
  exact emd_nonneg d hd _ _

end Sol

open SensLabelCover.DH in
theorem solution {S T OX OY : Type} [Fintype OX] [Fintype OY]
    (adjS : S → S → Prop) (adjT : T → T → Prop) (dX : OX → OX → ℝ) (dY : OY → OY → ℝ)
    (hdX : IsPseudoCost dX) (hdY : IsPseudoCost dY)
    (𝓧 : Set S) (h𝓧 : SwapClosed adjS 𝓧) (𝒯 : S → T) (ℛ : S → PMF OY → PMF OX)
    (CT CR DR : ℝ) (hpar : IsTransferParams adjS adjT dX dY 𝓧 𝒯 ℛ CT CR DR)
    (𝓨 : Set T) (h𝓨 : SwapClosed adjT 𝓨) (h𝒯𝓨 : ∀ I ∈ 𝓧, 𝒯 I ∈ 𝓨) (A : T → PMF OY) :
    swapSens adjS dX 𝓧 (fun I => ℛ I (A (𝒯 I))) ≤ CT * CR * swapSens adjT dY 𝓨 A + DR ∧
      ∀ L : ℝ, 0 < CT * CR → L ≤ swapSens adjS dX 𝓧 (fun I => ℛ I (A (𝒯 I))) →
        (L - DR) / (CT * CR) ≤ swapSens adjT dY 𝓨 A := by
  obtain ⟨hCT, hCR, hDR, hp1, hp2, hp3⟩ := hpar
  have hs0 := Sol.sens_nonneg adjT dY hdY 𝓨 A
  have hpath : ∀ (n : ℕ) (I J : T), SwapPath adjT n I J → I ∈ 𝓨 →
      J ∈ 𝓨 ∧ emd dY (A I) (A J) ≤ n * swapSens adjT dY 𝓨 A := by
    intro n I J hp
    induction hp with
    | refl I =>
      intro hI
      exact ⟨hI, by simpa using Sol.emd_self dY hdY _⟩
    | @step n I J K _ hadj ih =>
      intro hI
      obtain ⟨hJ, hemd⟩ := ih hI
      refine ⟨h𝓨 J hJ K hadj, ?_⟩
      have h1 := Sol.tri dY hdY (A I) (A J) (A K)
      have h2 : emd dY (A J) (A K) ≤ swapSens adjT dY 𝓨 A :=
        le_csSup (Sol.sens_bdd adjT dY 𝓨 A) ⟨J, hJ, K, hadj, rfl⟩
      push_cast; linarith
  have hmain : swapSens adjS dX 𝓧 (fun I => ℛ I (A (𝒯 I))) ≤
      CT * CR * swapSens adjT dY 𝓨 A + DR := by
    set sT := swapSens adjT dY 𝓨 A with hsT
    unfold swapSens
    apply Real.sSup_le
    · rintro _ ⟨I, hI, J, hadj, rfl⟩
      have hJ := h𝓧 I hI J hadj
      obtain ⟨n, hn, hnle⟩ := hp1 I hI J hJ hadj
      obtain ⟨_, hemd⟩ := hpath n _ _ hn (h𝒯𝓨 I hI)
      have h1 := Sol.tri dX hdX (ℛ I (A (𝒯 I))) (ℛ I (A (𝒯 J))) (ℛ J (A (𝒯 J)))
      have h2 := hp2 I hI (A (𝒯 I)) (A (𝒯 J))
      have h3 := hp3 I hI J hJ hadj (A (𝒯 J))
      have h4 : CR * emd dY (A (𝒯 I)) (A (𝒯 J)) ≤ CR * (CT * swapSens adjT dY 𝓨 A) :=
        mul_le_mul_of_nonneg_left (hemd.trans (mul_le_mul_of_nonneg_right hnle hs0)) hCR
      linarith
    · have : 0 ≤ CT * CR * swapSens adjT dY 𝓨 A := by positivity
      linarith
  refine ⟨hmain, fun L hpos hL => ?_⟩
  rw [div_le_iff₀ hpos]
  linarith [mul_comm (swapSens adjT dY 𝓨 A) (CT * CR)]
