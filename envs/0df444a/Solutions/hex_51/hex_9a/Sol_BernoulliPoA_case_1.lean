-- Prove2me | solution 1 for BernoulliPoA.case_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:31:43.296008+00:00
-- url     : https://prove2.me/submissions/69359ff9-5347-4f3b-9268-05d7479538ea

import Mathlib
import Definitions.hex_42.hex_98.Def_CongestionPoA_AsymSum_Model
import Definitions.hex_7f.hex_a6.Def_BernoulliPoA_IsCostClass
import Definitions.hex_3b.hex_43.Def_BernoulliPoA_PPoA
import Definitions.hex_7f.hex_4f.Def_BernoulliPoA_InClassQ
import Definitions.hex_bf.hex_bd.Def_BernoulliPoA_binomGame
open CongestionPoA.AsymSum
open BernoulliPoA

section Core
variable {ι : Type*} [DecidableEq ι]

noncomputable def TT (p : ι → ℝ) (U A : Finset ι) (f : ℕ → ℝ) : ℝ :=
  ∑ J ∈ A.powerset, (∏ j ∈ A, if j ∈ J then p j else 1 - p j) * f ((J ∩ U).card)

noncomputable def BB (q : ℝ) (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) * g j

lemma TT_insert (p : ι → ℝ) (U A : Finset ι) (f : ℕ → ℝ) (a : ι) (ha : a ∉ A) :
    TT p U (insert a A) f = (1 - p a) * TT p U A f +
      p a * TT p U A (fun m => f (m + if a ∈ U then 1 else 0)) := by
  unfold TT
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro J hJ
    have hJA := Finset.mem_powerset.mp hJ
    have haJ : a ∉ J := fun h => ha (hJA h)
    rw [Finset.prod_insert ha, if_neg haJ]; ring
  · apply Finset.sum_congr rfl
    intro J hJ
    have hJA := Finset.mem_powerset.mp hJ
    have haJ : a ∉ J := fun h => ha (hJA h)
    rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self a J)]
    have h1 : ∏ j ∈ A, (if j ∈ insert a J then p j else 1 - p j) =
        ∏ j ∈ A, (if j ∈ J then p j else 1 - p j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have : j ≠ a := fun h => ha (h ▸ hj)
      simp [this]
    have h2 : ((insert a J) ∩ U).card = (J ∩ U).card + if a ∈ U then 1 else 0 := by
      by_cases haU : a ∈ U
      · rw [Finset.insert_inter_of_mem haU, if_pos haU, Finset.card_insert_of_notMem]
        intro h; exact haJ (Finset.mem_inter.mp h).1
      · rw [Finset.insert_inter_of_notMem haU, if_neg haU, add_zero]
    rw [h1, h2]; ring

lemma TT_empty (p : ι → ℝ) (U : Finset ι) (f : ℕ → ℝ) : TT p U ∅ f = f 0 := by
  simp [TT]

lemma TT_mono (p : ι → ℝ) (U A : Finset ι) (f g : ℕ → ℝ) (hp : ∀ j ∈ A, 0 ≤ p j ∧ p j ≤ 1)
    (h : ∀ m, f m ≤ g m) : TT p U A f ≤ TT p U A g := by
  unfold TT
  apply Finset.sum_le_sum
  intro J _
  apply mul_le_mul_of_nonneg_left (h _)
  apply Finset.prod_nonneg
  intro j hj
  have := hp j hj
  split_ifs <;> linarith

lemma TT_lin (p : ι → ℝ) (U A : Finset ι) (f g : ℕ → ℝ) (a b : ℝ) :
    TT p U A (fun m => a * f m + b * g m) = a * TT p U A f + b * TT p U A g := by
  unfold TT
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _; ring

lemma TT_smul (p : ι → ℝ) (U A : Finset ι) (f : ℕ → ℝ) (a : ℝ) :
    TT p U A (fun m => a * f m) = a * TT p U A f := by
  unfold TT
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _; ring

lemma TT_const (p : ι → ℝ) (U A : Finset ι) (c : ℝ) : TT p U A (fun _ => c) = c := by
  induction A using Finset.induction_on with
  | empty => simp [TT_empty]
  | insert a A ha ih => rw [TT_insert p U A _ a ha, ih]; ring

lemma TT_congr (p : ι → ℝ) (U U' A : Finset ι) (f : ℕ → ℝ) (h : ∀ j ∈ A, (j ∈ U ↔ j ∈ U')) :
    TT p U A f = TT p U' A f := by
  unfold TT
  apply Finset.sum_congr rfl
  intro J hJ
  have hJA := Finset.mem_powerset.mp hJ
  have : J ∩ U = J ∩ U' := by
    ext j
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h j (hJA h1)).mp h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h j (hJA h1)).mpr h2⟩
  rw [this]

lemma BB_zero (q : ℝ) (g : ℕ → ℝ) : BB q g 0 = g 0 := by simp [BB]

lemma BB_succ (q : ℝ) (g : ℕ → ℝ) (m : ℕ) :
    BB q g (m+1) = (1 - q) * BB q g m + q * BB q (fun j => g (j+1)) m := by
  unfold BB
  have h1 : ∀ j ∈ Finset.range (m+1),
      ((m+1).choose (j+1) : ℝ) * q ^ (j+1) * (1 - q) ^ (m + 1 - (j+1)) * g (j+1) =
        q * ((m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) * g (j+1)) +
          (m.choose (j+1) : ℝ) * q ^ (j+1) * (1 - q) ^ (m - j) * g (j+1) := by
    intro j _
    rw [Nat.choose_succ_succ, show m + 1 - (j+1) = m - j by omega]
    push_cast; ring
  have h2 : ∑ j ∈ Finset.range (m+1), (m.choose (j+1) : ℝ) * q ^ (j+1) * (1 - q) ^ (m - j) * g (j+1) =
      ∑ j ∈ Finset.range m, (1 - q) *
        ((m.choose (j+1) : ℝ) * q ^ (j+1) * (1 - q) ^ (m - (j+1)) * g (j+1)) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have : m - j = (m - (j+1)) + 1 := by omega
    rw [this, pow_succ]; ring
  have h3 : (1 - q) * ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) * g j =
      (∑ j ∈ Finset.range m, (1 - q) *
        ((m.choose (j+1) : ℝ) * q ^ (j+1) * (1 - q) ^ (m - (j+1)) * g (j+1))) + (1 - q) ^ (m+1) * g 0 := by
    rw [Finset.sum_range_succ' _ m, mul_add, Finset.mul_sum]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul]
    rw [pow_succ]; ring
  rw [Finset.sum_range_succ' _ (m+1), Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2, h3,
    Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul]
  ring

lemma BB_mono (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (g h : ℕ → ℝ) (hgh : ∀ j, g j ≤ h j) (m : ℕ) :
    BB q g m ≤ BB q h m := by
  unfold BB
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left (hgh j)
  have : 0 ≤ 1 - q := by linarith [hq.2]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (pow_nonneg this _)

lemma BB_step_mono (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (g : ℕ → ℝ) (hg : ∀ j, g j ≤ g (j+1)) (m : ℕ) :
    BB q g m ≤ BB q g (m+1) := by
  rw [BB_succ]
  have := BB_mono q hq g (fun j => g (j+1)) hg m
  nlinarith [hq.1, hq.2]

lemma TT_thin (r : ι → ℝ) (q : ℝ) (U A : Finset ι) :
    ∀ g : ℕ → ℝ, TT (fun j => r j * q) U A g = TT r U A (BB q g) := by
  induction A using Finset.induction_on with
  | empty => intro g; simp [TT_empty, BB_zero]
  | insert a A ha ih =>
    intro g
    rw [TT_insert _ U A _ a ha, TT_insert _ U A _ a ha, ih, ih]
    by_cases haU : a ∈ U
    · simp only [if_pos haU]
      have : (fun m => BB q g (m+1)) = fun m => (1 - q) * BB q g m + q * BB q (fun j => g (j+1)) m := by
        funext m; exact BB_succ q g m
      rw [this, TT_lin]; ring
    · simp only [if_neg haU, add_zero]; ring

end Core
section Link
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- users of `e` in `s` -/
def Uset (s : ι → Finset E) (e : E) : Finset ι := Finset.univ.filter (fun j => e ∈ s j)

lemma load_restrict (s : ι → Finset E) (I : Finset ι) (e : E) :
    load (restrict s I) e = (I ∩ Uset s e).card := by
  unfold load restrict Uset
  congr 1
  ext j
  by_cases hj : j ∈ I <;> simp [hj]

lemma binomExp_eq (c : ℕ → ℝ) (q : ℝ) (m : ℕ) :
    binomExp c q (1 + m) = q * BB q (fun j => c (1 + j)) m := by
  unfold binomExp BB
  rw [show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega]

lemma sum_mem_eq (p : ι → ℝ) (i : ι) (F : Finset ι → ℝ) :
    ∑ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I), weight p I * F (I.erase i) =
      p i * ∑ J ∈ (Finset.univ.erase i).powerset,
        (∏ j ∈ Finset.univ.erase i, if j ∈ J then p j else 1 - p j) * F J := by
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun J _ => insert i J)
  · intro J _; simp
  · intro J₁ h₁ J₂ h₂ h
    have n₁ : i ∉ J₁ := fun hh => by simpa using (Finset.mem_powerset.mp h₁) hh
    have n₂ : i ∉ J₂ := fun hh => by simpa using (Finset.mem_powerset.mp h₂) hh
    have := congrArg (fun K => K.erase i) h
    simpa [Finset.erase_insert n₁, Finset.erase_insert n₂] using this
  · intro I hI
    have hi : i ∈ I := (Finset.mem_filter.mp hI).2
    refine ⟨I.erase i, ?_, Finset.insert_erase hi⟩
    rw [Finset.mem_powerset]
    exact Finset.erase_subset_erase i (Finset.subset_univ I)
  · intro J hJ
    have n₁ : i ∉ J := fun hh => by simpa using (Finset.mem_powerset.mp hJ) hh
    rw [Finset.erase_insert n₁]
    unfold weight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos (Finset.mem_insert_self i J)]
    have : ∏ j ∈ Finset.univ.erase i, (if j ∈ insert i J then p j else 1 - p j) =
        ∏ j ∈ Finset.univ.erase i, (if j ∈ J then p j else 1 - p j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [this]
    rw [this]; ring

lemma expCost_eq (G : CongestionGame ι E) (p : ι → ℝ) (s : ι → Finset E) (i : ι) :
    expCost G p s i = ∑ e ∈ s i, p i * TT p (Uset s e) (Finset.univ.erase i)
      (fun m => G.latency e (1 + m)) := by
  unfold expCost
  have h1 : ∀ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I),
      weight p I * cost G (restrict s I) i =
        ∑ e ∈ s i, weight p I * G.latency e (1 + ((I.erase i) ∩ Uset s e).card) := by
    intro I hI
    have hi : i ∈ I := (Finset.mem_filter.mp hI).2
    unfold cost
    rw [Finset.mul_sum]
    have hr : restrict s I i = s i := by simp [restrict, hi]
    rw [hr]
    apply Finset.sum_congr rfl
    intro e he
    rw [load_restrict]
    have : I ∩ Uset s e = insert i ((I.erase i) ∩ Uset s e) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hi, Uset, he]
      · simp [hj]
    rw [this, Finset.card_insert_of_notMem (by simp), add_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [sum_mem_eq p i (fun J => G.latency e (1 + (J ∩ Uset s e).card))]
  rfl

lemma weight_eq_TTweight (p : ι → ℝ) (U : Finset ι) (f : ℕ → ℝ) :
    ∑ I : Finset ι, weight p I * f ((I ∩ U).card) = TT p U Finset.univ f := by
  unfold TT weight
  rw [Finset.powerset_univ]

lemma sum_weight (p : ι → ℝ) : ∑ I : Finset ι, weight p I = 1 := by
  have := weight_eq_TTweight p (∅ : Finset ι) (fun _ => (1:ℝ))
  rw [TT_const] at this
  simpa using this

lemma sum_users (B : ι → Finset E) (F : E → ℝ) :
    ∑ i, ∑ e ∈ B i, F e = ∑ e, (load B e : ℝ) * F e := by
  have : ∀ i, ∑ e ∈ B i, F e = ∑ e, if e ∈ B i then F e else 0 := by
    intro i; rw [Finset.sum_ite_mem]; simp
  simp only [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  unfold load
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma sumCost_eq (G : CongestionGame ι E) (B : ι → Finset E) :
    sumCost G B = ∑ e, (load B e : ℝ) * G.latency e (load B e) := by
  unfold sumCost cost
  exact sum_users B (fun e => G.latency e (load B e))

lemma expSocial_eq_sum (G : CongestionGame ι E) (p : ι → ℝ) (s : ι → Finset E) :
    expSocialCost G p s = ∑ i, expCost G p s i := by
  unfold expSocialCost expCost sumCost
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hi : i ∈ I
  · rw [if_pos hi]
  · rw [if_neg hi]
    have : cost G (restrict s I) i = 0 := by simp [cost, restrict, hi]
    rw [this, mul_zero]

lemma cor1_cost (G : CongestionGame ι E) (p : ι → ℝ) (q : ℝ) (hq0 : q ≠ 0) (s : ι → Finset E) (i : ι) :
    expCost G p s i = expCost (binomGame G q) (fun j => p j / q) s i := by
  rw [expCost_eq, expCost_eq]
  apply Finset.sum_congr rfl
  intro e _
  have hp : p = fun j => (p j / q) * q := by funext j; field_simp
  conv_lhs => rw [hp]
  rw [TT_thin (fun j => p j / q) q]
  have : (fun m => (binomGame G q).latency e (1 + m)) =
      fun m => q * BB q (fun j => G.latency e (1 + j)) m := by
    funext m; exact binomExp_eq _ _ _
  rw [this, TT_smul]
  field_simp

lemma cor1_social (G : CongestionGame ι E) (p : ι → ℝ) (q : ℝ) (hq0 : q ≠ 0) (s : ι → Finset E) :
    expSocialCost G p s = expSocialCost (binomGame G q) (fun j => p j / q) s := by
  rw [expSocial_eq_sum, expSocial_eq_sum]
  exact Finset.sum_congr rfl (fun i _ => cor1_cost G p q hq0 s i)

end Link
section Hom
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

lemma weight_one (I : Finset ι) :
    weight (fun _ : ι => (1:ℝ)) I = if I = Finset.univ then 1 else 0 := by
  unfold weight
  by_cases h : I = Finset.univ
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
      by_contra hh; push_neg at hh
      exact h (Finset.eq_univ_iff_forall.mpr hh)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj]

omit [Fintype E] [DecidableEq E] in
lemma restrict_univ (s : ι → Finset E) :
    restrict s Finset.univ = s := by
  funext j; simp [restrict]

lemma cor1_hom (G : CongestionGame ι E) (p : ι → ℝ) (q : ℝ) (hq : q ≠ 0) (hpq : ∀ i, p i = q)
    (s : ι → Finset E) (i : ι) : expCost G p s i = cost (binomGame G q) s i := by
  rw [cor1_cost G p q hq s i]
  have : (fun j => p j / q) = fun _ => (1:ℝ) := by
    funext j; rw [hpq j]; field_simp
  rw [this]
  unfold expCost
  rw [Finset.sum_eq_single Finset.univ]
  · rw [weight_one, if_pos rfl, restrict_univ, one_mul]
  · intro I _ hI
    rw [weight_one, if_neg hI, zero_mul]
  · intro h; simp at h

lemma cor1_hom_social (G : CongestionGame ι E) (p : ι → ℝ) (q : ℝ) (hq : q ≠ 0) (hpq : ∀ i, p i = q)
    (s : ι → Finset E) : expSocialCost G p s = sumCost (binomGame G q) s := by
  rw [expSocial_eq_sum]
  unfold sumCost
  exact Finset.sum_congr rfl (fun i _ => cor1_hom G p q hq hpq s i)

end Hom

lemma be_nonneg (c : ℕ → ℝ) (hc : ∀ k, 1 ≤ k → 0 ≤ c k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (m : ℕ) : 0 ≤ binomExp c q m := by
  unfold binomExp
  apply mul_nonneg hq0
  apply Finset.sum_nonneg
  intro j _
  have : 0 ≤ 1 - q := by linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) (pow_nonneg this _))
    (hc _ (by omega))

lemma be_zero (c : ℕ → ℝ) (q : ℝ) (m : ℕ) (hc : ∀ l, 1 ≤ l → l ≤ m → c l = 0) :
    binomExp c q m = 0 := by
  unfold binomExp
  rw [Finset.sum_eq_zero, mul_zero]
  intro j hj
  have := Finset.mem_range.mp hj
  rw [hc _ (by omega) (by omega), mul_zero]

lemma be_pos (c : ℕ → ℝ) (hc : ∀ k, 1 ≤ k → 0 ≤ c k) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) (hcm : 0 < c m) : 0 < binomExp c q m := by
  unfold binomExp
  apply mul_pos hq0
  have h1q : 0 ≤ 1 - q := by linarith
  have hle := Finset.single_le_sum (f := fun j => ((m - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (m - 1 - j) * c (1 + j))
    (fun i _ => mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _)) (pow_nonneg h1q _))
          (hc _ (by omega))) (Finset.mem_range.mpr (show m - 1 < m by omega))
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hle
  rw [show 1 + (m - 1) = m by omega] at hle
  have : 0 < q ^ (m - 1) * c m := mul_pos (pow_pos hq0 _) hcm
  linarith

lemma cardP (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n => P i.val)).card = ((Finset.range n).filter P).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩

lemma load_pred {n r : ℕ} (A : Fin n → Finset (Fin r)) (e : Fin r) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ i, e ∈ A i ↔ P i.val) : load A e = ((Finset.range n).filter P).card := by
  unfold load
  rw [← cardP]
  congr 1
  ext i
  simp [h]

lemma load_le_pred {n r : ℕ} (A : Fin n → Finset (Fin r)) (e : Fin r) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ i, e ∈ A i → P i.val) : load A e ≤ ((Finset.range n).filter P).card := by
  unfold load
  rw [← cardP]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h i hi

lemma load_restrict_le {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (t : ι → Finset E) (I : Finset ι) (e : E) : load (restrict t I) e ≤ load t e := by
  unfold load
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  have h2 := hi.2
  unfold restrict at h2
  by_cases h : i ∈ I
  · rw [if_pos h] at h2; exact ⟨Finset.mem_univ _, h2⟩
  · rw [if_neg h] at h2; simp at h2

theorem solution {C : Set (ℕ → ℝ)} (hC : IsCostClass C) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {c : ℕ → ℝ} (hc : c ∈ C) (hc0 : ∃ j, 1 ≤ j ∧ c j ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hck : c k = 0) :
    ∃ (n r : ℕ) (G : CongestionGame (Fin n) (Fin r)) (p : Fin n → ℝ),
      InClassQ C q G p ∧ (∀ i, p i = q) ∧ PPoA G p = ⊤ := by
  classical
  obtain ⟨hnn, hmono⟩ := hC c hc
  set d := Nat.find hc0 with hd
  have hd1 : 1 ≤ d ∧ c d ≠ 0 := Nat.find_spec hc0
  have hmin : ∀ l, 1 ≤ l → l < d → c l = 0 := by
    intro l hl hld
    have := Nat.find_min hc0 hld
    by_contra h
    exact this ⟨hl, h⟩
  have hcd : 0 < c d := lt_of_le_of_ne (hnn d hd1.1) (Ne.symm hd1.2)
  have hd2 : 2 ≤ d := by
    by_contra h
    have : d = 1 := by omega
    have h1 : c 1 ≤ c k := hmono 1 k le_rfl hk
    rw [this] at hcd
    linarith
  let n := d + (d - 1)
  let G : CongestionGame (Fin n) (Fin 2) :=
    { strategies := fun i => if i.val = 0 then {{0}, {1}} else if i.val < d then {{0}} else {{1}, ∅}
      latency := fun _ => c }
  let s : Fin n → Finset (Fin 2) := fun i => if i.val < d then {0} else {1}
  let t : Fin n → Finset (Fin 2) := fun i => if i.val = 0 then {1} else if i.val < d then {0} else ∅
  have hq : q ≠ 0 := hq0.ne'
  have hpq : ∀ i : Fin n, (fun _ : Fin n => q) i = q := fun _ => rfl
  have hs : IsProfile G s := by
    intro i
    show (if i.val < d then ({0} : Finset (Fin 2)) else {1}) ∈
      (if i.val = 0 then ({{0}, {1}} : Finset (Finset (Fin 2))) else if i.val < d then {{0}} else {{1}, ∅})
    by_cases h0 : i.val = 0
    · have : i.val < d := by omega
      rw [if_pos this, if_pos h0]; simp <;> omega
    · by_cases h1 : i.val < d
      · simp [h0, h1]
      · simp [h0, h1]
  have ht : IsProfile G t := by
    intro i
    show (if i.val = 0 then ({1} : Finset (Fin 2)) else if i.val < d then {0} else ∅) ∈
      (if i.val = 0 then ({{0}, {1}} : Finset (Finset (Fin 2))) else if i.val < d then {{0}} else {{1}, ∅})
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val < d
      · simp [h0, h1]
      · simp [h0, h1]
  -- loads in s
  have hl0 : load s 0 = d := by
    rw [load_pred s 0 (fun x => x < d) (by
      intro i
      show (0 : Fin 2) ∈ (if i.val < d then ({0} : Finset (Fin 2)) else {1}) ↔ i.val < d
      by_cases h1 : i.val < d <;> simp [h1])]
    have : (Finset.range n).filter (fun x => x < d) = Finset.range d := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  have hl1 : load s 1 = d - 1 := by
    rw [load_pred s 1 (fun x => d ≤ x) (by
      intro i
      show (1 : Fin 2) ∈ (if i.val < d then ({0} : Finset (Fin 2)) else {1}) ↔ d ≤ i.val
      by_cases h1 : i.val < d
      · simp [h1]
      · simp [h1] <;> omega)]
    have : (Finset.range n).filter (fun x => d ≤ x) = Finset.Ico d n := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]; omega
  have hcq0 : ∀ m, m ≤ d - 1 → binomExp c q m = 0 := by
    intro m hm
    exact be_zero c q m (fun l hl hlm => hmin l hl (by omega))
  have hcqnn := be_nonneg c hnn q hq0.le hq1
  have hcostnn : ∀ (A : Fin n → Finset (Fin 2)) i, 0 ≤ cost (binomGame G q) A i := by
    intro A i
    unfold cost
    exact Finset.sum_nonneg (fun e _ => hcqnn _)
  have hbne : IsBNE G (fun _ => q) s := by
    refine ⟨hs, ?_⟩
    intro i S hS
    rw [cor1_hom G _ q hq hpq, cor1_hom G _ q hq hpq]
    by_cases hSs : S = s i
    · rw [hSs, Function.update_eq_self]
    by_cases h0 : i.val = 0
    · have hi0 : i.val < d := by omega
      have hsi : s i = {0} := by show (if i.val < d then ({0} : Finset (Fin 2)) else {1}) = {0}; simp [hi0]
      have hS' : S ∈ ({{0}, {1}} : Finset (Finset (Fin 2))) := by
        have : G.strategies i = {{0}, {1}} := by
          show (if i.val = 0 then ({{0}, {1}} : Finset (Finset (Fin 2))) else if i.val < d then {{0}} else {{1}, ∅}) = _
          simp [h0]
        rw [← this]; exact hS
      have hS1 : S = {1} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
        rcases hS' with h | h
        · exact absurd (h.trans hsi.symm) hSs
        · exact h
      have hc1 : cost (binomGame G q) s i = binomExp c q d := by
        unfold cost
        rw [hsi, Finset.sum_singleton, hl0]; rfl
      have hlu : load (Function.update s i S) 1 = d := by
        rw [load_pred _ 1 (fun x => x = 0 ∨ d ≤ x) (by
          intro j
          by_cases hj : j = i
          · subst hj; simp [hS1, h0]
          · rw [Function.update_of_ne hj]
            have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext (h.trans h0.symm))
            show (1 : Fin 2) ∈ (if j.val < d then ({0} : Finset (Fin 2)) else {1}) ↔ _
            by_cases h1 : j.val < d
            · simp [h1, hj0] <;> omega
            · simp [h1] <;> omega)]
        have : (Finset.range n).filter (fun x => x = 0 ∨ d ≤ x) = insert 0 (Finset.Ico d n) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [this, Finset.card_insert_of_notMem (by simp; omega), Nat.card_Ico]; omega
      have hc2 : cost (binomGame G q) (Function.update s i S) i = binomExp c q d := by
        unfold cost
        rw [Function.update_self, hS1, Finset.sum_singleton, ← hS1, hlu]; rfl
      rw [hc1, hc2]
    · by_cases h1 : i.val < d
      · exfalso
        have hsi : s i = {0} := by show (if i.val < d then ({0} : Finset (Fin 2)) else {1}) = {0}; simp [h1]
        have : G.strategies i = {{0}} := by
          show (if i.val = 0 then ({{0}, {1}} : Finset (Finset (Fin 2))) else if i.val < d then {{0}} else {{1}, ∅}) = _
          simp [h0, h1]
        rw [this, Finset.mem_singleton] at hS
        exact hSs (hS.trans hsi.symm)
      · have hsi : s i = {1} := by show (if i.val < d then ({0} : Finset (Fin 2)) else {1}) = {1}; simp [h1]
        have hc1 : cost (binomGame G q) s i = 0 := by
          unfold cost
          rw [hsi, Finset.sum_singleton, hl1]
          exact hcq0 _ le_rfl
        rw [hc1]; exact hcostnn _ _
  have hsoc : 0 < expSocialCost G (fun _ => q) s := by
    rw [cor1_hom_social G _ q hq hpq, sumCost_eq, Fin.sum_univ_two, hl0, hl1]
    have h1 : (0:ℝ) < (d:ℝ) * binomExp c q d := by
      apply mul_pos (by exact_mod_cast hd1.1)
      exact be_pos c hnn q hq0 hq1 d hd1.1 hcd
    have h2 : ((d - 1 : ℕ) : ℝ) * (binomGame G q).latency 1 (d - 1) = 0 := by
      show ((d - 1 : ℕ) : ℝ) * binomExp c q (d - 1) = 0
      rw [hcq0 _ le_rfl, mul_zero]
    rw [h2, add_zero]
    exact h1
  have htl : ∀ e : Fin 2, load t e ≤ d - 1 := by
    intro e
    fin_cases e
    · refine le_trans (load_le_pred t 0 (fun x => 1 ≤ x ∧ x < d) (by
        intro i
        show (0 : Fin 2) ∈ (if i.val = 0 then ({1} : Finset (Fin 2)) else if i.val < d then {0} else ∅) → _
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases h1 : i.val < d
          · intro _; exact ⟨by omega, h1⟩
          · simp [h0, h1])) ?_
      have : (Finset.range n).filter (fun x => 1 ≤ x ∧ x < d) = Finset.Ico 1 d := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this, Nat.card_Ico]
    · refine le_trans (load_le_pred t 1 (fun x => x < 1) (by
        intro i
        show (1 : Fin 2) ∈ (if i.val = 0 then ({1} : Finset (Fin 2)) else if i.val < d then {0} else ∅) → _
        by_cases h0 : i.val = 0
        · intro _; show i.val < 1; omega
        · by_cases h1 : i.val < d
          · simp [h0, h1]
          · simp [h0, h1])) ?_
      have : (Finset.range n).filter (fun x => x < 1) = Finset.range 1 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]; omega
  have hpr : prophetCost G (fun _ => q) = 0 := by
    unfold prophetCost
    apply Finset.sum_eq_zero
    intro I _
    have : (⨅ s' : Fin n → Finset (Fin 2), ⨅ _ : IsProfile G s',
        ENNReal.ofReal (sumCost G (restrict s' I))) = 0 := by
      apply le_antisymm _ bot_le
      refine le_trans (iInf₂_le t ht) ?_
      have h0 : sumCost G (restrict t I) = 0 := by
        rw [sumCost_eq]
        apply Finset.sum_eq_zero
        intro e _
        rcases Nat.eq_zero_or_pos (load (restrict t I) e) with h | h
        · rw [h]; simp
        · have hle := le_trans (load_restrict_le t I e) (htl e)
          have : G.latency e (load (restrict t I) e) = 0 := hmin _ h (by omega)
          rw [this, mul_zero]
      rw [h0]; simp
    rw [this, mul_zero]
  refine ⟨n, 2, G, fun _ => q, ⟨⟨fun _ => hc, ?_⟩, fun _ => ⟨hq0, le_rfl⟩⟩, fun _ => rfl, ?_⟩
  · intro i
    exact ⟨s i, hs i⟩
  · apply top_unique
    unfold PPoA
    refine le_trans ?_ (le_iSup₂ (f := fun s' (_ : IsBNE G (fun _ => q) s') =>
      ENNReal.ofReal (expSocialCost G (fun _ => q) s') / prophetCost G (fun _ => q)) s hbne)
    rw [hpr, ENNReal.div_zero]
    intro h
    rw [ENNReal.ofReal_eq_zero] at h
    linarith
