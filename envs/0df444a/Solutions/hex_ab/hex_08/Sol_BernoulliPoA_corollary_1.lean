-- Prove2me | solution 1 for BernoulliPoA.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:17:01.927035+00:00
-- url     : https://prove2.me/submissions/10bf9e32-f363-4bca-b967-baa72603df11

import Mathlib
import Definitions.hex_42.hex_98.Def_CongestionPoA_AsymSum_Model
import Definitions.hex_24.hex_fd.Def_BernoulliPoA_expCost
import Definitions.hex_7e.hex_0c.Def_BernoulliPoA_expSocialCost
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

lemma weight_one {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) :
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

lemma restrict_univ {ι E : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Finset E) :
    restrict s Finset.univ = s := by
  funext j; simp [restrict]

theorem solution {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (G : CongestionGame ι E) (p : ι → ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ q) (s : ι → Finset E) :
    (∀ i, expCost G p s i = expCost (binomGame G q) (fun j => p j / q) s i) ∧
    expSocialCost G p s = expSocialCost (binomGame G q) (fun j => p j / q) s ∧
    ((∀ i, p i = q) →
      (∀ i, expCost G p s i = cost (binomGame G q) s i) ∧
      expSocialCost G p s = sumCost (binomGame G q) s) := by
  have hq : q ≠ 0 := ne_of_gt hq0
  refine ⟨fun i => cor1_cost G p q hq s i, cor1_social G p q hq s, ?_⟩
  intro hpq
  have h1 : ∀ i, expCost G p s i = cost (binomGame G q) s i := by
    intro i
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
  refine ⟨h1, ?_⟩
  rw [expSocial_eq_sum]
  unfold sumCost
  exact Finset.sum_congr rfl (fun i _ => h1 i)
