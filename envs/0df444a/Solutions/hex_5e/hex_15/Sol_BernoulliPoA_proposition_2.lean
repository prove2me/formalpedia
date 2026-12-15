-- Prove2me | solution 1 for BernoulliPoA.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:23:03.514577+00:00
-- url     : https://prove2.me/submissions/ceeed19e-f2b0-46c0-a512-e145ff19a5a4

import Mathlib
import Definitions.hex_42.hex_98.Def_CongestionPoA_AsymSum_Model
import Definitions.hex_7f.hex_a6.Def_BernoulliPoA_IsCostClass
import Definitions.hex_3b.hex_43.Def_BernoulliPoA_PPoA
import Definitions.hex_7f.hex_4f.Def_BernoulliPoA_InClassQ
import Definitions.hex_fe.hex_c8.Def_BernoulliPoA_gammaPr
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
section EC4
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

lemma weight_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (I : Finset ι) : 0 ≤ weight p I := by
  unfold weight
  apply Finset.prod_nonneg
  intro j _
  have := hp j
  split_ifs <;> linarith

lemma gq_mono (c : ℕ → ℝ) (hc : ∀ k l, 1 ≤ k → k ≤ l → c k ≤ c l) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (m : ℕ) :
    binomExp c q (1 + m) ≤ binomExp c q (1 + (m + 1)) := by
  rw [binomExp_eq, binomExp_eq]
  apply mul_le_mul_of_nonneg_left _ hq.1
  apply BB_step_mono q hq
  intro j
  exact hc _ _ (by omega) (by omega)

/-- deviation bound -/
lemma dev_bound (G : CongestionGame ι E) (p : ι → ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ q)
    (hmono : ∀ e, ∀ k l, 1 ≤ k → k ≤ l → G.latency e k ≤ G.latency e l)
    (s : ι → Finset E) (i : ι) (S : Finset E) :
    expCost G p (Function.update s i S) i ≤
      ∑ e ∈ S, (p i / q) * TT (fun j => p j / q) (Uset s e) Finset.univ
        (fun m => binomExp (G.latency e) q (1 + m)) := by
  have hr : ∀ j, 0 ≤ p j / q ∧ p j / q ≤ 1 := by
    intro j
    refine ⟨div_nonneg (hp j).1 hq0.le, ?_⟩
    rw [div_le_one hq0]; exact (hp j).2
  rw [cor1_cost G p q (ne_of_gt hq0), expCost_eq]
  simp only [Function.update_self]
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hr i).1
  have hcongr : TT (fun j => p j / q) (Uset (Function.update s i S) e) (Finset.univ.erase i)
      (fun m => (binomGame G q).latency e (1 + m)) =
      TT (fun j => p j / q) (Uset s e) (Finset.univ.erase i)
      (fun m => binomExp (G.latency e) q (1 + m)) := by
    apply TT_congr
    intro j hj
    have : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Uset, Function.update_of_ne this]
  rw [hcongr]
  have hu : (Finset.univ : Finset ι) = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  conv_rhs => rw [hu]
  rw [TT_insert _ _ _ _ i (by simp)]
  have hm := TT_mono (fun j => p j / q) (Uset s e) (Finset.univ.erase i)
    (fun m => binomExp (G.latency e) q (1 + m))
    (fun m => binomExp (G.latency e) q (1 + (m + if i ∈ Uset s e then 1 else 0)))
    (fun j _ => hr j) (by
      intro m
      by_cases h : i ∈ Uset s e
      · simp only [if_pos h]; exact gq_mono _ (hmono e) q ⟨hq0.le, hq1⟩ m
      · simp only [if_neg h, add_zero]; exact le_refl _)
  nlinarith [(hr i).1, (hr i).2]

lemma smooth_step (r : ι → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1) (U : Finset ι) (c : ℕ → ℝ) (q lam mu : ℝ)
    (h28 : ∀ k m : ℕ, (1 / q) * k * binomExp c q (1 + m) ≤ lam * k * c k + mu * m * binomExp c q m)
    (k : ℕ) :
    (1 / q) * k * TT r U Finset.univ (fun m => binomExp c q (1 + m)) ≤
      lam * k * c k + mu * TT r U Finset.univ (fun m => (m : ℝ) * binomExp c q m) := by
  rw [← TT_smul]
  have h1 := TT_mono r U Finset.univ (fun m => 1 / q * (k:ℝ) * binomExp c q (1 + m))
    (fun m => (lam * k * c k) * 1 + mu * ((m : ℝ) * binomExp c q m)) (fun j _ => hr j)
    (fun m => by have := h28 k m; linarith)
  rw [TT_lin, TT_const] at h1
  linarith

lemma social_eq_D (G : CongestionGame ι E) (p : ι → ℝ) (q : ℝ) (hq0 : q ≠ 0) (s : ι → Finset E) :
    expSocialCost G p s = ∑ e, TT (fun j => p j / q) (Uset s e) Finset.univ
      (fun m => (m : ℝ) * binomExp (G.latency e) q m) := by
  rw [cor1_social G p q hq0]
  unfold expSocialCost
  simp only [sumCost_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← weight_eq_TTweight]
  apply Finset.sum_congr rfl
  intro I _
  rw [load_restrict]
  rfl

lemma ec4_general (G : CongestionGame ι E) (p : ι → ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp : ∀ i, 0 < p i ∧ p i ≤ q)
    (hmono : ∀ e, ∀ k l, 1 ≤ k → k ≤ l → G.latency e k ≤ G.latency e l)
    (lam mu : ℝ)
    (h28 : ∀ e, ∀ k m : ℕ, (1 / q) * k * binomExp (G.latency e) q (1 + m) ≤
      lam * k * G.latency e k + mu * m * binomExp (G.latency e) q m)
    (s : ι → Finset E) (sI : Finset ι → ι → Finset E) :
    ∑ i, ∑ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I),
        (weight p I / p i) * expCost G p (Function.update s i (sI I i)) i ≤
      lam * ∑ I : Finset ι, weight p I * sumCost G (restrict (sI I) I) +
        mu * expSocialCost G p s := by
  have hp' : ∀ i, 0 ≤ p i ∧ p i ≤ q := fun i => ⟨(hp i).1.le, (hp i).2⟩
  have hp1 : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => ⟨(hp i).1.le, le_trans (hp i).2 hq1⟩
  have hr : ∀ j, 0 ≤ p j / q ∧ p j / q ≤ 1 := by
    intro j
    refine ⟨div_nonneg (hp' j).1 hq0.le, ?_⟩
    rw [div_le_one hq0]; exact (hp j).2
  set Ee : E → ℝ := fun e => TT (fun j => p j / q) (Uset s e) Finset.univ
        (fun m => binomExp (G.latency e) q (1 + m)) with hEe
  set De : E → ℝ := fun e => TT (fun j => p j / q) (Uset s e) Finset.univ
      (fun m => (m : ℝ) * binomExp (G.latency e) q m) with hDe
  have hA : ∑ i, ∑ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I),
        (weight p I / p i) * expCost G p (Function.update s i (sI I i)) i ≤
      ∑ i, ∑ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I),
        weight p I * (1 / q) * ∑ e ∈ sI I i, Ee e := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro I _
    have h1 := dev_bound G p q hq0 hq1 hp' hmono s i (sI I i)
    have h2 : 0 ≤ weight p I / p i := div_nonneg (weight_nonneg p hp1 I) (hp i).1.le
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    refine le_trans h3 (le_of_eq ?_)
    rw [← Finset.mul_sum]
    have := (hp i).1.ne'
    field_simp
    rfl
  have hB : ∑ i, ∑ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I),
        weight p I * (1 / q) * ∑ e ∈ sI I i, Ee e =
      ∑ I : Finset ι, weight p I * ∑ e, (1 / q) * (load (restrict (sI I) I) e : ℝ) * Ee e := by
    have : ∀ i, ∑ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I),
        weight p I * (1 / q) * ∑ e ∈ sI I i, Ee e =
        ∑ I : Finset ι, if i ∈ I then weight p I * (1 / q) * ∑ e ∈ sI I i, Ee e else 0 := by
      intro i; rw [Finset.sum_filter]
    simp only [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I _
    have h1 : ∑ i, (if i ∈ I then weight p I * (1 / q) * ∑ e ∈ sI I i, Ee e else 0) =
        weight p I * (1 / q) * ∑ i, ∑ e ∈ restrict (sI I) I i, Ee e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ I
      · simp [restrict, hi]
      · simp [restrict, hi]
    rw [h1, sum_users, mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _; ring
  have hC : ∀ I : Finset ι, weight p I * ∑ e, (1 / q) * (load (restrict (sI I) I) e : ℝ) * Ee e ≤
      weight p I * (lam * sumCost G (restrict (sI I) I) + mu * expSocialCost G p s) := by
    intro I
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg p hp1 I)
    rw [sumCost_eq, social_eq_D G p q (ne_of_gt hq0) s, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    have := smooth_step (fun j => p j / q) hr (Uset s e) (G.latency e) q lam mu (h28 e)
      (load (restrict (sI I) I) e)
    simp only [hEe]
    linarith
  calc _ ≤ _ := hA
    _ = _ := hB
    _ ≤ ∑ I : Finset ι, weight p I * (lam * sumCost G (restrict (sI I) I) + mu * expSocialCost G p s) :=
        Finset.sum_le_sum (fun I _ => hC I)
    _ = _ := by
        simp only [mul_add]
        rw [Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul, sum_weight]
        congr 1
        · apply Finset.sum_congr rfl; intro I _; ring
        · ring

end EC4
section P2
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

lemma sum_weight_mem (p : ι → ℝ) (i : ι) :
    ∑ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I), weight p I = p i := by
  have := sum_mem_eq p i (fun _ => (1:ℝ))
  simp only [mul_one] at this
  rw [this]
  have h2 := TT_const p (∅ : Finset ι) (Finset.univ.erase i) (1:ℝ)
  unfold TT at h2
  simp only [mul_one] at h2
  rw [h2, mul_one]

lemma sumCost_nonneg (G : CongestionGame ι E) (hnn : ∀ e, ∀ k, 1 ≤ k → 0 ≤ G.latency e k)
    (B : ι → Finset E) : 0 ≤ sumCost G B := by
  rw [sumCost_eq]
  apply Finset.sum_nonneg
  intro e _
  rcases Nat.eq_zero_or_pos (load B e) with h | h
  · rw [h]; simp
  · exact mul_nonneg (Nat.cast_nonneg _) (hnn e _ h)

lemma prop2_general (G : CongestionGame ι E) (p : ι → ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp : ∀ i, 0 < p i ∧ p i ≤ q)
    (hne : ∀ i, (G.strategies i).Nonempty)
    (hnn : ∀ e, ∀ k, 1 ≤ k → 0 ≤ G.latency e k)
    (hmono : ∀ e, ∀ k l, 1 ≤ k → k ≤ l → G.latency e k ≤ G.latency e l)
    (lam mu : ℝ) (hlam : 0 ≤ lam) (hmu1 : mu < 1)
    (h28 : ∀ e, ∀ k m : ℕ, (1 / q) * k * binomExp (G.latency e) q (1 + m) ≤
      lam * k * G.latency e k + mu * m * binomExp (G.latency e) q m)
    (s : ι → Finset E) (hs : IsBNE G p s) :
    ENNReal.ofReal (expSocialCost G p s) / prophetCost G p ≤ ENNReal.ofReal (lam / (1 - mu)) := by
  have hp1 : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => ⟨(hp i).1.le, le_trans (hp i).2 hq1⟩
  have hne' : (Fintype.piFinset G.strategies).Nonempty := by
    rw [Fintype.piFinset_nonempty]; exact hne
  have hex : ∀ I : Finset ι, ∃ t : ι → Finset E, IsProfile G t ∧
      ∀ t', IsProfile G t' → ENNReal.ofReal (sumCost G (restrict t I)) ≤
        ENNReal.ofReal (sumCost G (restrict t' I)) := by
    intro I
    obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image _
      (fun t : ι → Finset E => ENNReal.ofReal (sumCost G (restrict t I))) hne'
    exact ⟨t, fun i => (Fintype.mem_piFinset.mp ht) i,
      fun t' ht' => hmin t' (Fintype.mem_piFinset.mpr ht')⟩
  choose sI hsI hmin using hex
  have hinf : ∀ I : Finset ι, (⨅ t : ι → Finset E, ⨅ _ : IsProfile G t,
      ENNReal.ofReal (sumCost G (restrict t I))) = ENNReal.ofReal (sumCost G (restrict (sI I) I)) := by
    intro I
    apply le_antisymm
    · exact iInf₂_le (sI I) (hsI I)
    · exact le_iInf₂ (fun t' ht' => hmin I t' ht')
  set Cpr : ℝ := ∑ I : Finset ι, weight p I * sumCost G (restrict (sI I) I) with hCpr
  have hpc : prophetCost G p = ENNReal.ofReal Cpr := by
    unfold prophetCost
    simp only [hinf]
    rw [hCpr, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro I _
      rw [ENNReal.ofReal_mul (weight_nonneg p hp1 I)]
    · intro I _
      exact mul_nonneg (weight_nonneg p hp1 I) (sumCost_nonneg G hnn _)
  have hCpr0 : 0 ≤ Cpr := Finset.sum_nonneg (fun I _ =>
    mul_nonneg (weight_nonneg p hp1 I) (sumCost_nonneg G hnn _))
  have hec := ec4_general G p q hq0 hq1 hp hmono lam mu h28 s sI
  have hbne : expSocialCost G p s ≤ ∑ i, ∑ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I),
        (weight p I / p i) * expCost G p (Function.update s i (sI I i)) i := by
    rw [expSocial_eq_sum]
    apply Finset.sum_le_sum
    intro i _
    have h1 : expCost G p s i = ∑ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I),
        (weight p I / p i) * expCost G p s i := by
      rw [← Finset.sum_mul, ← Finset.sum_div, sum_weight_mem, div_self (hp i).1.ne', one_mul]
    rw [h1]
    apply Finset.sum_le_sum
    intro I _
    apply mul_le_mul_of_nonneg_left (hs.2 i _ (hsI I i))
    exact div_nonneg (weight_nonneg p hp1 I) (hp i).1.le
  have hmu : 0 < 1 - mu := by linarith
  have hfin : expSocialCost G p s ≤ lam / (1 - mu) * Cpr := by
    have : (1 - mu) * expSocialCost G p s ≤ lam * Cpr := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hmu]
    linarith
  rw [hpc]
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.ofReal_mul (div_nonneg hlam hmu.le)]
  exact ENNReal.ofReal_le_ofReal hfin

end P2

theorem solution {n r : ℕ} {C : Set (ℕ → ℝ)} (hC : IsCostClass C) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (G : CongestionGame (Fin n) (Fin r)) (p : Fin n → ℝ) (hG : InClassQ C q G p) :
    PPoA G p ≤ gammaPr C q := by
  unfold PPoA gammaPr
  apply iSup_le; intro s
  apply iSup_le; intro hs
  apply le_iInf; intro x
  apply le_iInf; intro hx
  exact prop2_general G p q hq0 hq1 hG.2 hG.1.2 (fun e => (hC _ (hG.1.1 e)).1)
    (fun e => (hC _ (hG.1.1 e)).2) x.1 x.2 hx.1 hx.2.2.1
    (fun e k m => hx.2.2.2 _ (hG.1.1 e) k m) s hs
