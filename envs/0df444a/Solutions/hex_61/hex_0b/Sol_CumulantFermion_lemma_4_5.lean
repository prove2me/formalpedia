-- Prove2me | solution 1 for CumulantFermion.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T13:05:34.333368+00:00
-- url     : https://prove2.me/submissions/3e202565-dc01-4731-b952-5fbf1d11905a

import Definitions.hex_bc.hex_e2.Def_CumulantFermion_DetBound

set_option autoImplicit false

noncomputable section

open Matrix
namespace CumulantFermion

lemma ucb_general {X : Type*} {M : X → X → ℂ} {γ : ℝ} (h : HasUniformDetBound M γ)
    (ι : Type*) [Fintype ι] [DecidableEq ι] (x y : ι → X) :
    ‖(Matrix.of fun k l : ι => M (x k) (y l)).det‖ ≤ γ ^ (2 * Fintype.card ι) := by
  let e := Fintype.equivFin ι
  have h1 : (Matrix.of fun k l : ι => M (x k) (y l)) =
      (Matrix.of fun k l : Fin (Fintype.card ι) => M (x (e.symm k)) (y (e.symm l))).submatrix e e := by
    ext i j; simp [e]
  rw [h1, Matrix.det_submatrix_equiv_self]
  exact h _ _ _

lemma det_row_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) :
    N.det = ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, N i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp [Matrix.transpose_apply]

lemma sgn_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma sgn_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ τ : Equiv.Perm ι) :
    (((Equiv.Perm.sign (σ * τ) : ℤˣ) : ℤ) : ℂ) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) := by
  rw [Equiv.Perm.sign_mul]; push_cast; rfl

/-- the mixed term -/
lemma det_add_expand {ι X : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : X → X → ℂ) (x y : ι → X) :
    (Matrix.of fun k l : ι => M₁ (x k) (y l) + M₂ (x k) (y l)).det =
      ∑ S : Finset ι, ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ∏ i, (if i ∈ S then M₁ (x i) (y (σ i)) else M₂ (x i) (y (σ i))) := by
  rw [det_row_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Matrix.of_apply]
  rw [Finset.prod_add, ← Finset.mul_sum]
  congr 1
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.prod_ite]
  have h1 : Finset.filter (fun i => i ∈ S) Finset.univ = S := by ext; simp
  have h2 : Finset.filter (fun i => i ∉ S) Finset.univ = Finset.univ \ S := by ext; simp
  rw [h1, h2]

lemma image_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (σ0 ρ : Equiv.Perm ι)
    (h : ∀ a, a ∈ S ↔ ρ a ∈ S) : S.image (σ0 * ρ) = S.image σ0 := by
  ext b
  simp only [Finset.mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨ρ a, (h a).1 ha, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨ρ.symm c, ?_, by simp⟩
    rw [h]; simpa using hc

lemma fiber_bound {ι X : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : X → X → ℂ) (γ₁ γ₂ : ℝ)
    (h1 : HasUniformDetBound M₁ γ₁) (h2 : HasUniformDetBound M₂ γ₂) (x y : ι → X)
    (S : Finset ι) (σ0 : Equiv.Perm ι) :
    ‖∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => S.image σ = S.image σ0),
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ∏ i, (if i ∈ S then M₁ (x i) (y (σ i)) else M₂ (x i) (y (σ i)))‖ ≤
      γ₁ ^ (2 * S.card) * γ₂ ^ (2 * (Fintype.card ι - S.card)) := by
  let g : Equiv.Perm ι → ℂ := fun σ => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ∏ i, (if i ∈ S then M₁ (x i) (y (σ i)) else M₂ (x i) (y (σ i)))
  have hpres : ∀ (ρ1 : Equiv.Perm {a // a ∈ S}) (ρ2 : Equiv.Perm {a // ¬ a ∈ S}) (a : ι),
      a ∈ S ↔ (ρ1.subtypeCongr ρ2) a ∈ S := by
    intro ρ1 ρ2 a
    by_cases ha : a ∈ S
    · rw [Equiv.Perm.subtypeCongr.left_apply _ _ ha]
      exact ⟨fun _ => (ρ1 ⟨a, ha⟩).2, fun _ => ha⟩
    · rw [Equiv.Perm.subtypeCongr.right_apply _ _ ha]
      exact ⟨fun h => absurd h ha, fun h => absurd h (ρ2 ⟨a, ha⟩).2⟩
  have key : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => S.image σ = S.image σ0), g σ =
      ∑ pr : Equiv.Perm {a // a ∈ S} × Equiv.Perm {a // ¬ a ∈ S},
        g (σ0 * pr.1.subtypeCongr pr.2) := by
    symm
    refine Finset.sum_bij (fun pr _ => σ0 * pr.1.subtypeCongr pr.2) ?_ ?_ ?_ ?_
    · intro pr _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact image_mul_eq S σ0 _ (hpres pr.1 pr.2)
    · intro pr1 _ pr2 _ heq
      have := mul_left_cancel heq
      have hl : ∀ a : {a // a ∈ S}, pr1.1 a = pr2.1 a := by
        intro a
        have := congrArg (fun f : Equiv.Perm ι => f a.1) this
        simp only [Equiv.Perm.subtypeCongr.left_apply_subtype] at this
        exact Subtype.ext this
      have hr : ∀ a : {a // ¬ a ∈ S}, pr1.2 a = pr2.2 a := by
        intro a
        have := congrArg (fun f : Equiv.Perm ι => f a.1) this
        simp only [Equiv.Perm.subtypeCongr.right_apply_subtype] at this
        exact Subtype.ext this
      exact Prod.ext (Equiv.ext hl) (Equiv.ext hr)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      set ρ : Equiv.Perm ι := σ0⁻¹ * σ with hρ
      have hS : ∀ a, a ∈ S ↔ ρ a ∈ S := by
        intro a
        have hρa : σ a = σ0 (ρ a) := by simp [hρ]
        constructor
        · intro ha
          have : σ a ∈ S.image σ := Finset.mem_image_of_mem σ ha
          rw [hσ] at this
          obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 this
          have : c = ρ a := σ0.injective (hca.trans hρa)
          exact this ▸ hc
        · intro ha
          have : σ a ∈ S.image σ0 := hρa ▸ Finset.mem_image_of_mem σ0 ha
          rw [← hσ] at this
          obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 this
          have : c = a := σ.injective hca
          exact this ▸ hc
      refine ⟨(ρ.subtypePerm (fun a => (hS a).symm), ρ.subtypePerm (fun a => not_congr (hS a).symm)),
        Finset.mem_univ _, ?_⟩
      have : (ρ.subtypePerm (fun a => (hS a).symm)).subtypeCongr (ρ.subtypePerm (fun a => not_congr (hS a).symm)) = ρ := by
        ext a
        by_cases ha : a ∈ S
        · rw [Equiv.Perm.subtypeCongr.left_apply _ _ ha]; simp
        · rw [Equiv.Perm.subtypeCongr.right_apply _ _ ha]; simp
      rw [this, hρ]; simp
    · intro pr _; rfl
  rw [key]
  -- compute each term
  have hterm : ∀ pr : Equiv.Perm {a // a ∈ S} × Equiv.Perm {a // ¬ a ∈ S},
      g (σ0 * pr.1.subtypeCongr pr.2) =
        (((Equiv.Perm.sign σ0 : ℤˣ) : ℤ) : ℂ) *
        ((((Equiv.Perm.sign pr.1 : ℤˣ) : ℤ) : ℂ) * ∏ i : {a // a ∈ S}, M₁ (x i) (y (σ0 (pr.1 i)))) *
        ((((Equiv.Perm.sign pr.2 : ℤˣ) : ℤ) : ℂ) * ∏ i : {a // ¬ a ∈ S}, M₂ (x i) (y (σ0 (pr.2 i)))) := by
    intro pr
    simp only [g]
    rw [sgn_mul, Equiv.Perm.sign_subtypeCongr]
    have hsplit : ∏ i : ι, (if i ∈ S then M₁ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i))
        else M₂ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i))) =
      (∏ i : {a // a ∈ S}, (if (i : ι) ∈ S then M₁ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i))
        else M₂ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i)))) *
      ∏ i : {a // ¬ a ∈ S}, (if (i : ι) ∈ S then M₁ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i))
        else M₂ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i))) :=
      by convert (Fintype.prod_subtype_mul_prod_subtype (fun a => a ∈ S)
      (fun i => if i ∈ S then M₁ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i))
        else M₂ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i)))).symm
    have e1 : ∏ i : {a // a ∈ S}, (if (i : ι) ∈ S then M₁ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i))
        else M₂ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i))) =
        ∏ i : {a // a ∈ S}, M₁ (x i) (y (σ0 (pr.1 i))) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [if_pos i.2]
      simp [Equiv.Perm.subtypeCongr.left_apply_subtype]
    have e2 : ∏ i : {a // ¬ a ∈ S}, (if (i : ι) ∈ S then M₁ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i))
        else M₂ (x i) (y ((σ0 * pr.1.subtypeCongr pr.2) i))) =
        ∏ i : {a // ¬ a ∈ S}, M₂ (x i) (y (σ0 (pr.2 i))) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [if_neg i.2]
      simp [Equiv.Perm.subtypeCongr.right_apply_subtype]
    rw [hsplit, e1, e2]
    push_cast
    convert (by intros; ring : ∀ a b c d e : ℂ, a * (b * c) * (d * e) = a * (b * d) * (c * e)) _ _ _ _ _ using 2
    all_goals first | rfl | congr!
  simp only [hterm]
  rw [Fintype.sum_prod_type]
  have hA : (Matrix.of fun (i j : {a // a ∈ S}) => M₁ (x i) (y (σ0 j))).det =
      ∑ ρ : Equiv.Perm {a // a ∈ S}, (((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) *
        ∏ i : {a // a ∈ S}, M₁ (x i) (y (σ0 (ρ i))) := by
    rw [det_row_expand]; simp
  have hB : (Matrix.of fun (i j : {a // ¬ a ∈ S}) => M₂ (x i) (y (σ0 j))).det =
      ∑ ρ : Equiv.Perm {a // ¬ a ∈ S}, (((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) *
        ∏ i : {a // ¬ a ∈ S}, M₂ (x i) (y (σ0 (ρ i))) := by
    rw [det_row_expand]; simp
  have hsum : ∑ a : Equiv.Perm {a // a ∈ S}, ∑ b : Equiv.Perm {a // ¬ a ∈ S},
      (((Equiv.Perm.sign σ0 : ℤˣ) : ℤ) : ℂ) *
        ((((Equiv.Perm.sign a : ℤˣ) : ℤ) : ℂ) * ∏ i : {a // a ∈ S}, M₁ (x i) (y (σ0 (a i)))) *
        ((((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ) * ∏ i : {a // ¬ a ∈ S}, M₂ (x i) (y (σ0 (b i)))) =
      (((Equiv.Perm.sign σ0 : ℤˣ) : ℤ) : ℂ) *
        (Matrix.of fun (i j : {a // a ∈ S}) => M₁ (x i) (y (σ0 j))).det *
        (Matrix.of fun (i j : {a // ¬ a ∈ S}) => M₂ (x i) (y (σ0 j))).det := by
    rw [hA, hB, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  rw [hsum, norm_mul, norm_mul, sgn_norm, one_mul]
  have bA := ucb_general h1 {a // a ∈ S} (fun i => x i) (fun j => y (σ0 j))
  have bB := ucb_general h2 {a // ¬ a ∈ S} (fun i => x i) (fun j => y (σ0 j))
  have cA : Fintype.card {a // a ∈ S} = S.card := by simp
  have cB : Fintype.card {a // ¬ a ∈ S} = Fintype.card ι - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype]; simp
  rw [cA] at bA
  rw [cB] at bB
  exact mul_le_mul bA bB (norm_nonneg _) (by
    have : 0 ≤ ‖(Matrix.of fun (i j : {a // a ∈ S}) => M₁ (x i) (y (σ0 j))).det‖ := norm_nonneg _
    exact this.trans bA)


lemma S_bound {ι X : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : X → X → ℂ) (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (h1 : HasUniformDetBound M₁ γ₁) (h2 : HasUniformDetBound M₂ γ₂) (x y : ι → X)
    (S : Finset ι) :
    ‖∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ∏ i, (if i ∈ S then M₁ (x i) (y (σ i)) else M₂ (x i) (y (σ i)))‖ ≤
      ((Fintype.card ι).choose S.card : ℝ) *
        (γ₁ ^ (2 * S.card) * γ₂ ^ (2 * (Fintype.card ι - S.card))) := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      S.image σ ∈ Finset.powersetCard S.card (Finset.univ : Finset ι) := by
    intro σ _
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_image_of_injective _ σ.injective⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ T ∈ Finset.powersetCard S.card (Finset.univ : Finset ι),
      ‖∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => S.image σ = T),
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ∏ i, (if i ∈ S then M₁ (x i) (y (σ i)) else M₂ (x i) (y (σ i)))‖ ≤
        γ₁ ^ (2 * S.card) * γ₂ ^ (2 * (Fintype.card ι - S.card)) := by
    intro T _
    rcases (Finset.univ.filter (fun σ : Equiv.Perm ι => S.image σ = T)).eq_empty_or_nonempty with he | ⟨σ0, hσ0⟩
    · rw [he]; simp only [Finset.sum_empty, norm_zero]
      positivity
    · have hT := (Finset.mem_filter.1 hσ0).2
      subst hT
      exact fiber_bound M₁ M₂ γ₁ γ₂ h1 h2 x y S σ0
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]


lemma choose_sq_le (n k : ℕ) : n.choose k * n.choose k ≤ (2 * n).choose (2 * k) := by
  rw [two_mul n, Nat.add_choose_eq, two_mul k]
  have : (k, k) ∈ Finset.HasAntidiagonal.antidiagonal (k + k) := by simp
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => n.choose ij.1 * n.choose ij.2)
    (fun _ _ => Nat.zero_le _) this

lemma final_ineq (n : ℕ) (γ₁ γ₂ : ℝ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m) • (((n.choose m : ℕ) : ℝ) *
      (γ₁ ^ (2 * m) * γ₂ ^ (2 * (n - m)))) ≤ (γ₁ + γ₂) ^ (2 * n) := by
  rw [add_pow]
  set G : ℕ → ℝ := fun j => γ₁ ^ j * γ₂ ^ (2 * n - j) * ((2 * n).choose j : ℕ) with hG
  have h1 : ∑ m ∈ Finset.range (n + 1), (n.choose m) • (((n.choose m : ℕ) : ℝ) *
      (γ₁ ^ (2 * m) * γ₂ ^ (2 * (n - m)))) ≤ ∑ m ∈ Finset.range (n + 1), G (2 * m) := by
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hm' : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
    simp only [hG, nsmul_eq_mul]
    have e : 2 * n - 2 * m = 2 * (n - m) := by omega
    rw [e]
    have hc : ((n.choose m : ℕ) : ℝ) * ((n.choose m : ℕ) : ℝ) ≤ (((2 * n).choose (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast choose_sq_le n m
    have hp : 0 ≤ γ₁ ^ (2 * m) * γ₂ ^ (2 * (n - m)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hc hp]
  refine h1.trans ?_
  have hinj : Set.InjOn (fun m : ℕ => 2 * m) (Finset.range (n + 1) : Set ℕ) := by
    intro a _ b _ h; simpa using h
  rw [← Finset.sum_image (f := G) (g := fun m : ℕ => 2 * m) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by simp only [hG]; positivity)
  intro j hj
  simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
  obtain ⟨m, hm, rfl⟩ := hj
  omega

end CumulantFermion

theorem solution {X : Type*} (M₁ M₂ : X → X → ℂ) (γ₁ γ₂ : ℝ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hM₁ : CumulantFermion.HasUniformDetBound M₁ γ₁) (hM₂ : CumulantFermion.HasUniformDetBound M₂ γ₂) :
    CumulantFermion.HasUniformDetBound (fun x y => M₁ x y + M₂ x y) (γ₁ + γ₂) := by
  intro n x y
  show ‖(Matrix.of fun k l => M₁ (x k) (y l) + M₂ (x k) (y l)).det‖ ≤ _
  rw [CumulantFermion.det_add_expand]
  refine (norm_sum_le _ _).trans ?_
  have hb := fun S : Finset (Fin n) => CumulantFermion.S_bound M₁ M₂ γ₁ γ₂ hγ₁ hγ₂ hM₁ hM₂ x y S
  simp only [Fintype.card_fin] at hb
  refine (Finset.sum_le_sum (fun S _ => hb S)).trans ?_
  rw [← Finset.powerset_univ]
  rw [Finset.sum_powerset_apply_card (fun m : ℕ => ((n.choose m : ℕ) : ℝ) *
      (γ₁ ^ (2 * m) * γ₂ ^ (2 * (n - m)))) (x := (Finset.univ : Finset (Fin n)))]
  simp only [Finset.card_univ, Fintype.card_fin]
  exact CumulantFermion.final_ineq n γ₁ γ₂ hγ₁ hγ₂
