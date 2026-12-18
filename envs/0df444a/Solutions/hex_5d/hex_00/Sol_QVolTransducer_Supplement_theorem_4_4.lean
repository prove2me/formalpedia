-- Prove2me | solution 1 for QVolTransducer.Supplement.theorem_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:11:21.291184+00:00
-- url     : https://prove2.me/submissions/812c097f-a4fd-48b4-9580-36858a5c1c2a

import Mathlib
import Definitions.hex_f6.hex_18.Def_QAlgorithms_Defs_Query
import Definitions.hex_4c.hex_c2.Def_QVolTransducer_transductionComplexity
import Definitions.hex_51.hex_b1.Def_QVolTransducer_starState
import Definitions.hex_36.hex_98.Def_QVolTransducer_Supplement_ElecNetwork

set_option autoImplicit false
set_option linter.all false

open QVolTransducer QVolTransducer.Supplement
open QAlgorithms

namespace T44Aux

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma act_apply (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) (i : ι) :
    act M x i = ∑ j, M i j * x j := by
  simp [act, Matrix.mulVec, dotProduct]

lemma act_mul (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M * N) x = act M (act N x) := by
  simp [act, Matrix.mulVec_mulVec]

lemma act_add (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    act M (x + y) = act M x + act M y := by
  simp [act, Matrix.mulVec_add]

lemma act_sub (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    act M (x - y) = act M x - act M y := by
  simp [act, Matrix.mulVec_sub]

lemma act_neg (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act M (-x) = -act M x := by
  simp [act, Matrix.mulVec_neg]

lemma act_smul (M : Matrix ι ι ℂ) (c : ℂ) (x : EuclideanSpace ℂ ι) :
    act M (c • x) = c • act M x := by
  simp [act, Matrix.mulVec_smul]

lemma act_one (x : EuclideanSpace ℂ ι) : act (1 : Matrix ι ι ℂ) x = x := by
  simp [act]

lemma act_sub_mat (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M - N) x = act M x - act N x := by
  simp [act, Matrix.sub_mulVec]

lemma act_add_mat (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M + N) x = act M x + act N x := by
  simp [act, Matrix.add_mulVec]

lemma act_two_nsmul (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (2 • M) x = (2 : ℂ) • act M x := by
  rw [two_nsmul, act_add_mat, two_smul]

lemma act_zero_vec (M : Matrix ι ι ℂ) : act M 0 = 0 := by
  simp [act]

lemma inner_act_left (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ (act M x) y = inner ℂ x (act M.conjTranspose y) := by
  simp only [act, EuclideanSpace.inner_eq_star_dotProduct]
  rw [Matrix.star_mulVec, dotProduct_comm (M.conjTranspose.mulVec _), Matrix.dotProduct_mulVec,
    dotProduct_comm]

lemma inner_act_unitary {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ)
    (x y : EuclideanSpace ℂ ι) : inner ℂ (act M x) (act M y) = inner ℂ x y := by
  rw [inner_act_left, ← act_mul]
  have : M.conjTranspose * M = 1 := (Matrix.mem_unitaryGroup_iff').mp hM
  rw [this, act_one]

lemma norm_act_unitary {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ)
    (x : EuclideanSpace ℂ ι) : ‖act M x‖ = ‖x‖ := by
  have h := inner_act_unitary hM x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : (‖act M x‖ : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 := h
  have h3 : ‖act M x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h2
  have h4 := congrArg Real.sqrt h3
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h4

end Generic

section Network

variable {V : Type} [Fintype V] [DecidableEq V] (G : ElecNetwork V)

lemma rv_pos (v : V) : 0 < G.rv v := by
  classical
  unfold ElecNetwork.rv
  apply inv_pos.mpr
  obtain ⟨w, hw⟩ := G.nbr v
  apply Finset.sum_pos (fun w hw' => ?_) ⟨w, by simp [hw]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
  exact one_div_pos.mpr (G.r_pos v w hw')

lemma walk_nonneg (a b : V) : 0 ≤ G.walk a b := by
  unfold ElecNetwork.walk
  split_ifs with h
  · exact div_nonneg (rv_pos G a).le (G.r_pos a b h).le
  · exact le_rfl

lemma walk_sum (a : V) : ∑ b, G.walk a b = 1 := by
  classical
  have hpos := rv_pos G a
  unfold ElecNetwork.walk
  unfold ElecNetwork.rv at hpos ⊢
  rw [← Finset.sum_filter]
  simp_rw [div_eq_mul_one_div (_ : ℝ)⁻¹]
  rw [← Finset.mul_sum]
  apply inv_mul_cancel₀
  intro h0
  rw [h0, inv_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `s a b = √(P(a,b))`, the amplitudes of the star states. -/
noncomputable def s (a b : V) : ℝ := Real.sqrt (G.walk a b)

lemma s_sq (a b : V) : s G a b ^ 2 = G.walk a b := Real.sq_sqrt (walk_nonneg G a b)

lemma s_sq_sum (a : V) : ∑ b, s G a b ^ 2 = 1 := by
  simp only [s_sq]
  exact walk_sum G a

lemma s_nonneg (a b : V) : 0 ≤ s G a b := Real.sqrt_nonneg _

lemma starState_apply (a b : V) : starState G.walk a b = ((s G a b : ℝ) : ℂ) := rfl

lemma s_zero_of_not_adj (a b : V) (h : G.adj a b = false) : s G a b = 0 := by
  unfold s ElecNetwork.walk
  simp [h]

lemma s_mul_sqrt_r (a b : V) (h : G.adj a b = true) :
    s G a b * Real.sqrt (G.r a b) = Real.sqrt (G.rv a) := by
  unfold s ElecNetwork.walk
  rw [if_pos h, ← Real.sqrt_mul (div_nonneg (rv_pos G a).le (G.r_pos a b h).le),
    div_mul_cancel₀ _ (G.r_pos a b h).ne']

lemma act_proj1 (x : EuclideanSpace ℂ (V × V)) (p : V × V) :
    act G.proj1 x p = ((s G p.1 p.2 : ℝ) : ℂ) * ∑ e, ((s G p.1 e : ℝ) : ℂ) * x (p.1, e) := by
  rw [act_apply, Fintype.sum_prod_type]
  simp only [ElecNetwork.proj1, starState_apply]
  rw [Finset.sum_eq_single p.1]
  · simp only [if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg (Ne.symm hc), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma proj1_conjTranspose : G.proj1.conjTranspose = G.proj1 := by
  ext p q
  simp only [Matrix.conjTranspose_apply, ElecNetwork.proj1, starState_apply]
  by_cases h : p.1 = q.1
  · rw [if_pos h, if_pos h.symm]
    simp [mul_comm]
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

lemma proj1_mul_self : G.proj1 * G.proj1 = G.proj1 := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ElecNetwork.proj1, starState_apply]
  rw [Finset.sum_eq_single p1]
  · simp only [if_true]
    by_cases h : p1 = q1
    · subst h
      simp only [if_true]
      have key : ∑ e, ((s G p1 e ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, s_sq_sum]
        simp
      calc ∑ e, ((s G p1 p2 : ℝ) : ℂ) * ((s G p1 e : ℝ) : ℂ) *
            (((s G p1 e : ℝ) : ℂ) * ((s G p1 q2 : ℝ) : ℂ))
          = ((s G p1 p2 : ℝ) : ℂ) * ((s G p1 q2 : ℝ) : ℂ) * ∑ e, ((s G p1 e ^ 2 : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            push_cast
            ring
        _ = _ := by rw [key, mul_one]
    · simp only [h, if_false, mul_zero, Finset.sum_const_zero]
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg (Ne.symm hc), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Network

section Unitary

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma refl_unitary (P : Matrix ι ι ℂ) (hH : P.conjTranspose = P) (hP : P * P = P) :
    (2 • P - 1) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_nsmul, hH, Matrix.conjTranspose_one, two_nsmul]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hP]
  abel

lemma refl_hermitian (P : Matrix ι ι ℂ) (hH : P.conjTranspose = P) :
    (2 • P - 1).conjTranspose = 2 • P - 1 := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_nsmul, hH, Matrix.conjTranspose_one]

end Unitary

section Network2

variable {V : Type} [Fintype V] [DecidableEq V] (G : ElecNetwork V)

/-- The SWAP matrix `|v, w⟩ ↦ |w, v⟩`. -/
def swapM (V : Type) [DecidableEq V] : Matrix (V × V) (V × V) ℂ :=
  Matrix.of fun p q => if p = q.swap then 1 else 0

lemma two_proj2_sub : 2 • ElecNetwork.proj2 V - 1 = swapM V := by
  ext p q
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [ElecNetwork.proj2, swapM, Matrix.of_apply, nsmul_eq_mul]
  by_cases ha : p = q <;> by_cases hb : p = q.swap <;> simp only [ha, hb, if_true, if_false] <;>
    push_cast <;> ring

lemma swap_iff (p q : V × V) : (p = q.swap) ↔ (q = p.swap) := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

lemma swapM_conjTranspose : (swapM V).conjTranspose = swapM V := by
  ext p q
  simp only [Matrix.conjTranspose_apply, swapM, Matrix.of_apply]
  by_cases h : p = q.swap
  · rw [if_pos h, if_pos ((swap_iff p q).mp h), star_one]
  · rw [if_neg h, if_neg (fun h' => h ((swap_iff p q).mpr h')), star_zero]

lemma swapM_mul_self : swapM V * swapM V = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [swapM, Matrix.of_apply]
  rw [Finset.sum_eq_single p.swap]
  · simp only [Prod.swap_swap, if_true, one_mul]
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg, if_neg h]
      intro h'
      apply h
      have := congrArg Prod.swap h'
      simpa using this
  · intro r _ hr
    rw [if_neg, zero_mul]
    intro h
    apply hr
    rw [h]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma swapM_unitary : swapM V ∈ Matrix.unitaryGroup (V × V) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, swapM_conjTranspose,
    swapM_mul_self]

lemma act_swapM (x : EuclideanSpace ℂ (V × V)) (p : V × V) : act (swapM V) x p = x p.swap := by
  rw [act_apply]
  simp only [swapM, Matrix.of_apply]
  rw [Finset.sum_eq_single p.swap]
  · simp
  · intro r _ hr
    rw [if_neg, zero_mul]
    intro h
    apply hr
    rw [h]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma Uop_eq : G.Uop = (2 • G.proj1 - 1) * swapM V := by
  unfold ElecNetwork.Uop
  rw [two_proj2_sub]

lemma Uop_unitary : G.Uop ∈ Matrix.unitaryGroup (V × V) ℂ := by
  rw [Uop_eq]
  exact Submonoid.mul_mem _ (refl_unitary _ (proj1_conjTranspose G) (proj1_mul_self G))
    swapM_unitary

end Network2

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma act_fromBlocks (A B C D : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    act (Matrix.fromBlocks A B C D) (pubCat x y) = pubCat (act A x + act B y) (act C x + act D y) := by
  ext i
  rcases i with i | i <;>
    simp [act, pubCat, Matrix.fromBlocks_mulVec, Function.comp_def]

lemma pubCat_inj {x y x' y' : EuclideanSpace ℂ ι} (h : pubCat x y = pubCat x' y') :
    x = x' ∧ y = y' := by
  constructor
  · ext i
    have := congrArg (fun v : EuclideanSpace ℂ (ι ⊕ ι) => v (Sum.inl i)) h
    simpa [pubCat] using this
  · ext i
    have := congrArg (fun v : EuclideanSpace ℂ (ι ⊕ ι) => v (Sum.inr i)) h
    simpa [pubCat] using this

/-- The Hadamard-type block matrix `(1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def had (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Matrix.fromBlocks 1 1 1 (-1)

lemma had_conjTranspose : (had ι).conjTranspose = had ι := by
  unfold had
  rw [Matrix.conjTranspose_smul, Matrix.fromBlocks_conjTranspose]
  simp [Complex.conj_ofReal]

lemma had_mul_had : had ι * had ι = 1 := by
  unfold had
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.fromBlocks_multiply]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  rw [h2]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_neg_cancel,
    neg_add_cancel]
  rw [← Matrix.fromBlocks_one]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.one_apply] <;> split_ifs <;> norm_num

lemma act_had (x y : EuclideanSpace ℂ ι) :
    act (had ι) (pubCat x y) =
      pubCat (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (x + y)) (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (x - y)) := by
  unfold had
  rw [show act (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Matrix.fromBlocks (1 : Matrix ι ι ℂ) 1 1 (-1))
      (pubCat x y) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • act (Matrix.fromBlocks 1 1 1 (-1)) (pubCat x y) by
    simp [act, Matrix.smul_mulVec]]
  rw [act_fromBlocks]
  ext i
  rcases i with i | i <;> simp [pubCat, act, Matrix.neg_mulVec] <;> ring

end Blocks

section Top

variable {V : Type} [Fintype V] [DecidableEq V] (G : ElecNetwork V)

lemma Aop_blocks : G.Aop = Matrix.fromBlocks G.proj1 (1 - G.proj1) (1 - G.proj1) G.proj1 := by
  have hA : G.Aop = had (V × V) * Matrix.fromBlocks 1 0 0 (2 • G.proj1 - 1) * had (V × V) := rfl
  rw [hA]
  unfold had
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  rw [h2, Matrix.fromBlocks_smul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, two_nsmul]
  congr 1 <;> ext i j <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      smul_eq_mul] <;> ring

lemma Aop_conjTranspose : G.Aop.conjTranspose = G.Aop := by
  rw [Aop_blocks, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, proj1_conjTranspose]

lemma Aop_mul_self : G.Aop * G.Aop = 1 := by
  rw [Aop_blocks, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hP := proj1_mul_self G
  congr 1
  · simp only [mul_sub, sub_mul, one_mul, mul_one, hP]; abel
  · simp only [mul_sub, sub_mul, one_mul, mul_one, hP]; abel
  · simp only [mul_sub, sub_mul, one_mul, mul_one, hP]; abel
  · simp only [mul_sub, sub_mul, one_mul, mul_one, hP]; abel

lemma Aop_unitary : G.Aop ∈ Matrix.unitaryGroup ((V × V) ⊕ (V × V)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Aop_conjTranspose,
    Aop_mul_self]

lemma Bmat_unitary :
    Matrix.fromBlocks G.Uop 0 0 1 ∈ Matrix.unitaryGroup ((V × V) ⊕ (V × V)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hU : G.Uop.conjTranspose * G.Uop = 1 := (Matrix.mem_unitaryGroup_iff').mp (Uop_unitary G)
  simp [hU]

lemma Top_unitary : G.Top ∈ Matrix.unitaryGroup ((V × V) ⊕ (V × V)) ℂ := by
  have hT : G.Top = G.Aop.conjTranspose * Matrix.fromBlocks G.Uop 0 0 1 * G.Aop := rfl
  rw [hT, Aop_conjTranspose]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Aop_unitary G) (Bmat_unitary G)) (Aop_unitary G)

/-- `Π₁ x`. -/
noncomputable def P1 (x : EuclideanSpace ℂ (V × V)) : EuclideanSpace ℂ (V × V) := act G.proj1 x

lemma act_Aop (x y : EuclideanSpace ℂ (V × V)) :
    act G.Aop (pubCat x y) = pubCat (P1 G x + (y - P1 G y)) ((x - P1 G x) + P1 G y) := by
  rw [Aop_blocks, act_fromBlocks]
  simp only [act_sub_mat, act_one]
  rfl

lemma act_Top (x y : EuclideanSpace ℂ (V × V)) :
    act G.Top (pubCat x y) = act G.Aop (act (Matrix.fromBlocks G.Uop 0 0 1) (act G.Aop (pubCat x y))) := by
  have hT : G.Top = G.Aop.conjTranspose * Matrix.fromBlocks G.Uop 0 0 1 * G.Aop := rfl
  rw [hT, Aop_conjTranspose, act_mul, act_mul]

lemma act_Bmat (x y : EuclideanSpace ℂ (V × V)) :
    act (Matrix.fromBlocks G.Uop 0 0 1) (pubCat x y) = pubCat (act G.Uop x) y := by
  rw [act_fromBlocks]
  simp [act, Matrix.zero_mulVec]

lemma act_Uop (x : EuclideanSpace ℂ (V × V)) :
    act G.Uop x = (2 : ℂ) • P1 G (act (swapM V) x) - act (swapM V) x := by
  rw [Uop_eq, act_mul, act_sub_mat, act_one, act_two_nsmul]
  rfl

end Top

section Vec

variable {V : Type} [Fintype V] [DecidableEq V] (G : ElecNetwork V)

lemma P1_add (x y : EuclideanSpace ℂ (V × V)) : P1 G (x + y) = P1 G x + P1 G y := act_add _ _ _
lemma P1_sub (x y : EuclideanSpace ℂ (V × V)) : P1 G (x - y) = P1 G x - P1 G y := act_sub _ _ _
lemma P1_neg (x : EuclideanSpace ℂ (V × V)) : P1 G (-x) = -P1 G x := act_neg _ _
lemma P1_smul (c : ℂ) (x : EuclideanSpace ℂ (V × V)) : P1 G (c • x) = c • P1 G x := act_smul _ _ _
lemma P1_zero : P1 G (0 : EuclideanSpace ℂ (V × V)) = 0 := act_zero_vec _

lemma P1_idem (x : EuclideanSpace ℂ (V × V)) : P1 G (P1 G x) = P1 G x := by
  unfold P1
  rw [← act_mul, proj1_mul_self]

lemma P1_selfadj (x y : EuclideanSpace ℂ (V × V)) :
    inner ℂ (P1 G x) y = inner ℂ x (P1 G y) := by
  unfold P1
  rw [inner_act_left, proj1_conjTranspose]

lemma P1_orth (x y : EuclideanSpace ℂ (V × V)) : inner ℂ (P1 G x) (y - P1 G y) = 0 := by
  rw [P1_selfadj, P1_sub, P1_idem, sub_self, inner_zero_right]

lemma inner_range_ker (x d : EuclideanSpace ℂ (V × V)) (hx : P1 G x = x) (hd : P1 G d = 0) :
    inner ℂ x d = 0 := by
  rw [← hx, P1_selfadj, hd, inner_zero_right]

lemma norm_sq_split (x : EuclideanSpace ℂ (V × V)) :
    ‖x‖ ^ 2 = ‖P1 G x‖ ^ 2 + ‖x - P1 G x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P1 G x) (x - P1 G x)
    (P1_orth G x x)
  rw [add_sub_cancel] at h
  rw [sq, sq, sq]
  exact h

lemma P1_Nmap (ψ : EuclideanSpace ℂ V) : P1 G (G.Nmap ψ) = G.Nmap ψ := by
  ext p
  unfold P1
  rw [act_proj1]
  simp only [ElecNetwork.Nmap, PiLp.toLp_apply, starState_apply]
  have key : ∑ e, ((s G p.1 e : ℝ) : ℂ) * (ψ p.1 * ((s G p.1 e : ℝ) : ℂ)) = ψ p.1 := by
    have : ∑ e, ((s G p.1 e : ℝ) : ℂ) * (ψ p.1 * ((s G p.1 e : ℝ) : ℂ)) =
        ψ p.1 * ∑ e, ((s G p.1 e ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      push_cast
      ring
    rw [this, ← Complex.ofReal_sum, s_sq_sum]
    simp
  rw [key]
  ring

lemma norm_sq_Nmap (ψ : EuclideanSpace ℂ V) : ‖G.Nmap ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ElecNetwork.Nmap, PiLp.toLp_apply, starState_apply, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.mul_sum, s_sq_sum, mul_one]

lemma Nmap_neg (ψ : EuclideanSpace ℂ V) : G.Nmap (-ψ) = -G.Nmap ψ := by
  ext p
  simp [ElecNetwork.Nmap]

lemma Nmap_add (ψ φ : EuclideanSpace ℂ V) : G.Nmap (ψ + φ) = G.Nmap ψ + G.Nmap φ := by
  ext p
  simp [ElecNetwork.Nmap, add_mul]

end Vec

section Trans

variable {V : Type} [Fintype V] [DecidableEq V] (G : ElecNetwork V)

lemma stat_eq (hR : G.totalR = 1) (a : V) : G.stat a = 1 / G.rv a := by
  unfold ElecNetwork.stat
  rw [hR]

lemma sqrt_stat_mul_s (hR : G.totalR = 1) (a b : V) :
    Real.sqrt (G.stat a) * s G a b = Real.sqrt (G.stat b) * s G b a := by
  by_cases h : G.adj a b = true
  · have h' : G.adj b a = true := by rw [G.adj_symm]; exact h
    unfold s ElecNetwork.walk
    rw [if_pos h, if_pos h', stat_eq G hR, stat_eq G hR,
      ← Real.sqrt_mul (by have := rv_pos G a; positivity),
      ← Real.sqrt_mul (by have := rv_pos G b; positivity), G.r_symm b a]
    congr 1
    have ha := (rv_pos G a).ne'
    have hb := (rv_pos G b).ne'
    field_simp
  · have h1 : G.adj a b = false := by simpa using h
    have h2 : G.adj b a = false := by rw [G.adj_symm]; exact h1
    rw [s_zero_of_not_adj G a b h1, s_zero_of_not_adj G b a h2, mul_zero, mul_zero]

lemma swap_Nmap_sqrt (hR : G.totalR = 1) :
    act (swapM V) (G.Nmap (sqrtVec G.stat)) = G.Nmap (sqrtVec G.stat) := by
  ext p
  rw [act_swapM]
  simp only [ElecNetwork.Nmap, PiLp.toLp_apply, sqrtVec, starState_apply, Prod.fst_swap,
    Prod.snd_swap]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, sqrt_stat_mul_s G hR]

lemma Uop_sqrt (hR : G.totalR = 1) :
    act G.Uop (G.Nmap (sqrtVec G.stat)) = G.Nmap (sqrtVec G.stat) := by
  rw [act_Uop, swap_Nmap_sqrt G hR, P1_Nmap]
  rw [two_smul]
  abel

lemma swap_flowEmbed (F : V → V → ℂ) (hF : G.IsFlow F) :
    act (swapM V) (G.flowEmbed F) = -G.flowEmbed F := by
  ext p
  rw [act_swapM]
  simp only [ElecNetwork.flowEmbed, PiLp.toLp_apply, PiLp.neg_apply, Prod.fst_swap,
    Prod.snd_swap]
  rw [hF.1 p.2 p.1, G.r_symm p.2 p.1]
  ring

lemma P1_flowEmbed (hR : G.totalR = 1) (F : V → V → ℂ) (hF : G.IsFlow F) (πbar : V → ℂ)
    (hnet : ElecNetwork.netFlow F = πbar) :
    P1 G (G.flowEmbed F) = G.Nmap (flowVec G.stat πbar) := by
  ext p
  unfold P1
  rw [act_proj1]
  simp only [ElecNetwork.flowEmbed, ElecNetwork.Nmap, PiLp.toLp_apply, flowVec, starState_apply]
  have key : ∑ e, ((s G p.1 e : ℝ) : ℂ) * (F p.1 e * ((Real.sqrt (G.r p.1 e) : ℝ) : ℂ)) =
      ((Real.sqrt (G.rv p.1) : ℝ) : ℂ) * πbar p.1 := by
    rw [← hnet]
    unfold ElecNetwork.netFlow
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : G.adj p.1 e = true
    · rw [← s_mul_sqrt_r G p.1 e h]
      push_cast
      ring
    · have h1 : G.adj p.1 e = false := by simpa using h
      rw [hF.2 p.1 e h1]
      ring
  rw [key, stat_eq G hR, one_div, Real.sqrt_inv]
  push_cast
  have hne : ((Real.sqrt (G.rv p.1) : ℝ) : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.mpr (rv_pos G p.1)
    exact_mod_cast this.ne'
  field_simp

lemma trans_sqrt (hR : G.totalR = 1) :
    TransducesWith G.Top (G.Nmap (sqrtVec G.stat)) (G.Nmap (sqrtVec G.stat)) 0 := by
  unfold TransducesWith
  rw [act_Top, act_Aop, P1_Nmap, P1_zero]
  simp only [sub_self, add_zero, zero_sub, neg_zero]
  rw [act_Bmat, Uop_sqrt G hR, act_Aop, P1_Nmap, P1_zero]
  simp only [sub_self, add_zero, zero_sub, neg_zero]

lemma trans_flow (hR : G.totalR = 1) (F : V → V → ℂ) (hF : G.IsFlow F) (πbar : V → ℂ)
    (hnet : ElecNetwork.netFlow F = πbar) :
    TransducesWith G.Top (G.Nmap (flowVec G.stat πbar)) (-G.Nmap (flowVec G.stat πbar))
      (G.flowEmbed F - act G.proj1 (G.flowEmbed F)) := by
  unfold TransducesWith
  have hPf : P1 G (G.flowEmbed F) = G.Nmap (flowVec G.stat πbar) := P1_flowEmbed G hR F hF πbar hnet
  have hA : act G.proj1 (G.flowEmbed F) = G.Nmap (flowVec G.stat πbar) := hPf
  rw [hA]
  set σ := G.Nmap (flowVec G.stat πbar) with hσ
  set f := G.flowEmbed F with hf
  have hPσ : P1 G σ = σ := P1_Nmap G _
  have hPw : P1 G (f - σ) = 0 := by rw [P1_sub, hPf, hPσ, sub_self]
  rw [act_Top, act_Aop, hPσ, hPw]
  have e1 : σ + (f - σ - 0) = f := by abel
  have e2 : σ - σ + 0 = (0 : EuclideanSpace ℂ (V × V)) := by abel
  rw [e1, e2, act_Bmat, act_Uop, swap_flowEmbed G F hF, P1_neg, hPf, act_Aop, P1_zero]
  have hP2 : P1 G ((2 : ℂ) • -σ - -f) = -σ := by
    rw [P1_sub, P1_smul, P1_neg, P1_neg, hPσ, hPf]
    rw [two_smul]
    abel
  rw [hP2]
  congr 1
  · abel
  · rw [two_smul]; abel

end Trans

section Lower

variable {V : Type} [Fintype V] [DecidableEq V] (G : ElecNetwork V)

lemma key_lower (d v : EuclideanSpace ℂ (V × V)) (hd : P1 G d = 0) (hv : P1 G v = v)
    (hU : act G.Uop d = v + d) : v = 0 ∧ act (swapM V) d = -d := by
  have hn : ‖act G.Uop d‖ = ‖d‖ := norm_act_unitary (Uop_unitary G) d
  rw [hU] at hn
  have horth : inner ℂ v d = 0 := inner_range_ker G v d hv hd
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v d horth
  rw [hn] at hpy
  have hv0 : ‖v‖ * ‖v‖ = 0 := by linarith
  have hv0' : v = 0 := by
    have : ‖v‖ = 0 := by
      rcases mul_self_eq_zero.mp hv0 with h
      exact h
    exact norm_eq_zero.mp this
  refine ⟨hv0', ?_⟩
  rw [hv0', zero_add, act_Uop] at hU
  -- hU : 2 • P1 (swap d) - swap d = d
  have h1 : P1 G ((2 : ℂ) • P1 G (act (swapM V) d) - act (swapM V) d) = P1 G d := by rw [hU]
  rw [P1_sub, P1_smul, P1_idem, hd, two_smul, add_sub_cancel_right] at h1
  rw [h1, smul_zero, zero_sub] at hU
  calc act (swapM V) d = -(-act (swapM V) d) := (neg_neg _).symm
    _ = -d := by rw [hU]

lemma normsq_add (z w : ℂ) : ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * ((starRingEnd ℂ) z * w).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

lemma energy_nonneg (C : V → V → ℂ) (hC : G.IsFlow C) : 0 ≤ G.energy C := by
  unfold ElecNetwork.energy
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  by_cases h : G.adj a b = true
  · exact mul_nonneg (sq_nonneg _) (G.r_pos a b h).le
  · have h1 : G.adj a b = false := by simpa using h
    rw [hC.2 a b h1]
    simp

lemma energy_add_smul (F C : V → V → ℂ) (t : ℂ) :
    G.energy (fun a b => F a b + t * C a b) = G.energy F +
      (t * ∑ a, ∑ b, (starRingEnd ℂ) (F a b) * C a b * (G.r a b : ℂ)).re +
      ‖t‖ ^ 2 * G.energy C := by
  have hterm : ∀ a b, ‖F a b + t * C a b‖ ^ 2 * G.r a b =
      ‖F a b‖ ^ 2 * G.r a b + 2 * (t * ((starRingEnd ℂ) (F a b) * C a b * (G.r a b : ℂ))).re +
      ‖t‖ ^ 2 * (‖C a b‖ ^ 2 * G.r a b) := by
    intro a b
    rw [normsq_add, norm_mul]
    rw [show t * ((starRingEnd ℂ) (F a b) * C a b * (G.r a b : ℂ)) =
      ((starRingEnd ℂ) (F a b) * (t * C a b)) * (G.r a b : ℂ) by ring, Complex.re_mul_ofReal]
    ring
  have lhs : G.energy (fun a b => F a b + t * C a b) = ∑ a, ∑ b,
      ((1 / 2) * (‖F a b‖ ^ 2 * G.r a b) +
        (t * ((starRingEnd ℂ) (F a b) * C a b * (G.r a b : ℂ))).re +
        ‖t‖ ^ 2 * ((1 / 2) * (‖C a b‖ ^ 2 * G.r a b))) := by
    unfold ElecNetwork.energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [hterm]
    ring
  have rhs : G.energy F +
      (t * ∑ a, ∑ b, (starRingEnd ℂ) (F a b) * C a b * (G.r a b : ℂ)).re +
      ‖t‖ ^ 2 * G.energy C = ∑ a, ∑ b,
      ((1 / 2) * (‖F a b‖ ^ 2 * G.r a b) +
        (t * ((starRingEnd ℂ) (F a b) * C a b * (G.r a b : ℂ))).re +
        ‖t‖ ^ 2 * ((1 / 2) * (‖C a b‖ ^ 2 * G.r a b))) := by
    unfold ElecNetwork.energy
    simp only [Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  rw [lhs, rhs]

lemma min_energy_orth (F : V → V → ℂ) (πbar : V → ℂ) (hmin : G.IsMinEnergyFlow F πbar)
    (d : EuclideanSpace ℂ (V × V)) (hd : P1 G d = 0) (hsw : act (swapM V) d = -d) :
    inner ℂ (G.flowEmbed F) d = 0 := by
  obtain ⟨hF, hnet, hle⟩ := hmin
  have hdanti : ∀ a b, d (b, a) = -d (a, b) := by
    intro a b
    have := congrArg (fun x : EuclideanSpace ℂ (V × V) => x (a, b)) hsw
    simp only [act_swapM, Prod.swap_prod_mk, PiLp.neg_apply] at this
    exact this
  set C : V → V → ℂ := fun a b =>
    if G.adj a b = true then d (a, b) / ((Real.sqrt (G.r a b) : ℝ) : ℂ) else 0 with hCdef
  have hsqrt_pos : ∀ a b, G.adj a b = true → 0 < Real.sqrt (G.r a b) :=
    fun a b h => Real.sqrt_pos.mpr (G.r_pos a b h)
  have hCflow : G.IsFlow C := by
    constructor
    · intro v w
      simp only [hCdef]
      rw [G.adj_symm w v]
      split_ifs with h
      · rw [hdanti v w, G.r_symm w v]
        ring
      · simp
    · intro v w h
      simp only [hCdef, h]
      simp
  have hCnet : ∀ a, ∑ b, C a b = 0 := by
    intro a
    obtain ⟨b0, hb0⟩ := G.nbr a
    have hP := congrArg (fun x : EuclideanSpace ℂ (V × V) => x (a, b0)) hd
    simp only [P1, act_proj1, PiLp.zero_apply] at hP
    have hs0 : s G a b0 ≠ 0 := by
      unfold s ElecNetwork.walk
      rw [if_pos hb0]
      exact (Real.sqrt_pos.mpr (div_pos (rv_pos G a) (G.r_pos a b0 hb0))).ne'
    have hsum : ∑ e, ((s G a e : ℝ) : ℂ) * d (a, e) = 0 := by
      rcases mul_eq_zero.mp hP with h | h
      · exact absurd (by exact_mod_cast h) hs0
      · exact h
    have hrel : ∑ e, ((s G a e : ℝ) : ℂ) * d (a, e) =
        ((Real.sqrt (G.rv a) : ℝ) : ℂ) * ∑ b, C a b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp only [hCdef]
      split_ifs with h
      · have hm := s_mul_sqrt_r G a e h
        have hne : ((Real.sqrt (G.r a e) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (hsqrt_pos a e h).ne'
        rw [← hm]
        push_cast
        field_simp
      · have h1 : G.adj a e = false := by simpa using h
        rw [s_zero_of_not_adj G a e h1]
        simp
    rw [hrel] at hsum
    have hne : ((Real.sqrt (G.rv a) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (rv_pos G a)).ne'
    rcases mul_eq_zero.mp hsum with h | h
    · exact absurd h hne
    · exact h
  set X : ℂ := ∑ a, ∑ b, (starRingEnd ℂ) (F a b) * C a b * (G.r a b : ℂ) with hX
  have hinner : inner ℂ (G.flowEmbed F) d = X := by
    rw [hX, PiLp.inner_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [ElecNetwork.flowEmbed, PiLp.toLp_apply, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal, hCdef]
    split_ifs with h
    · have hne : ((Real.sqrt (G.r a b) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (hsqrt_pos a b h).ne'
      have hr : ((Real.sqrt (G.r a b) : ℝ) : ℂ) * ((Real.sqrt (G.r a b) : ℝ) : ℂ) = (G.r a b : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (G.r_pos a b h).le]
      field_simp
      rw [← hr]
      ring
    · have h1 : G.adj a b = false := by simpa using h
      rw [hF.2 a b h1]
      simp
  rw [hinner]
  by_contra hX0
  have hEC := energy_nonneg G C hCflow
  set ε : ℝ := 1 / (1 + G.energy C) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  set t : ℂ := -(ε : ℂ) * (starRingEnd ℂ) X with ht
  have hflow' : G.IsFlow (fun a b => F a b + t * C a b) := by
    constructor
    · intro v w
      show F v w + t * C v w = -(F w v + t * C w v)
      rw [hF.1 v w, hCflow.1 v w]
      ring
    · intro v w h
      show F v w + t * C v w = 0
      rw [hF.2 v w h, hCflow.2 v w h]
      ring
  have hnet' : ElecNetwork.netFlow (fun a b => F a b + t * C a b) = πbar := by
    rw [← hnet]
    funext a
    unfold ElecNetwork.netFlow
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hCnet a, mul_zero, add_zero]
  have hge := hle _ hflow' hnet'
  rw [energy_add_smul] at hge
  have htX : (t * X).re = -(ε * ‖X‖ ^ 2) := by
    rw [ht]
    have : -(ε : ℂ) * (starRingEnd ℂ) X * X = ((-(ε * ‖X‖ ^ 2) : ℝ) : ℂ) := by
      rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [this, Complex.ofReal_re]
  have htn : ‖t‖ ^ 2 = ε ^ 2 * ‖X‖ ^ 2 := by
    rw [ht, norm_mul, norm_neg, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs,
      abs_of_pos hεpos]
    ring
  rw [htX, htn] at hge
  have hXpos : 0 < ‖X‖ ^ 2 := by
    have : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    positivity
  have hkey : ε * G.energy C < 1 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have : ε ^ 2 * ‖X‖ ^ 2 * G.energy C < ε * ‖X‖ ^ 2 := by
    have := mul_lt_mul_of_pos_left hkey (mul_pos hεpos hXpos)
    nlinarith
  linarith

end Lower

section Lower2

variable {V : Type} [Fintype V] [DecidableEq V] (G : ElecNetwork V)

lemma Uop_flow (hR : G.totalR = 1) (F : V → V → ℂ) (hF : G.IsFlow F) (πbar : V → ℂ)
    (hnet : ElecNetwork.netFlow F = πbar) :
    act G.Uop (G.flowEmbed F) = -G.Nmap (flowVec G.stat πbar) +
      (G.flowEmbed F - G.Nmap (flowVec G.stat πbar)) := by
  rw [act_Uop, swap_flowEmbed G F hF, P1_neg, P1_flowEmbed G hR F hF πbar hnet, two_smul]
  abel

lemma inner_w_d (hR : G.totalR = 1) (F : V → V → ℂ) (πbar : V → ℂ)
    (hmin : G.IsMinEnergyFlow F πbar) (d : EuclideanSpace ℂ (V × V)) (hd : P1 G d = 0)
    (hsw : act (swapM V) d = -d) :
    inner ℂ (G.flowEmbed F - G.Nmap (flowVec G.stat πbar)) d = 0 := by
  rw [inner_sub_left, min_energy_orth G F πbar hmin d hd hsw,
    inner_range_ker G _ d (P1_Nmap G _) hd, sub_zero]

lemma lower_trans (hR : G.totalR = 1) (F : V → V → ℂ) (πbar : V → ℂ)
    (hmin : G.IsMinEnergyFlow F πbar) (τ' : EuclideanSpace ℂ (V × V))
    (w' : EuclideanSpace ℂ (V × V))
    (h : TransducesWith G.Top (G.Nmap (flowVec G.stat πbar)) τ' w') :
    ‖G.flowEmbed F - act G.proj1 (G.flowEmbed F)‖ ^ 2 ≤ ‖w'‖ ^ 2 := by
  obtain ⟨hF, hnet, _⟩ := hmin
  have hPf : P1 G (G.flowEmbed F) = G.Nmap (flowVec G.stat πbar) := P1_flowEmbed G hR F hF πbar hnet
  have hA : act G.proj1 (G.flowEmbed F) = G.Nmap (flowVec G.stat πbar) := hPf
  rw [hA]
  set σ := G.Nmap (flowVec G.stat πbar) with hσ
  set f := G.flowEmbed F with hf
  set w := f - σ with hw
  have hPσ : P1 G σ = σ := P1_Nmap G _
  have hPw : P1 G w = 0 := by rw [hw, P1_sub, hPf, hPσ, sub_self]
  unfold TransducesWith at h
  rw [act_Top, act_Aop, hPσ, sub_self, zero_add, act_Bmat, act_Aop, P1_idem, sub_self,
    add_zero] at h
  obtain ⟨h1, h2⟩ := pubCat_inj h
  set u := σ + (w' - P1 G w') with hu
  set z := P1 G w' with hz
  -- h1 : P1 (Uop u) = τ', h2 : Uop u - P1 (Uop u) + z = w'
  have hUu : act G.Uop u = τ' + (w' - z) := by
    rw [← h1, ← h2]
    abel
  set d := (w' - z) - w with hd
  have hPd : P1 G d = 0 := by
    rw [hd, P1_sub, P1_sub, hz, P1_idem, sub_self, hPw, sub_self]
  have hu' : u = f + d := by
    rw [hu, hd, hw]
    abel
  have hUd : act G.Uop d = (τ' + σ) + d := by
    have e := hUu
    rw [hu', act_add, Uop_flow G hR F hF πbar hnet] at e
    rw [← hσ, ← hf] at e
    have : act G.Uop d = τ' + (w' - z) - (-σ + (f - σ)) := by
      rw [← e]
      abel
    rw [this, hd, hw]
    abel
  have hPv : P1 G (τ' + σ) = τ' + σ := by
    rw [P1_add, hPσ, ← h1, P1_idem]
  obtain ⟨_, hsw⟩ := key_lower G d (τ' + σ) hPd hPv hUd
  have horth : inner ℂ w d = 0 := inner_w_d G hR F πbar ⟨hF, hnet, by assumption⟩ d hPd hsw
  have hsplit := norm_sq_split G w'
  have hwd : w' - P1 G w' = w + d := by
    rw [hd, ← hz]
    abel
  rw [hwd] at hsplit
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w d horth
  have h3 : ‖w + d‖ ^ 2 = ‖w‖ ^ 2 + ‖d‖ ^ 2 := by rw [sq, sq, sq]; exact hpy
  nlinarith [sq_nonneg ‖P1 G w'‖, sq_nonneg ‖d‖]

lemma lower_43 (hR : G.totalR = 1) (F : V → V → ℂ) (πbar : V → ℂ)
    (hmin : G.IsMinEnergyFlow F πbar) (τ : EuclideanSpace ℂ V)
    (w' : EuclideanSpace ℂ (V × V)) (hw0 : act G.proj1 w' = 0)
    (hU : act G.Uop (G.Nmap (flowVec G.stat πbar) + w') = G.Nmap τ + w') :
    ‖G.flowEmbed F - act G.proj1 (G.flowEmbed F)‖ ^ 2 ≤ ‖w'‖ ^ 2 := by
  have hmin' := hmin
  obtain ⟨hF, hnet, _⟩ := hmin
  have hPf : P1 G (G.flowEmbed F) = G.Nmap (flowVec G.stat πbar) := P1_flowEmbed G hR F hF πbar hnet
  have hA : act G.proj1 (G.flowEmbed F) = G.Nmap (flowVec G.stat πbar) := hPf
  rw [hA]
  set σ := G.Nmap (flowVec G.stat πbar) with hσ
  set f := G.flowEmbed F with hf
  set w := f - σ with hw
  have hPσ : P1 G σ = σ := P1_Nmap G _
  have hPw : P1 G w = 0 := by rw [hw, P1_sub, hPf, hPσ, sub_self]
  have hPw' : P1 G w' = 0 := hw0
  set d := w' - w with hd
  have hPd : P1 G d = 0 := by rw [hd, P1_sub, hPw', hPw, sub_self]
  have hsum : σ + w' = f + d := by
    rw [hd, hw]
    abel
  have hUd : act G.Uop d = (G.Nmap τ + σ) + d := by
    have e := hU
    rw [hsum, act_add, Uop_flow G hR F hF πbar hnet] at e
    rw [← hσ, ← hf] at e
    have : act G.Uop d = G.Nmap τ + w' - (-σ + (f - σ)) := by
      rw [← e]
      abel
    rw [this, hd, hw]
    abel
  have hPv : P1 G (G.Nmap τ + σ) = G.Nmap τ + σ := by
    rw [P1_add, hPσ, P1_Nmap]
  obtain ⟨_, hsw⟩ := key_lower G d (G.Nmap τ + σ) hPd hPv hUd
  have horth : inner ℂ w d = 0 := inner_w_d G hR F πbar hmin' d hPd hsw
  have hwd : w' = w + d := by
    rw [hd]
    abel
  rw [hwd]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w d horth
  have h3 : ‖w + d‖ ^ 2 = ‖w‖ ^ 2 + ‖d‖ ^ 2 := by rw [sq, sq, sq]; exact hpy
  nlinarith [sq_nonneg ‖d‖]

lemma norm_sq_flowEmbed (F : V → V → ℂ) (hF : G.IsFlow F) :
    ‖G.flowEmbed F‖ ^ 2 = 2 * G.energy F := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  unfold ElecNetwork.energy
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [ElecNetwork.flowEmbed, PiLp.toLp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  by_cases h : G.adj a b = true
  · rw [Real.sq_sqrt (G.r_pos a b h).le]
  · have h1 : G.adj a b = false := by simpa using h
    rw [hF.2 a b h1]
    simp

lemma effRes_eq (F : V → V → ℂ) (πbar : V → ℂ) (hmin : G.IsMinEnergyFlow F πbar) :
    G.effRes πbar = G.energy F := by
  unfold ElecNetwork.effRes
  apply IsLeast.csInf_eq
  refine ⟨⟨F, hmin.1, hmin.2.1, rfl⟩, ?_⟩
  rintro e ⟨F', hF', hnet', rfl⟩
  exact hmin.2.2 F' hF' hnet'

end Lower2

section Exist

variable {V : Type} [Fintype V] [DecidableEq V] (G : ElecNetwork V)

/-- The unit flow along the edge `u → v`. -/
def edgeFlow (u v : V) : V → V → ℂ :=
  fun x y => (if x = u ∧ y = v then 1 else 0) - (if x = v ∧ y = u then 1 else 0)

lemma edgeFlow_isFlow (u v : V) (h : G.adj u v = true) : G.IsFlow (edgeFlow u v) := by
  constructor
  · intro x y
    simp only [edgeFlow]
    by_cases h1 : x = u ∧ y = v <;> by_cases h2 : x = v ∧ y = u <;>
      simp [h1, h2, and_comm]
  · intro x y hxy
    simp only [edgeFlow]
    have h1 : ¬(x = u ∧ y = v) := by
      rintro ⟨rfl, rfl⟩
      rw [h] at hxy
      exact Bool.noConfusion hxy
    have h2 : ¬(x = v ∧ y = u) := by
      rintro ⟨rfl, rfl⟩
      rw [G.adj_symm, h] at hxy
      exact Bool.noConfusion hxy
    simp [h1, h2]

lemma netFlow_edgeFlow (u v : V) :
    ElecNetwork.netFlow (edgeFlow u v) =
      fun x => (if x = u then (1 : ℂ) else 0) - (if x = v then 1 else 0) := by
  funext x
  unfold ElecNetwork.netFlow edgeFlow
  rw [Finset.sum_sub_distrib]
  congr 1
  · by_cases hx : x = u
    · simp [hx]
    · simp [hx]
  · by_cases hx : x = v
    · simp [hx]
    · simp [hx]

lemma isFlow_add (F F' : V → V → ℂ) (hF : G.IsFlow F) (hF' : G.IsFlow F') :
    G.IsFlow (fun x y => F x y + F' x y) := by
  constructor
  · intro x y
    show F x y + F' x y = -(F y x + F' y x)
    rw [hF.1 x y, hF'.1 x y]
    ring
  · intro x y h
    show F x y + F' x y = 0
    rw [hF.2 x y h, hF'.2 x y h]
    ring

lemma exists_unit_flow (a0 a : V) : ∃ F, G.IsFlow F ∧ ElecNetwork.netFlow F =
    fun x => (if x = a then (1 : ℂ) else 0) - (if x = a0 then 1 else 0) := by
  have hc := G.conn a a0
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨fun _ _ => 0, ⟨fun _ _ => by simp, fun _ _ _ => rfl⟩, ?_⟩
    funext x
    simp [ElecNetwork.netFlow]
  | head hac _ ih =>
    rename_i a' c _
    obtain ⟨F, hF, hnet⟩ := ih
    refine ⟨fun x y => F x y + edgeFlow a' c x y, isFlow_add G _ _ hF (edgeFlow_isFlow G a' c hac), ?_⟩
    funext x
    have e1 := congrFun hnet x
    have e2 := congrFun (netFlow_edgeFlow a' c) x
    unfold ElecNetwork.netFlow at e1 e2 ⊢
    rw [Finset.sum_add_distrib, e1, e2]
    ring

lemma exists_flow (πbar : V → ℂ) (hsum : ∑ v, πbar v = 0) :
    ∃ F, G.IsFlow F ∧ ElecNetwork.netFlow F = πbar := by
  by_cases hV : IsEmpty V
  · refine ⟨fun _ _ => 0, ⟨fun _ _ => by simp, fun _ _ _ => rfl⟩, ?_⟩
    funext v
    exact isEmptyElim v
  · rw [not_isEmpty_iff] at hV
    obtain ⟨a0⟩ := hV
    choose Fa hFa hneta using fun a => exists_unit_flow G a0 a
    refine ⟨fun x y => ∑ a, πbar a * Fa a x y, ⟨?_, ?_⟩, ?_⟩
    · intro x y
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [(hFa a).1 x y]
      ring
    · intro x y h
      apply Finset.sum_eq_zero
      intro a _
      rw [(hFa a).2 x y h, mul_zero]
    · funext x
      unfold ElecNetwork.netFlow
      rw [Finset.sum_comm]
      have : ∀ a, ∑ y, πbar a * Fa a x y = πbar a * ((if x = a then (1 : ℂ) else 0) -
          (if x = a0 then 1 else 0)) := by
        intro a
        rw [← Finset.mul_sum]
        have := congrFun (hneta a) x
        unfold ElecNetwork.netFlow at this
        rw [this]
      simp only [this, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hsum, zero_mul, sub_zero]
      simp [mul_ite]

lemma continuous_energy : Continuous (fun F : V → V → ℂ => G.energy F) := by
  unfold ElecNetwork.energy
  fun_prop

lemma exists_min_flow (πbar : V → ℂ) (hsum : ∑ v, πbar v = 0) :
    ∃ F, G.IsMinEnergyFlow F πbar := by
  obtain ⟨F0, hF0, hnet0⟩ := exists_flow G πbar hsum
  set E0 := G.energy F0 with hE0
  set K : Set (V → V → ℂ) := {F | G.IsFlow F ∧ ElecNetwork.netFlow F = πbar ∧ G.energy F ≤ E0}
    with hK
  have hE0nn : 0 ≤ E0 := energy_nonneg G F0 hF0
  have hclosed : IsClosed K := by
    have h1 : IsClosed {F : V → V → ℂ | ∀ v w, F v w = -F w v} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun w =>
        isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : IsClosed {F : V → V → ℂ | ∀ v w, G.adj v w = false → F v w = 0} := by
      have e : {F : V → V → ℂ | ∀ v w, G.adj v w = false → F v w = 0} =
          ⋂ v, ⋂ w, {F : V → V → ℂ | G.adj v w = false → F v w = 0} := by
        ext F
        simp
      rw [e]
      refine isClosed_iInter fun v => isClosed_iInter fun w => ?_
      by_cases hvw : G.adj v w = false
      · have e2 : {F : V → V → ℂ | G.adj v w = false → F v w = 0} = {F | F v w = 0} := by
          ext F
          simp [hvw]
        rw [e2]
        exact isClosed_eq ((continuous_apply w).comp (continuous_apply v)) continuous_const
      · have e2 : {F : V → V → ℂ | G.adj v w = false → F v w = 0} = Set.univ := by
          ext F
          simp [hvw]
        rw [e2]
        exact isClosed_univ
    have h3 : IsClosed {F : V → V → ℂ | ElecNetwork.netFlow F = πbar} := by
      have : {F : V → V → ℂ | ElecNetwork.netFlow F = πbar} =
          {F | ∀ v, ∑ w, F v w = πbar v} := by
        ext F
        simp only [Set.mem_setOf_eq, ElecNetwork.netFlow]
        exact ⟨fun h v => congrFun h v, fun h => funext h⟩
      rw [this]
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun v => isClosed_eq (by fun_prop) (by fun_prop)
    have h4 : IsClosed {F : V → V → ℂ | G.energy F ≤ E0} :=
      isClosed_le (continuous_energy G) continuous_const
    have : K = ({F : V → V → ℂ | ∀ v w, F v w = -F w v} ∩
        {F | ∀ v w, G.adj v w = false → F v w = 0}) ∩
        {F | ElecNetwork.netFlow F = πbar} ∩ {F | G.energy F ≤ E0} := by
      ext F
      simp only [hK, Set.mem_setOf_eq, Set.mem_inter_iff, ElecNetwork.IsFlow]
      tauto
    rw [this]
    exact ((h1.inter h2).inter h3).inter h4
  set M : ℝ := ∑ a, ∑ b, (if G.adj a b = true then 2 * E0 / G.r a b else 0) with hM
  have hbound : ∀ F ∈ K, ∀ a b, ‖F a b‖ ≤ Real.sqrt M := by
    rintro F ⟨hF, _, hEF⟩ a b
    apply Real.le_sqrt_of_sq_le
    by_cases h : G.adj a b = true
    · have hr := G.r_pos a b h
      have hterm : ‖F a b‖ ^ 2 * G.r a b ≤ 2 * G.energy F := by
        unfold ElecNetwork.energy
        rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
        have hnn : ∀ v w, 0 ≤ ‖F v w‖ ^ 2 * G.r v w := by
          intro v w
          by_cases hvw : G.adj v w = true
          · exact mul_nonneg (sq_nonneg _) (G.r_pos v w hvw).le
          · have h1 : G.adj v w = false := by simpa using hvw
            rw [hF.2 v w h1]
            simp
        calc ‖F a b‖ ^ 2 * G.r a b ≤ ∑ w, ‖F a w‖ ^ 2 * G.r a w :=
              Finset.single_le_sum (f := fun w => ‖F a w‖ ^ 2 * G.r a w)
                (fun w _ => hnn a w) (Finset.mem_univ b)
          _ ≤ ∑ v, ∑ w, ‖F v w‖ ^ 2 * G.r v w :=
              Finset.single_le_sum (f := fun v => ∑ w, ‖F v w‖ ^ 2 * G.r v w)
                (fun v _ => Finset.sum_nonneg fun w _ => hnn v w) (Finset.mem_univ a)
      have h1 : ‖F a b‖ ^ 2 ≤ 2 * E0 / G.r a b := by
        rw [le_div_iff₀ hr]
        linarith
      have hnn2 : ∀ v w, 0 ≤ (if G.adj v w = true then 2 * E0 / G.r v w else 0) := by
        intro v w
        split_ifs with hvw
        · exact div_nonneg (by linarith) (G.r_pos v w hvw).le
        · exact le_rfl
      calc ‖F a b‖ ^ 2 ≤ (if G.adj a b = true then 2 * E0 / G.r a b else 0) := by
            rw [if_pos h]; exact h1
        _ ≤ ∑ w, (if G.adj a w = true then 2 * E0 / G.r a w else 0) :=
            Finset.single_le_sum (f := fun w => if G.adj a w = true then 2 * E0 / G.r a w else 0)
              (fun w _ => hnn2 a w) (Finset.mem_univ b)
        _ ≤ M := Finset.single_le_sum
              (f := fun v => ∑ w, (if G.adj v w = true then 2 * E0 / G.r v w else 0))
              (fun v _ => Finset.sum_nonneg fun w _ => hnn2 v w) (Finset.mem_univ a)
    · have h1 : G.adj a b = false := by simpa using h
      rw [hF.2 a b h1, norm_zero]
      have : 0 ≤ M := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => by
        split_ifs with hvw
        · exact div_nonneg (by linarith) (G.r_pos v w hvw).le
        · exact le_rfl
      nlinarith
  have hsub : K ⊆ Metric.closedBall 0 (Real.sqrt M) := by
    intro F hF
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro b
    exact hbound F hF a b
  have hcpt : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hclosed (Metric.isBounded_closedBall.subset hsub)
  have hne : K.Nonempty := ⟨F0, hF0, hnet0, le_rfl⟩
  obtain ⟨Fm, hFm, hmin⟩ := hcpt.exists_isMinOn hne (continuous_energy G).continuousOn
  refine ⟨Fm, hFm.1, hFm.2.1, ?_⟩
  intro F' hF' hnet'
  by_cases hle : G.energy F' ≤ E0
  · exact hmin ⟨hF', hnet', hle⟩
  · push Not at hle
    exact le_trans hFm.2.2 hle.le

end Exist

end T44Aux

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : ElecNetwork V)
    (hR : G.totalR = 1) :
    G.Top ∈ Matrix.unitaryGroup ((V × V) ⊕ (V × V)) ℂ ∧
    TransducesWith G.Top (G.Nmap (sqrtVec G.stat)) (G.Nmap (sqrtVec G.stat)) 0 ∧
    transductionComplexity G.Top (G.Nmap (sqrtVec G.stat)) = 0 ∧
    G.lemma43Complexity (sqrtVec G.stat) = 0 ∧
    ∀ πbar : V → ℂ, ∑ v, πbar v = 0 →
      (∃ F, G.IsMinEnergyFlow F πbar) ∧
      ∀ F, G.IsMinEnergyFlow F πbar →
        TransducesWith G.Top (G.Nmap (flowVec G.stat πbar)) (-G.Nmap (flowVec G.stat πbar))
          (G.flowEmbed F - act G.proj1 (G.flowEmbed F)) ∧
        ‖G.flowEmbed F - act G.proj1 (G.flowEmbed F)‖ ^ 2 =
          2 * G.effRes πbar - ‖flowVec G.stat πbar‖ ^ 2 ∧
        transductionComplexity G.Top (G.Nmap (flowVec G.stat πbar)) =
          2 * G.effRes πbar - ‖flowVec G.stat πbar‖ ^ 2 ∧
        G.lemma43Complexity (flowVec G.stat πbar) =
          2 * G.effRes πbar - ‖flowVec G.stat πbar‖ ^ 2 := by

  refine ⟨T44Aux.Top_unitary G, T44Aux.trans_sqrt G hR, ?_, ?_, ?_⟩
  · unfold transductionComplexity
    apply IsLeast.csInf_eq
    refine ⟨⟨_, 0, T44Aux.trans_sqrt G hR, by simp⟩, ?_⟩
    rintro c ⟨τ, w, _, rfl⟩
    exact sq_nonneg _
  · unfold ElecNetwork.lemma43Complexity
    apply IsLeast.csInf_eq
    refine ⟨⟨sqrtVec G.stat, 0, T44Aux.act_zero_vec _, ?_, by simp⟩, ?_⟩
    · simp only [add_zero]
      exact T44Aux.Uop_sqrt G hR
    · rintro c ⟨τ, w, _, _, rfl⟩
      exact sq_nonneg _
  · intro πbar hsum
    refine ⟨T44Aux.exists_min_flow G πbar hsum, ?_⟩
    intro F hmin
    have hF := hmin.1
    have hnet := hmin.2.1
    have hPf : act G.proj1 (G.flowEmbed F) = G.Nmap (flowVec G.stat πbar) :=
      T44Aux.P1_flowEmbed G hR F hF πbar hnet
    have hnorm : ‖G.flowEmbed F - act G.proj1 (G.flowEmbed F)‖ ^ 2 =
        2 * G.effRes πbar - ‖flowVec G.stat πbar‖ ^ 2 := by
      have hsplit := T44Aux.norm_sq_split G (G.flowEmbed F)
      have hP : T44Aux.P1 G (G.flowEmbed F) = G.Nmap (flowVec G.stat πbar) := hPf
      rw [hP, T44Aux.norm_sq_Nmap, T44Aux.norm_sq_flowEmbed G F hF,
        ← T44Aux.effRes_eq G F πbar hmin] at hsplit
      rw [hPf]
      linarith
    refine ⟨T44Aux.trans_flow G hR F hF πbar hnet, hnorm, ?_, ?_⟩
    · rw [← hnorm]
      unfold transductionComplexity
      apply IsLeast.csInf_eq
      refine ⟨⟨_, _, T44Aux.trans_flow G hR F hF πbar hnet, rfl⟩, ?_⟩
      rintro c ⟨τ, w, hT, rfl⟩
      exact T44Aux.lower_trans G hR F πbar hmin τ w hT
    · rw [← hnorm]
      unfold ElecNetwork.lemma43Complexity
      apply IsLeast.csInf_eq
      refine ⟨⟨-flowVec G.stat πbar, G.flowEmbed F - act G.proj1 (G.flowEmbed F), ?_, ?_, rfl⟩, ?_⟩
      · have : act G.proj1 (G.flowEmbed F - act G.proj1 (G.flowEmbed F)) =
            T44Aux.P1 G (G.flowEmbed F - T44Aux.P1 G (G.flowEmbed F)) := rfl
        rw [this, T44Aux.P1_sub, T44Aux.P1_idem, sub_self]
      · rw [hPf, T44Aux.Nmap_neg]
        have e : G.Nmap (flowVec G.stat πbar) + (G.flowEmbed F - G.Nmap (flowVec G.stat πbar)) =
            G.flowEmbed F := by abel
        rw [e, T44Aux.Uop_flow G hR F hF πbar hnet]
      · rintro c ⟨τ, w, hw0, hU, rfl⟩
        exact T44Aux.lower_43 G hR F πbar hmin τ w hw0 hU
