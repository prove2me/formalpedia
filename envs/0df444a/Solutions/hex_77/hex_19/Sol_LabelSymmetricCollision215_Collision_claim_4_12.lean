-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.claim_4_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:32:21.459032+00:00
-- url     : https://prove2.me/submissions/38ecc8b1-407f-49c0-b831-0d5bd8403d90
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor
import Theorems.hex_75.hex_e4.Thm_LabelSymmetricCollision215_Collision_lemma_4_10
import Theorems.hex_d0.hex_df.Thm_LabelSymmetricCollision215_Collision_claim_4_8

set_option autoImplicit false

namespace LabelSymmetricCollision215.Collision
attribute [local instance] Classical.propDecidable

theorem c412_mat_apply {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) (v : H κ)
    (a : ι) : mat m v a = ∑ b, m a b * v b := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem c412_adj {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) :
    (mat m).adjoint = mat m.conjTranspose := by
  unfold mat
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

/-- The Gram entries of the deletion matrix. -/
theorem c412_gram (N s : ℕ) [NeZero N] (i y : InjectiveTuple N s) :
    ∑ z : Deleted N s,
      star (if ∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = i.val j.val then (1 : ℂ) else 0) *
      (if ∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = y.val j.val then (1 : ℂ) else 0) =
    (if (Finset.univ.filter (fun j => i.val j ≠ y.val j)).card = 1 then 1 else 0) +
      (if i = y then (s : ℂ) else 0) := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ r : Fin s,
      (∑ z : {z : ({j : Fin s // j ≠ r} → ZMod N) // Function.Injective z},
        star (if ∀ j : {j : Fin s // j ≠ r}, z.val j = i.val j.val then (1 : ℂ) else 0) *
        (if ∀ j : {j : Fin s // j ≠ r}, z.val j = y.val j.val then (1 : ℂ) else 0)) =
      (if ∀ j : {j : Fin s // j ≠ r}, i.val j.val = y.val j.val then 1 else 0) := by
    intro r
    let z0 : {z : ({j : Fin s // j ≠ r} → ZMod N) // Function.Injective z} :=
      ⟨fun j => i.val j.val, fun a b h => Subtype.ext (i.2 h)⟩
    rw [Finset.sum_eq_single z0]
    · simp only [z0, implies_true, if_true, star_one, one_mul]
    · intro z _ hz
      rw [if_neg, star_zero, zero_mul]
      intro h
      exact hz (Subtype.ext (funext h))
    · simp
  simp only [hinner]
  set D := Finset.univ.filter (fun j => i.val j ≠ y.val j) with hD
  have hiff : ∀ r : Fin s, (∀ j : {j : Fin s // j ≠ r}, i.val j.val = y.val j.val) ↔ D ⊆ {r} := by
    intro r
    constructor
    · intro h j hj
      simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hjr
      exact hj (h ⟨j, by simpa using hjr⟩)
    · intro h j
      by_contra hne
      have := h (show j.val ∈ D by simp [hD, hne])
      exact j.2 (by simpa using this)
  simp only [hiff]
  by_cases hiy : i = y
  · subst hiy
    have hD0 : D = ∅ := by simp [hD]
    simp [hD0]
  · rw [if_neg hiy, add_zero]
    have hne : D.Nonempty := by
      by_contra h0
      apply hiy
      apply Subtype.ext
      funext j
      by_contra hj
      exact h0 ⟨j, by simp [hD, hj]⟩
    by_cases h1 : D.card = 1
    · obtain ⟨r0, hr0⟩ := Finset.card_eq_one.1 h1
      rw [if_pos h1, hr0]
      simp only [Finset.singleton_subset_iff, Finset.mem_singleton]
      rw [Finset.sum_ite_eq]; simp
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      intro hsub
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      have : 0 < D.card := Finset.card_pos.2 hne
      omega

theorem c412_hop (N s : ℕ) [NeZero N] :
    (deletion N s).adjoint.comp (deletion N s) =
      arrangement N s + (s : ℂ) • ContinuousLinearMap.id ℂ _ := by
  let Dm : Matrix (Deleted N s) (InjectiveTuple N s) ℂ := fun z y =>
    if ∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = y.val j.val then 1 else 0
  have hdel : deletion N s = mat Dm := rfl
  let Am : Matrix (InjectiveTuple N s) (InjectiveTuple N s) ℂ := fun y z =>
    if (Finset.univ.filter (fun j => y.val j ≠ z.val j)).card = 1 then 1 else 0
  have harr : arrangement N s = mat Am := rfl
  rw [hdel, harr, c412_adj]
  ext1 v
  ext i
  rw [ContinuousLinearMap.comp_apply, c412_mat_apply]
  simp only [c412_mat_apply, Matrix.conjTranspose_apply]
  rw [ContinuousLinearMap.add_apply, PiLp.add_apply, c412_mat_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
    smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : (s : ℂ) * v i = ∑ y, (if i = y then (s : ℂ) else 0) * v y := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← c412_gram N s i y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Spectral gap of `D*D` on the orthogonal complement of `ker D`. -/
theorem c412_gap (N s : ℕ) [NeZero N] (hs : 1 ≤ s) (hN : 2 * s ≤ N)
    (z : H (InjectiveTuple N s))
    (hz : ∀ w : H (InjectiveTuple N s), deletion N s w = 0 → inner ℂ w z = 0) :
    ((N : ℝ) - 2 * s + 2) * ‖z‖ ^ 2 ≤ ‖deletion N s z‖ ^ 2 := by
  set Dl := deletion N s with hDl
  set T := Dl.adjoint.comp Dl with hTdef
  have hT : (T : H (InjectiveTuple N s) →ₗ[ℂ] H (InjectiveTuple N s)).IsSymmetric := by
    intro x y
    simp only [hTdef, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hn : Module.finrank ℂ (H (InjectiveTuple N s)) =
      Module.finrank ℂ (H (InjectiveTuple N s)) := rfl
  set b := hT.eigenvectorBasis hn with hb_def
  set μ := hT.eigenvalues hn with hμ_def
  have hb : ∀ i, T (b i) = ((μ i : ℝ) : ℂ) • b i := fun i => hT.apply_eigenvectorBasis hn i
  obtain ⟨-, h2, -, -, h5, -, -⟩ := lemma_4_10 N s hs hN
  have hA : ∀ i, arrangement N s (b i) = (((μ i - s : ℝ)) : ℂ) • b i := by
    intro i
    have h := hb i
    rw [hTdef, c412_hop] at h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply] at h
    rw [Complex.ofReal_sub, sub_smul, ← h]
    simp
  have hEig : ∀ i, Eigen N s (μ i - s) := fun i =>
    ⟨b i, fun h0 => by simpa [h0] using b.orthonormal.1 i, hA i⟩
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => by have := h2 _ (hEig i); linarith
  have hμgap : ∀ i, 0 < μ i → (N : ℝ) - 2 * s + 2 ≤ μ i := by
    intro i hi
    have := h5 _ (hEig i) (by linarith)
    linarith
  -- components along the kernel vanish
  have hker : ∀ i, μ i = 0 → inner ℂ (b i) z = 0 := by
    intro i hi
    apply hz
    have hTb : T (b i) = 0 := by rw [hb i, hi]; simp
    have : ‖Dl (b i)‖ ^ 2 = 0 := by
      have e : (inner ℂ (b i) (T (b i)) : ℂ) = ((‖Dl (b i)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hTdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]
        simp
      rw [hTb, inner_zero_right] at e
      exact_mod_cast e.symm
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    exact norm_eq_zero.mp this
  -- expansions in the eigenbasis
  have hnorm : ‖z‖ ^ 2 = ∑ i, ‖inner ℂ (b i) z‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right]
  have hDz : ‖Dl z‖ ^ 2 = ∑ i, μ i * ‖inner ℂ (b i) z‖ ^ 2 := by
    have e1 : ((‖Dl z‖ ^ 2 : ℝ) : ℂ) = inner ℂ z (T z) := by
      rw [hTdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      simp
    have e2 : inner ℂ z (T z) = ∑ i, inner ℂ z (b i) * inner ℂ (b i) (T z) :=
      (b.sum_inner_mul_inner z (T z)).symm
    have e3 : ∀ i, inner ℂ (b i) (T z) = ((μ i : ℝ) : ℂ) * inner ℂ (b i) z := by
      intro i
      have := hT (b i) z
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, hb i, inner_smul_left, Complex.conj_ofReal]
    have e4 : ∀ i, inner ℂ z (b i) * (((μ i : ℝ) : ℂ) * inner ℂ (b i) z) =
        ((μ i * ‖inner ℂ (b i) z‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [← inner_conj_symm z (b i)]
      push_cast
      rw [← Complex.mul_conj', mul_comm (starRingEnd ℂ _) _]
      ring
    have : ((‖Dl z‖ ^ 2 : ℝ) : ℂ) = ((∑ i, μ i * ‖inner ℂ (b i) z‖ ^ 2 : ℝ) : ℂ) := by
      rw [e1, e2]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rw [e3 i]
      have := e4 i
      push_cast at this
      exact this
    exact_mod_cast this
  rw [hnorm, hDz, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases eq_or_lt_of_le (hμ0 i) with h0 | hpos
  · rw [hker i h0.symm, norm_zero]
    simp
  · exact mul_le_mul_of_nonneg_right (hμgap i hpos) (sq_nonneg _)


/-- The tuple with `a` in position `r` and `w` elsewhere. -/
def c412_ext {N s : ℕ} (r : Fin s) (w : {j : Fin s // j ≠ r} → ZMod N) (a : ZMod N) :
    Tuple N s :=
  fun j => if h : j = r then a else w ⟨j, h⟩

lemma c412_ext_update {N s : ℕ} (r : Fin s) (w : {j : Fin s // j ≠ r} → ZMod N) (a : ZMod N) :
    c412_ext r w a = Function.update (c412_ext r w 0) r a := by
  funext j
  by_cases h : j = r
  · subst h
    simp [c412_ext]
  · simp [c412_ext, h, Function.update_of_ne h]

/-- Free tensors vanish on non-injective tuples. -/
lemma c412_F_zero {N s : ℕ} [NeZero N] (x : H (Tuple N s)) (hx : x ∈ freeTensor N s)
    (y : Tuple N s) (hy : ¬ Function.Injective y) : x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y', rfl⟩ := hv
    have hne : y ≠ y'.val := fun h => hy (h ▸ y'.2)
    simp [basis, hne]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- Vectors orthogonal to the free tensors vanish on injective tuples. -/
lemma c412_Fperp_zero {N s : ℕ} [NeZero N] (c : H (Tuple N s)) (hc : c ∈ (freeTensor N s)ᗮ)
    (y : Tuple N s) (hy : Function.Injective y) : c y = 0 := by
  have hmem : basis y ∈ freeTensor N s := Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
  have h := (Submodule.mem_orthogonal _ _).mp hc _ hmem
  simpa [basis, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h

/-- Vectors of `W` have vanishing sums along each coordinate. -/
lemma c412_W_sum {N s : ℕ} [NeZero N] (x : H (Tuple N s)) (hx : x ∈ wTensor N s)
    (r : Fin s) (y : Tuple N s) : ∑ a : ZMod N, x (Function.update y r a) = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    have hsum : ∑ a : ZMod N, u r a = 0 := by
      have h := hu r
      simp only [zeroSum, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at h
      have h2 := c412_mat_apply (fun (_ : Unit) (_ : ZMod N) => (1 / (Real.sqrt N : ℂ))) (u r) ()
      rw [h] at h2
      simp only [PiLp.zero_apply] at h2
      rw [← Finset.mul_sum] at h2
      have hN : (1 / (Real.sqrt N : ℂ)) ≠ 0 := by
        have : (0 : ℝ) < Real.sqrt N :=
          Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
        simp only [one_div, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
        exact this.ne'
      exact (mul_eq_zero.mp h2.symm).resolve_left hN
    simp only [PiLp.toLp_apply, WithLp.ofLp_toLp]
    have e : ∀ a : ZMod N, ∏ r', u r' (Function.update y r a r') =
        u r a * ∏ r' ∈ Finset.univ.erase r, u r' (y r') := by
      intro a
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro r' hr'
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
    simp_rw [e]
    rw [← Finset.sum_mul, hsum, zero_mul]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [PiLp.add_apply]
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  | smul c a _ ha =>
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ha, mul_zero]

/-- The number of values making `ext r w a` non-injective is at most `s − 1`. -/
lemma c412_card_bad {N s : ℕ} [NeZero N] (r : Fin s) (w : {j : Fin s // j ≠ r} → ZMod N)
    (hw : Function.Injective w) :
    (Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext r w a))).card ≤ s - 1 := by
  have hsub : Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext r w a)) ⊆
      Finset.univ.image w := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    by_contra hna
    push_neg at hna
    apply ha
    intro i j hij
    by_cases hi : i = r <;> by_cases hj : j = r
    · rw [hi, hj]
    · exfalso
      simp only [c412_ext, hi, hj, dif_pos, dif_neg, not_false_eq_true] at hij
      exact hna ⟨j, hj⟩ hij.symm
    · exfalso
      simp only [c412_ext, hi, hj, dif_pos, dif_neg, not_false_eq_true] at hij
      exact hna ⟨i, hi⟩ hij
    · simp only [c412_ext, hi, hj, dif_neg, not_false_eq_true] at hij
      have := hw hij
      simpa using this
  calc (Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext r w a))).card
      ≤ (Finset.univ.image w).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset {j : Fin s // j ≠ r}).card := Finset.card_image_le
    _ = s - 1 := by
      rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]


/-- The deletion map on a vector supported on injective tuples. -/
lemma c412_D_apply {N s : ℕ} [NeZero N] (z : H (Tuple N s))
    (hz : ∀ y : Tuple N s, ¬ Function.Injective y → z y = 0) (t : Deleted N s) :
    deletion N s (WithLp.toLp 2 (fun y : InjectiveTuple N s => z y.val)) t =
      ∑ a : ZMod N, z (c412_ext t.1 t.2.val a) := by
  obtain ⟨r, w⟩ := t
  let Dm : Matrix (Deleted N s) (InjectiveTuple N s) ℂ := fun z y =>
    if ∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = y.val j.val then 1 else 0
  have hdel : deletion N s = mat Dm := rfl
  rw [hdel, c412_mat_apply]
  simp only [PiLp.toLp_apply, WithLp.ofLp_toLp]
  have key : ∀ y : InjectiveTuple N s, Dm ⟨r, w⟩ y * z y.val =
      ∑ a : ZMod N, (if y.val = c412_ext r w.val a then z (c412_ext r w.val a) else 0) := by
    intro y
    rw [Finset.sum_eq_single (y.val r)]
    · by_cases h : ∀ j : {j : Fin s // j ≠ r}, w.val j = y.val j.val
      · have he : y.val = c412_ext r w.val (y.val r) := by
          funext j
          by_cases hj : j = r
          · subst hj
            simp [c412_ext]
          · simp [c412_ext, hj, h ⟨j, hj⟩]
        have hD : Dm ⟨r, w⟩ y = 1 := if_pos h
        rw [hD, one_mul, if_pos he, ← he]
      · have he : y.val ≠ c412_ext r w.val (y.val r) := by
          intro he
          apply h
          intro j
          rw [he]
          simp [c412_ext, j.2]
        have hD : Dm ⟨r, w⟩ y = 0 := if_neg h
        rw [hD, zero_mul, if_neg he]
    · intro a _ ha
      rw [if_neg]
      intro he
      apply ha
      rw [he]
      simp [c412_ext]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hinj : Function.Injective (c412_ext r w.val a)
  · rw [Finset.sum_eq_single ⟨c412_ext r w.val a, hinj⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Subtype.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hz _ hinj]
    simp

/-- Each tuple arises from at most two (deleted position, value) pairs. -/
lemma c412_fiber {N s : ℕ} [NeZero N] (x : Tuple N s) :
    ((Finset.univ.filter (fun p : Deleted N s × ZMod N =>
        ¬ Function.Injective (c412_ext p.1.1 p.1.2.val p.2))).filter
      (fun p => c412_ext p.1.1 p.1.2.val p.2 = x)).card ≤ 2 := by
  set R := Finset.univ.filter (fun r : Fin s => (∃ j, j ≠ r ∧ x j = x r) ∧
    ∀ i i', i ≠ r → i' ≠ r → x i = x i' → i = i') with hR
  have hR2 : R.card ≤ 2 := by
    rcases R.eq_empty_or_nonempty with h0 | ⟨r1, hr1⟩
    · rw [h0]
      simp
    · have hr1' := (Finset.mem_filter.mp hr1).2
      obtain ⟨⟨j1, hj1, hx1⟩, -⟩ := hr1'
      have hsub : R ⊆ {r1, j1} := by
        intro r hr
        have hr' := (Finset.mem_filter.mp hr).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        push_neg at hne
        have := hr'.2 j1 r1 (fun h => hne.2 h.symm) (fun h => hne.1 h.symm) hx1
        exact hj1 this
      calc R.card ≤ ({r1, j1} : Finset (Fin s)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
  refine le_trans (Finset.card_le_card_of_injOn (fun p => p.1.1) ?_ ?_) hR2
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hp
    obtain ⟨hni, hx⟩ := hp
    obtain ⟨⟨r, w⟩, a⟩ := p
    simp only at hni hx ⊢
    simp only [hR, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    have hrest : ∀ i i', i ≠ r → i' ≠ r → x i = x i' → i = i' := by
      intro i i' hi hi' hii
      rw [← hx] at hii
      simp only [c412_ext, hi, hi', dif_neg, not_false_eq_true] at hii
      have := w.2 hii
      simpa using this
    refine ⟨?_, hrest⟩
    rw [hx] at hni
    by_contra hno
    push_neg at hno
    apply hni
    intro i i' hii
    by_cases hi : i = r <;> by_cases hi' : i' = r
    · rw [hi, hi']
    · exact absurd (hii ▸ rfl : x i' = x i) (fun h => hno i' hi' (by rw [← hi]; exact h))
    · exact absurd hii (fun h => hno i hi (by rw [← hi']; exact h))
    · exact hrest i i' hi hi' hii
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hp hq
    obtain ⟨⟨r, w⟩, a⟩ := p
    obtain ⟨⟨r', w'⟩, a'⟩ := q
    simp only at hpq hp hq
    subst hpq
    have hw : w = w' := by
      apply Subtype.ext
      funext j
      have h1 := congrFun hp.2 j.val
      have h2 := congrFun hq.2 j.val
      simp only [c412_ext, j.2, dif_neg, not_false_eq_true] at h1 h2
      rw [h1, h2]
    have ha : a = a' := by
      have h1 := congrFun hp.2 r
      have h2 := congrFun hq.2 r
      simp only [c412_ext, dif_pos] at h1 h2
      rw [h1, h2]
    subst hw
    subst ha
    rfl

end LabelSymmetricCollision215.Collision

open LabelSymmetricCollision215.Collision in
/-- Magniez–Zur, Claim 4.12, PDF 28 / printed 26. -/
theorem solution (N s : ℕ) [NeZero N] (hs : 2 ≤ s) (hN : 2*s ≤ N)
    (u : H (Tuple N s)) :
    let v := projectionError N s u
    let z := (freeTensor N s).starProjection v
    let c := v-z
    ((N : ℝ)-2*s+2) * ‖z‖^2 ≤ (2*(s : ℝ)-2) * ‖c‖^2 := by
  intro v z c
  have hs1 : 1 ≤ s := by omega
  have hIW : intersection N s ≤ wTensor N s := inf_le_right
  have hIF : intersection N s ≤ freeTensor N s := inf_le_left
  have hvdef : v = (wTensor N s).starProjection ((freeTensor N s).starProjection u) -
      (intersection N s).starProjection u := rfl
  have hvW : v ∈ wTensor N s := by
    rw [hvdef]
    exact Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
      (hIW (Submodule.starProjection_apply_mem _ _))
  have hIv : (intersection N s).starProjection v = 0 := by
    have e1 := Submodule.starProjection_comp_starProjection_of_le hIW
    have e2 := Submodule.starProjection_comp_starProjection_of_le hIF
    have h1 : (intersection N s).starProjection ((wTensor N s).starProjection
        ((freeTensor N s).starProjection u)) = (intersection N s).starProjection u := by
      calc (intersection N s).starProjection ((wTensor N s).starProjection
            ((freeTensor N s).starProjection u))
          = ((intersection N s).starProjection.comp (wTensor N s).starProjection)
              ((freeTensor N s).starProjection u) := rfl
        _ = (intersection N s).starProjection ((freeTensor N s).starProjection u) := by rw [e1]
        _ = ((intersection N s).starProjection.comp (freeTensor N s).starProjection) u := rfl
        _ = (intersection N s).starProjection u := by rw [e2]
    have h2 : (intersection N s).starProjection ((intersection N s).starProjection u) =
        (intersection N s).starProjection u :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    rw [hvdef, map_sub, h1, h2, sub_self]
  have hzF : z ∈ freeTensor N s := Submodule.starProjection_apply_mem _ _
  have hcF : c ∈ (freeTensor N s)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hIz : (intersection N s).starProjection z = 0 := by
    have e2 := Submodule.starProjection_comp_starProjection_of_le hIF
    calc (intersection N s).starProjection z
        = ((intersection N s).starProjection.comp (freeTensor N s).starProjection) v := rfl
      _ = (intersection N s).starProjection v := by rw [e2]
      _ = 0 := hIv
  have hz0 : ∀ y : Tuple N s, ¬ Function.Injective y → z y = 0 := c412_F_zero z hzF
  have hc0 : ∀ y : Tuple N s, Function.Injective y → c y = 0 := c412_Fperp_zero c hcF
  set z' : H (InjectiveTuple N s) := WithLp.toLp 2 (fun y : InjectiveTuple N s => z y.val)
    with hz'
  -- the norms of `z` and `z'` agree
  have hnz : ‖z'‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro x hx
      have hni : ¬ Function.Injective x := fun h => hx ⟨⟨x, h⟩, rfl⟩
      simp [hz0 x hni]
    · intro y
      simp [hz']
  -- `z'` is orthogonal to the kernel of the deletion map
  have hperp : ∀ w : H (InjectiveTuple N s), deletion N s w = 0 → inner ℂ w z' = 0 := by
    intro w hw
    have hmem : injectiveEmbedding N s w ∈ intersection N s := by
      rw [← claim_4_8 N s hs1]
      exact Submodule.mem_map_of_mem (show w ∈ (deletion N s).toLinearMap.ker from hw)
    have hzperp : z ∈ (intersection N s)ᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff _).mp hIz
    have h0 := Submodule.inner_right_of_mem_orthogonal hmem hzperp
    rw [← h0]
    have hι : ∀ x : Tuple N s, injectiveEmbedding N s w x =
        ∑ y : InjectiveTuple N s, (if x = y.val then (1 : ℂ) else 0) * w y := by
      intro x
      exact c412_mat_apply _ w x
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, hz', WithLp.ofLp_toLp]
    have e : ∀ x : Tuple N s, z x * star (injectiveEmbedding N s w x) =
        ∑ y : InjectiveTuple N s, if x = y.val then z y.val * star (w y) else 0 := by
      intro x
      rw [hι, star_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      split_ifs with h
      · subst h
        simp
      · simp
    simp_rw [e]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_ite_eq']
    simp
  have hgap := c412_gap N s hs1 hN z' hperp
  -- the deletion map in terms of the collision component `c`
  have hDz : ∀ t : Deleted N s, deletion N s z' t =
      -∑ a ∈ Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext t.1 t.2.val a)),
        c (c412_ext t.1 t.2.val a) := by
    intro t
    rw [hz', c412_D_apply z hz0 t]
    have hW := c412_W_sum v hvW t.1 (c412_ext t.1 t.2.val 0)
    simp_rw [← c412_ext_update] at hW
    have hv : ∀ x : Tuple N s, v x = z x + c x := by
      intro x
      simp [c]
    simp_rw [hv, Finset.sum_add_distrib] at hW
    have hcs : ∑ a : ZMod N, c (c412_ext t.1 t.2.val a) =
        ∑ a : ZMod N, if ¬ Function.Injective (c412_ext t.1 t.2.val a) then
          c (c412_ext t.1 t.2.val a) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : Function.Injective (c412_ext t.1 t.2.val a)
      · rw [if_neg (not_not.mpr h)]
        exact hc0 _ h
      · rw [if_pos h]
    rw [Finset.sum_filter]
    linear_combination hW - hcs
  -- Cauchy–Schwarz and double counting
  have hcard : ∀ t : Deleted N s,
      ((Finset.univ.filter (fun a : ZMod N =>
        ¬ Function.Injective (c412_ext t.1 t.2.val a))).card : ℝ) ≤ (s : ℝ) - 1 := by
    intro t
    have h := c412_card_bad t.1 t.2.val t.2.2
    have : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub hs1]
      simp
    rw [← this]
    exact_mod_cast h
  have hCS : ∀ t : Deleted N s, ‖deletion N s z' t‖ ^ 2 ≤ ((s : ℝ) - 1) *
      ∑ a ∈ Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext t.1 t.2.val a)),
        ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 := by
    intro t
    rw [hDz t, norm_neg]
    set T := Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext t.1 t.2.val a))
    calc ‖∑ a ∈ T, c (c412_ext t.1 t.2.val a)‖ ^ 2
        ≤ (∑ a ∈ T, ‖c (c412_ext t.1 t.2.val a)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (T.card : ℝ) * ∑ a ∈ T, ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ ((s : ℝ) - 1) * ∑ a ∈ T, ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hcard t) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hDC : ∑ t : Deleted N s, ∑ a ∈ Finset.univ.filter (fun a : ZMod N =>
        ¬ Function.Injective (c412_ext t.1 t.2.val a)), ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 ≤
      2 * ‖c‖ ^ 2 := by
    let g : Deleted N s × ZMod N → Tuple N s := fun p => c412_ext p.1.1 p.1.2.val p.2
    let P := Finset.univ.filter (fun p : Deleted N s × ZMod N => ¬ Function.Injective (g p))
    have e1 : ∑ t : Deleted N s, ∑ a ∈ Finset.univ.filter (fun a : ZMod N =>
        ¬ Function.Injective (c412_ext t.1 t.2.val a)), ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 =
        ∑ p ∈ P, ‖c (g p)‖ ^ 2 := by
      conv_rhs => rw [Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_filter]
    have e2 : ∑ p ∈ P, ‖c (g p)‖ ^ 2 =
        ∑ x ∈ P.image g, (P.filter (fun p => g p = x)).card • ‖c x‖ ^ 2 :=
      Finset.sum_comp (fun x => ‖c x‖ ^ 2) g
    rw [e1, e2, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    calc ∑ x ∈ P.image g, (P.filter (fun p => g p = x)).card • ‖c x‖ ^ 2
        ≤ ∑ x ∈ P.image g, 2 * ‖c x‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro x _
          rw [nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hf : (P.filter (fun p => g p = x)).card ≤ 2 := c412_fiber x
          exact_mod_cast hf
      _ ≤ ∑ x : Tuple N s, 2 * ‖c x‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => by positivity)
  have hD2 : ‖deletion N s z'‖ ^ 2 ≤ (2 * (s : ℝ) - 2) * ‖c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ t : Deleted N s, ‖deletion N s z' t‖ ^ 2
        ≤ ∑ t : Deleted N s, ((s : ℝ) - 1) * ∑ a ∈ Finset.univ.filter (fun a : ZMod N =>
            ¬ Function.Injective (c412_ext t.1 t.2.val a)), ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 :=
          Finset.sum_le_sum (fun t _ => hCS t)
      _ = ((s : ℝ) - 1) * ∑ t : Deleted N s, ∑ a ∈ Finset.univ.filter (fun a : ZMod N =>
            ¬ Function.Injective (c412_ext t.1 t.2.val a)), ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ((s : ℝ) - 1) * (2 * ‖c‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left hDC
          have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
          linarith
      _ = (2 * (s : ℝ) - 2) * ‖c‖ ^ 2 := by ring
  rw [← hnz]
  linarith
