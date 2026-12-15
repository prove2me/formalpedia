-- Prove2me | solution 1 for PairwiseRealize.eq_A_1_A_3_accepted_law
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:35:47.686214+00:00
-- url     : https://prove2.me/submissions/ed00a47a-9ab1-4b2d-912b-5ec0717d4ad1

import Mathlib
import Definitions.hex_16.hex_16.Def_PairwiseRealize_Model
import Definitions.hex_79.hex_95.Def_PairwiseRealize_Bundles

open scoped Matrix.Norms.L2Operator
open PairwiseRealize

/-! ### Part 1: translation symmetry -/

def PRxor {n : ℕ} {A B : Finset (Fin n)} (d : Row n) (c : BundleData n A B) : BundleData n A B :=
  ⟨fun i => xor (c.u i) (d i), fun i => xor (c.v i) (d i), fun i => xor (c.w i) (d i),
   fun i => xor (c.z i) (d i), fun i => xor (c.o i) (d i)⟩

lemma PR_glue_xor {n : ℕ} {A B : Finset (Fin n)} (a : A → Bool) (b : B → Bool)
    (o : {i : Fin n // i ∉ A ∪ B} → Bool) (d : Row n) :
    glue (fun i => xor (a i) (d i)) (fun i => xor (b i) (d i)) (fun i => xor (o i) (d i))
      = fun i => xor (glue a b o i) (d i) := by
  funext i; unfold glue; split_ifs <;> rfl

lemma PR_endpoint_xor {n : ℕ} {A B : Finset (Fin n)} (d : Row n) (c : BundleData n A B)
    (k : Fin 4) : endpoint (PRxor d c) k = fun i => xor (endpoint c k i) (d i) := by
  fin_cases k <;> exact PR_glue_xor _ _ _ d

lemma PRxor_invol {n : ℕ} {A B : Finset (Fin n)} (d : Row n) (c : BundleData n A B) :
    PRxor d (PRxor d c) = c := by
  ext i <;> simp [PRxor]

lemma PRxor_raw {n : ℕ} {A B : Finset (Fin n)} (d : Row n) (c : BundleData n A B)
    (h : c ∈ rawBundles n A B) : PRxor d c ∈ rawBundles n A B := by
  simp only [rawBundles, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  refine ⟨fun e => h.1 ?_, fun e => h.2 ?_⟩
  · funext i
    have := congrFun e i
    simpa [PRxor] using this
  · funext i
    have := congrFun e i
    simpa [PRxor] using this

lemma PR_fiber_le {n : ℕ} (A B : Finset (Fin n)) (k : Fin 4) (x x' : Row n) :
    ((rawBundles n A B).filter fun c => endpoint c k = x).card ≤
      ((rawBundles n A B).filter fun c => endpoint c k = x').card := by
  apply Finset.card_le_card_of_injOn (PRxor (fun i => xor (x i) (x' i)))
  · intro c hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc ⊢
    refine ⟨PRxor_raw _ c hc.1, ?_⟩
    rw [PR_endpoint_xor, hc.2]
    funext i; simp
  · intro c _ c' _ h
    have := congrArg (PRxor (fun i => xor (x i) (x' i))) h
    simpa [PRxor_invol] using this

lemma PR_part1 (n : ℕ) (A B : Finset (Fin n)) (k : Fin 4) (x : Row n) :
    ((rawBundles n A B).filter fun c => endpoint c k = x).card * 2 ^ n =
      (rawBundles n A B).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := fun c : BundleData n A B => endpoint c k)
    (s := rawBundles n A B) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [h]
  have : ∀ y ∈ (Finset.univ : Finset (Row n)),
      ((rawBundles n A B).filter fun c => endpoint c k = y).card =
      ((rawBundles n A B).filter fun c => endpoint c k = x).card :=
    fun y _ => le_antisymm (PR_fiber_le A B k y x) (PR_fiber_le A B k x y)
  rw [Finset.sum_congr rfl this]
  simp [mul_comm]

/-! ### Walsh orthogonality -/

lemma PR_sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn, bv]
lemma PR_sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> simp [sgn, bv]

lemma PR_vvec_sq (n : ℕ) (x : Row n) (f : Feat n) : vvec n x f * vvec n x f = 1 := by
  rcases f with _ | i | p
  · simp [vvec]
  · simp [vvec, PR_sgn_sq]
  · simp only [vvec]
    rw [mul_mul_mul_comm, PR_sgn_sq, PR_sgn_sq]; rfl

def PReps {n : ℕ} (i : Fin n) : Feat n → ℤ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl j) => if j = i then -1 else 1
  | Sum.inr (Sum.inr p) => if p.1.1 = i ∨ p.1.2 = i then -1 else 1

def PRflip {n : ℕ} (i : Fin n) (x : Row n) : Row n := Function.update x i (!x i)

lemma PRflip_invol {n : ℕ} (i : Fin n) : Function.Involutive (PRflip (n := n) i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst h; simp [PRflip]
  · simp [PRflip, Function.update_of_ne h]

lemma PR_sgn_flip {n : ℕ} (i j : Fin n) (x : Row n) :
    sgn (PRflip i x j) = (if j = i then -1 else 1) * sgn (x j) := by
  by_cases h : j = i
  · subst h; simp [PRflip, PR_sgn_not]
  · simp [PRflip, Function.update_of_ne h, h]

lemma PR_vvec_flip {n : ℕ} (i : Fin n) (x : Row n) (f : Feat n) :
    vvec n (PRflip i x) f = PReps i f * vvec n x f := by
  rcases f with _ | j | ⟨⟨a, b⟩, hab⟩
  · simp [vvec, PReps]
  · simp only [vvec, PReps, PR_sgn_flip]
  · simp only [vvec, PReps, PR_sgn_flip]
    have hab' : a ≠ b := ne_of_lt hab
    by_cases h1 : a = i
    · have h2 : ¬ b = i := fun h => hab' (h1.trans h.symm)
      simp [h1, h2]
    · by_cases h2 : b = i
      · simp [h1, h2]
      · simp [h1, h2]

lemma PR_sep (n : ℕ) (f f' : Feat n) (h : f ≠ f') : ∃ i, PReps i f * PReps i f' = -1 := by
  rcases f with u | j | ⟨⟨a, b⟩, hab⟩
  · rcases f' with u' | j' | ⟨⟨a', b'⟩, hab'⟩
    · exact absurd rfl h
    · exact ⟨j', by simp [PReps]⟩
    · exact ⟨a', by simp [PReps]⟩
  · rcases f' with u' | j' | ⟨⟨a', b'⟩, hab'⟩
    · exact ⟨j, by simp [PReps]⟩
    · have hne : j ≠ j' := fun e => h (by rw [e])
      exact ⟨j, by simp [PReps, hne.symm]⟩
    · have hab2 : a'.val < b'.val := hab'
      by_cases hj : j = a'
      · refine ⟨b', ?_⟩
        have : ¬ j = b' := by rw [hj, Fin.ext_iff]; omega
        simp [PReps, this]
      · refine ⟨a', ?_⟩
        simp [PReps, hj]
  · rcases f' with u' | j' | ⟨⟨a', b'⟩, hab'⟩
    · exact ⟨a, by simp [PReps]⟩
    · have hab2 : a.val < b.val := hab
      by_cases hj : j' = a
      · refine ⟨b, ?_⟩
        have : ¬ j' = b := by rw [hj, Fin.ext_iff]; omega
        simp [PReps, this]
      · refine ⟨a, ?_⟩
        simp [PReps, hj]
    · have hab2 : a.val < b.val := hab
      have hab2' : a'.val < b'.val := hab'
      have hne : ¬ (a = a' ∧ b = b') := by
        rintro ⟨rfl, rfl⟩; exact h rfl
      by_cases h1 : a = a'
      · refine ⟨b, ?_⟩
        have e1 : ¬ a' = b := by rw [← h1, Fin.ext_iff]; omega
        have e2 : ¬ b' = b := fun e => hne ⟨h1, e.symm⟩
        simp [PReps, e1, e2]
      · by_cases h2 : a = b'
        · refine ⟨b, ?_⟩
          have e1 : ¬ a' = b := by rw [Fin.ext_iff]; rw [Fin.ext_iff] at h2; omega
          have e2 : ¬ b' = b := by rw [Fin.ext_iff]; rw [Fin.ext_iff] at h2; omega
          simp [PReps, e1, e2]
        · refine ⟨a, ?_⟩
          have e1 : ¬ a' = a := fun e => h1 e.symm
          have e2 : ¬ b' = a := fun e => h2 e.symm
          simp [PReps, e1, e2]

lemma PR_orthZ (n : ℕ) (f f' : Feat n) :
    ∑ x : Row n, vvec n x f * vvec n x f' = if f = f' then (2 : ℤ) ^ n else 0 := by
  split_ifs with h
  · subst h
    simp [PR_vvec_sq]
  · obtain ⟨i, hi⟩ := PR_sep n f f' h
    have h1 : ∑ x : Row n, vvec n (PRflip i x) f * vvec n (PRflip i x) f' =
        ∑ x : Row n, vvec n x f * vvec n x f' :=
      Fintype.sum_bijective (PRflip i) (PRflip_invol i).bijective _ _ (fun x => rfl)
    have h2 : ∑ x : Row n, vvec n (PRflip i x) f * vvec n (PRflip i x) f' =
        - ∑ x : Row n, vvec n x f * vvec n x f' := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [PR_vvec_flip, PR_vvec_flip, mul_mul_mul_comm, hi]; ring
    linarith

lemma PR_orth (n : ℕ) (f f' : Feat n) :
    ∑ x : Row n, vR n x f * vR n x f' = if f = f' then (2 : ℝ) ^ n else 0 := by
  have := congrArg (fun z : ℤ => (z : ℝ)) (PR_orthZ n f f')
  simp only [Int.cast_sum, Int.cast_mul] at this
  rw [show (∑ x : Row n, vR n x f * vR n x f') = ∑ x : Row n, (vvec n x f : ℝ) * (vvec n x f' : ℝ)
    from rfl, this]
  split_ifs <;> simp

lemma PR_parseval (n : ℕ) (z : Feat n → ℝ) :
    ∑ x : Row n, (vR n x ⬝ᵥ z) ^ 2 = (2 : ℝ) ^ n * (z ⬝ᵥ z) := by
  calc ∑ x : Row n, (vR n x ⬝ᵥ z) ^ 2
      = ∑ x : Row n, ∑ f, ∑ f', (z f * z f') * (vR n x f * vR n x f') := by
        apply Finset.sum_congr rfl; intro x _
        rw [pow_two, dotProduct, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro f _
        apply Finset.sum_congr rfl; intro f' _
        ring
    _ = ∑ f, ∑ f', ∑ x : Row n, (z f * z f') * (vR n x f * vR n x f') := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro f _
        rw [Finset.sum_comm]
    _ = ∑ f, ∑ f', (z f * z f') * (if f = f' then (2 : ℝ) ^ n else 0) := by
        apply Finset.sum_congr rfl; intro f _
        apply Finset.sum_congr rfl; intro f' _
        rw [← Finset.mul_sum, PR_orth]
    _ = (2 : ℝ) ^ n * (z ⬝ᵥ z) := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, dotProduct,
          Finset.mul_sum]
        apply Finset.sum_congr rfl; intro f _; ring

lemma PR_quad (n : ℕ) (v z : Feat n → ℝ) :
    z ⬝ᵥ (Matrix.vecMulVec v v).mulVec z = (v ⬝ᵥ z) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, pow_two, Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma PR_card_feat (n : ℕ) : Fintype.card (Feat n) = 1 + n + n.choose 2 := by
  have h : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
    rw [Fintype.card_subtype]
    have := Fintype.card_product_filter_lt (α := Fin n)
    simpa using this
  simp [Fintype.card_sum, h, add_assoc]

open scoped RealInnerProductSpace in
lemma PR_norm_rank1 (n : ℕ) (x : Row n) :
    ‖Matrix.vecMulVec (vR n x) (vR n x)‖ ≤ ((1 + n + n.choose 2 : ℕ) : ℝ) := by
  have hv2 : ‖vE n x‖ ^ 2 = ((1 + n + n.choose 2 : ℕ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, ← PR_card_feat]
    have : ∀ f ∈ (Finset.univ : Finset (Feat n)), ‖(vE n x).ofLp f‖ ^ 2 = 1 := by
      intro f _
      have h := PR_vvec_sq n x f
      have h' : (vvec n x f : ℝ) * (vvec n x f : ℝ) = 1 := by exact_mod_cast h
      simp only [vE, vR, Real.norm_eq_abs, sq_abs]
      rw [pow_two]; exact h'
    rw [Finset.sum_congr rfl this]; simp
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have happ : (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Feat n) (n := Feat n)).trans
      LinearMap.toContinuousLinearMap) (Matrix.vecMulVec (vR n x) (vR n x))) w
      = (⟪vE n x, w⟫) • vE n x := by
    apply WithLp.ofLp_injective 2
    funext t
    show (Matrix.vecMulVec (vR n x) (vR n x)).mulVec w.ofLp t = _
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, PiLp.inner_apply, vE, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    simp; ring
  rw [happ, norm_smul, Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (vE n x) w
  calc |⟪vE n x, w⟫| * ‖vE n x‖ ≤ (‖vE n x‖ * ‖w‖) * ‖vE n x‖ :=
        mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
    _ = ‖vE n x‖ ^ 2 * ‖w‖ := by ring
    _ = _ := by rw [hv2]

theorem solution (n : ℕ) :
    (∀ (A B : Finset (Fin n)), Disjoint A B → A.Nonempty → B.Nonempty →
      ∀ (k : Fin 4) (x : Row n),
        ((rawBundles n A B).filter fun c => endpoint c k = x).card * 2 ^ n =
          (rawBundles n A B).card) ∧
    ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (a : ℕ), a ≤ 4 → ∀ E : Ω → Fin a → Row n,
      (∀ (k : Fin a) (x : Row n),
        (Finset.univ.filter fun ω => E ω k = x).card * 2 ^ n = Fintype.card Ω) →
      ∀ D : Finset (Row n), 4096 * D.card ≤ 2 ^ n →
        let acc : Finset Ω := Finset.univ.filter fun ω => ∀ k, E ω k ∉ D
        (1023 / 1024 : ℝ) ≤ (acc.card : ℝ) / Fintype.card Ω ∧
        (∀ (k : Fin a) (x : Row n),
          ((acc.filter fun ω => E ω k = x).card : ℝ) / acc.card ≤
            1 / (1023 / 1024 * (2 : ℝ) ^ n)) ∧
        1 / (1023 / 1024 * (2 : ℝ) ^ n) < 2 / (2 : ℝ) ^ n ∧
        (((a : ℝ) / (1023 / 1024)) • (1 : Matrix (Feat n) (Feat n) ℝ) -
          ((acc.card : ℝ)⁻¹ • ∑ ω ∈ acc, Xmat n (E ω))).PosSemidef ∧
        ∀ ω, ‖Xmat n (E ω)‖ ≤ 4 * ((1 + n + n.choose 2 : ℕ) : ℝ) := by
  refine ⟨fun A B _ _ _ k x => PR_part1 n A B k x, ?_⟩
  intro Ω _ _ a ha4 E hunif D hD acc
  classical
  have hP : 0 < 2 ^ n := by positivity
  have hPr : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set M := Fintype.card Ω with hMdef
  have hM : 0 < M := Fintype.card_pos
  set bad : Finset Ω := Finset.univ.filter fun ω => ∃ k, E ω k ∈ D with hbaddef
  have hbad : bad = Finset.univ.filter (fun ω => ¬ ∀ k, E ω k ∉ D) := by
    ext ω; simp [hbaddef]
  have hsum : acc.card + bad.card = M := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω))
      (p := fun ω => ∀ k, E ω k ∉ D)
    simp only [Finset.card_univ] at this
    rw [hbad]; exact this
  have hbadcard : bad.card * 2 ^ n ≤ a * D.card * M := by
    have hsub : bad ⊆ (Finset.univ : Finset (Fin a)).biUnion (fun k => D.biUnion fun x =>
        Finset.univ.filter fun ω => E ω k = x) := by
      intro ω hω
      simp only [hbaddef, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      obtain ⟨k, hk⟩ := hω
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨k, E ω k, hk, rfl⟩
    have h1 : bad.card ≤ ∑ k : Fin a, ∑ x ∈ D, (Finset.univ.filter fun ω => E ω k = x).card :=
      calc bad.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ k : Fin a, (D.biUnion fun x => Finset.univ.filter fun ω => E ω k = x).card :=
            Finset.card_biUnion_le
        _ ≤ _ := Finset.sum_le_sum fun k _ => Finset.card_biUnion_le
    calc bad.card * 2 ^ n
        ≤ (∑ k : Fin a, ∑ x ∈ D, (Finset.univ.filter fun ω => E ω k = x).card) * 2 ^ n :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ k : Fin a, ∑ x ∈ D, M := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _
          exact hunif k x
      _ = a * D.card * M := by simp [mul_assoc]
  have h1024 : 1024 * bad.card ≤ M := by
    refine Nat.le_of_mul_le_mul_right (c := 2 ^ n) ?_ hP
    calc 1024 * bad.card * 2 ^ n = 1024 * (bad.card * 2 ^ n) := by ring
      _ ≤ 1024 * (a * D.card * M) := Nat.mul_le_mul_left _ hbadcard
      _ ≤ 1024 * (4 * D.card * M) := by gcongr
      _ = (4096 * D.card) * M := by ring
      _ ≤ 2 ^ n * M := Nat.mul_le_mul_right _ hD
      _ = M * 2 ^ n := by ring
  have haccN : 1023 * M ≤ 1024 * acc.card := by omega
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have haccR : (1023 / 1024 : ℝ) * M ≤ acc.card := by
    have := (Nat.cast_le (α := ℝ)).mpr haccN
    push_cast at this; linarith
  have haccpos : (0 : ℝ) < acc.card := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hMr]; exact haccR
  · intro k x
    rw [div_le_div_iff₀ haccpos (by positivity)]
    have hle : (acc.filter fun ω => E ω k = x).card ≤
        (Finset.univ.filter fun ω => E ω k = x).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hu := hunif k x
    have h2 : (((acc.filter fun ω => E ω k = x).card : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ M := by
      have := Nat.mul_le_mul_right (2 ^ n) hle
      rw [hu] at this
      exact_mod_cast this
    have e : (((acc.filter fun ω => E ω k = x).card : ℕ) : ℝ) * (1023 / 1024 * (2 : ℝ) ^ n) =
        1023 / 1024 * ((((acc.filter fun ω => E ω k = x).card : ℕ) : ℝ) * (2 : ℝ) ^ n) := by ring
    rw [e]; linarith
  · rw [div_lt_div_iff₀ (by positivity) hPr]
    linarith
  · have hk : ∀ (z : Feat n → ℝ) (k : Fin a),
        ∑ ω, (vR n (E ω k) ⬝ᵥ z) ^ 2 = M * (z ⬝ᵥ z) := by
      intro z k
      have h1 : ∑ ω, (vR n (E ω k) ⬝ᵥ z) ^ 2 =
          ∑ x : Row n, ((Finset.univ.filter fun ω => E ω k = x).card : ℝ) * (vR n x ⬝ᵥ z) ^ 2 := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset Ω) (fun ω => E ω k)]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_congr rfl (fun ω hω => by rw [(Finset.mem_filter.mp hω).2] :
          ∀ ω ∈ Finset.univ.filter (fun ω => E ω k = x),
            (vR n (E ω k) ⬝ᵥ z) ^ 2 = (vR n x ⬝ᵥ z) ^ 2)]
        simp
      have h2 : ∀ x : Row n, ((Finset.univ.filter fun ω => E ω k = x).card : ℝ) = M / 2 ^ n := by
        intro x
        rw [eq_div_iff hPr.ne']
        exact_mod_cast hunif k x
      rw [h1, Finset.sum_congr rfl (fun x _ => by rw [h2 x]), ← Finset.mul_sum, PR_parseval]
      field_simp
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      intro i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, Xmat,
        Matrix.vecMulVec_apply, star_trivial, smul_eq_mul]
      congr 1
      · by_cases h : i = j
        · simp [h]
        · have h' : ¬ j = i := fun e => h e.symm
          simp [h, h']
      · congr 1
        apply Finset.sum_congr rfl; intro ω _
        apply Finset.sum_congr rfl; intro k _
        ring
    · intro z
      rw [star_trivial]
      have hexp : z ⬝ᵥ ((((a : ℝ) / (1023 / 1024)) • (1 : Matrix (Feat n) (Feat n) ℝ) -
          ((acc.card : ℝ)⁻¹ • ∑ ω ∈ acc, Xmat n (E ω))).mulVec z) =
          (a : ℝ) / (1023 / 1024) * (z ⬝ᵥ z) -
            (acc.card : ℝ)⁻¹ * ∑ ω ∈ acc, ∑ k, (vR n (E ω k) ⬝ᵥ z) ^ 2 := by
        simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum, Xmat, PR_quad, smul_eq_mul]
      rw [hexp]
      have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hle : ∑ ω ∈ acc, ∑ k, (vR n (E ω k) ⬝ᵥ z) ^ 2 ≤ a * (M * (z ⬝ᵥ z)) := by
        calc ∑ ω ∈ acc, ∑ k, (vR n (E ω k) ⬝ᵥ z) ^ 2
            ≤ ∑ ω, ∑ k, (vR n (E ω k) ⬝ᵥ z) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ∑ k, ∑ ω, (vR n (E ω k) ⬝ᵥ z) ^ 2 := Finset.sum_comm
          _ = ∑ k : Fin a, (M : ℝ) * (z ⬝ᵥ z) := Finset.sum_congr rfl fun k _ => hk z k
          _ = a * (M * (z ⬝ᵥ z)) := by simp
      rw [sub_nonneg, inv_mul_le_iff₀ haccpos]
      have h3 : (M : ℝ) ≤ acc.card / (1023 / 1024) := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      have h4 : 0 ≤ (a : ℝ) * (z ⬝ᵥ z) := mul_nonneg (Nat.cast_nonneg _) hzz
      have h5 : (a : ℝ) * (M * (z ⬝ᵥ z)) ≤ acc.card * ((a : ℝ) / (1023 / 1024) * (z ⬝ᵥ z)) := by
        calc (a : ℝ) * (M * (z ⬝ᵥ z)) = M * (a * (z ⬝ᵥ z)) := by ring
          _ ≤ acc.card / (1023 / 1024) * (a * (z ⬝ᵥ z)) := mul_le_mul_of_nonneg_right h3 h4
          _ = _ := by ring
      linarith
  · intro ω
    unfold Xmat
    calc ‖∑ k, Matrix.vecMulVec (vR n (E ω k)) (vR n (E ω k))‖
        ≤ ∑ k, ‖Matrix.vecMulVec (vR n (E ω k)) (vR n (E ω k))‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin a, ((1 + n + n.choose 2 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun k _ => PR_norm_rank1 n _
      _ = a * ((1 + n + n.choose 2 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 4 * ((1 + n + n.choose 2 : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact_mod_cast ha4
