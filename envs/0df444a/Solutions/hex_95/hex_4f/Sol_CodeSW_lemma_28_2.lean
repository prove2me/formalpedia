-- Prove2me | solution 2 for CodeSW.lemma_28
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:53:14.032158+00:00
-- url     : https://prove2.me/submissions/ec3ed81f-7769-4bf0-b2a9-8d2adf6427b3

import Definitions.hex_81.hex_bb.Def_CodeSW_fk

section
open Matrix

namespace CodeSW.Dev.L28
open CodeSW

lemma sub_sat_iff {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c))
    (x : Fin n → ZMod 2) : A ⊆ satChecks h x ↔ x ∈ kerA h A := by
  unfold satChecks kerA
  rw [LinearMap.mem_ker]
  constructor
  · intro H
    funext e
    have := H e.2
    simpa [Matrix.mulVec, dotProduct] using this
  · intro H e he
    have := congrFun H ⟨e, he⟩
    simpa [Matrix.mulVec, dotProduct] using this

open Classical in
lemma card_ker {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c)) :
    ((Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ kerA h A).card : ℝ) = 2 ^ kDim h A := by
  have h1 : (Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ kerA h A).card
      = Fintype.card (kerA h A) := by
    rw [Fintype.card_subtype]
  have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := kerA h A)
  rw [ZMod.card] at h2
  rw [h1]
  unfold kDim
  exact_mod_cast h2

lemma isSA_of {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (K : Matrix Ω Ω ℝ)
    (H : ∀ u v, μ u * K u v = μ v * K v u) : IsSelfAdjointMu μ K := by
  intro f g
  unfold innerMu
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have := H v u
  calc f v * (K v u * g u) * μ v = f v * g u * (μ v * K v u) := by ring
    _ = f v * g u * (μ u * K u v) := by rw [this]
    _ = _ := by ring

lemma opNorm_le_one {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ u, 0 ≤ μ u)
    (K : Matrix Ω Ω ℝ) (hsa : IsSelfAdjointMu μ K) (hid : K * K = K) (f : Ω → ℝ) :
    normMu μ (K *ᵥ f) ≤ normMu μ f := by
  unfold normMu
  apply Real.sqrt_le_sqrt
  have key : innerMu μ f (K *ᵥ f) = innerMu μ (K *ᵥ f) (K *ᵥ f) := by
    have := hsa f (K *ᵥ f)
    rw [Matrix.mulVec_mulVec, hid] at this
    exact this
  have hnn : 0 ≤ innerMu μ (f - K *ᵥ f) (f - K *ᵥ f) := by
    unfold innerMu
    exact Finset.sum_nonneg fun u _ => by
      have := hμ u
      have := mul_self_nonneg ((f - K *ᵥ f) u)
      positivity
  have e : innerMu μ (f - K *ᵥ f) (f - K *ᵥ f) =
      innerMu μ f f - 2 * innerMu μ f (K *ᵥ f) + innerMu μ (K *ᵥ f) (K *ᵥ f) := by
    unfold innerMu
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Pi.sub_apply]; ring
  rw [e, key] at hnn
  linarith

lemma opNorm_eq_one {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ u, 0 ≤ μ u)
    (hsum : ∑ u, μ u = 1)
    (K : Matrix Ω Ω ℝ) (hsa : IsSelfAdjointMu μ K) (hid : K * K = K)
    (h1 : K *ᵥ (fun _ => 1) = fun _ => 1) : opNormMu μ K = 1 := by
  have n1 : normMu μ (fun _ => (1:ℝ)) = 1 := by
    unfold normMu innerMu; simp [hsum]
  have n0 : normMu μ (0 : Ω → ℝ) ≤ 1 := by
    unfold normMu innerMu; simp
  have : Nonempty {f : Ω → ℝ // normMu μ f ≤ 1} := ⟨⟨0, n0⟩⟩
  have bdd : BddAbove (Set.range fun f : {f : Ω → ℝ // normMu μ f ≤ 1} => normMu μ (K *ᵥ f.1)) :=
    ⟨1, by
      rintro _ ⟨f, rfl⟩
      exact (opNorm_le_one μ hμ K hsa hid f.1).trans f.2⟩
  unfold opNormMu
  apply le_antisymm
  · exact ciSup_le fun f => (opNorm_le_one μ hμ K hsa hid f.1).trans f.2
  · have := le_ciSup bdd ⟨(fun _ => (1:ℝ)), n1.le⟩
    simpa [h1, n1] using this


lemma fkWeight_nonneg {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (u : (Fin n → ZMod 2) × Finset (Fin c)) : 0 ≤ fkWeight h p u := by
  unfold fkWeight
  have : 0 < p / (1 - p) := div_pos hp0 (by linarith)
  positivity

lemma Z_pos {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) : 0 < ∑ v : (Fin n → ZMod 2) × Finset (Fin c), fkWeight h p v := by
  have h1 : fkWeight h p (0, ∅) = 1 := by simp [fkWeight]
  have := Finset.single_le_sum (f := fun v : (Fin n → ZMod 2) × Finset (Fin c) => fkWeight h p v)
    (fun v _ => fkWeight_nonneg h p hp0 hp1 v) (Finset.mem_univ (0, ∅))
  simp only [h1] at this
  linarith

lemma fk_nonneg {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (u : (Fin n → ZMod 2) × Finset (Fin c)) : 0 ≤ fk h p u := by
  unfold fk
  exact div_nonneg (fkWeight_nonneg h p hp0 hp1 u) (Z_pos h p hp0 hp1).le

lemma fk_sum {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) : ∑ u, fk h p u = 1 := by
  unfold fk
  rw [← Finset.sum_div]
  exact div_self (Z_pos h p hp0 hp1).ne'

lemma resample_mulVec {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (e : Fin c)
    (f : (Fin n → ZMod 2) × Finset (Fin c) → ℝ) (u : (Fin n → ZMod 2) × Finset (Fin c)) :
    (resample h p e *ᵥ f) u =
      if e ∈ satChecks h u.1 then
        p * f (u.1, insert e u.2) + (1 - p) * f (u.1, u.2.erase e) else f u := by
  classical
  obtain ⟨x, A⟩ := u
  simp only [Matrix.mulVec, dotProduct, resample, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases he : e ∈ satChecks h x
  · simp only [he, if_true]
    have hne : insert e A ≠ A.erase e := by
      intro H
      have : e ∈ insert e A := Finset.mem_insert_self _ _
      rw [H] at this; simp at this
    rw [Finset.sum_eq_single x (by intro y _ hy; simp [Ne.symm hy]) (by simp)]
    simp only [if_true]
    have : ∀ B : Finset (Fin c), (if B = insert e A then p * f (x, B)
        else if B = A.erase e then (1 - p) * f (x, B) else 0)
        = (if B = insert e A then p * f (x, B) else 0) +
          (if B = A.erase e then (1 - p) * f (x, B) else 0) := by
      intro B
      by_cases h1 : B = insert e A
      · have : B ≠ A.erase e := fun H => hne (h1 ▸ H)
        simp [h1, hne]
      · by_cases h2 : B = A.erase e
        · simp [h1, h2, hne.symm]
        · simp [h1, h2]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp [he]

lemma ins_erase {c : ℕ} (e : Fin c) (A : Finset (Fin c)) : insert e (A.erase e) = insert e A := by
  ext a; simp only [Finset.mem_insert, Finset.mem_erase]; tauto

lemma resample_idem {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (e : Fin c) :
    resample h p e * resample h p e = resample h p e := by
  classical
  rw [Matrix.ext_iff_mulVec]
  intro f
  funext u
  rw [← Matrix.mulVec_mulVec, resample_mulVec, resample_mulVec]
  by_cases he : e ∈ satChecks h u.1
  · simp only [he, if_true, resample_mulVec, Finset.insert_idem, Finset.erase_insert_eq_erase,
      ins_erase, Finset.erase_idem]
    ring
  · simp [he, resample_mulVec]

lemma resample_comm {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (e e' : Fin c) :
    resample h p e * resample h p e' = resample h p e' * resample h p e := by
  classical
  by_cases hee : e = e'
  · rw [hee]
  rw [Matrix.ext_iff_mulVec]
  intro f
  funext u
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [resample_mulVec]
  by_cases he : e ∈ satChecks h u.1 <;> by_cases he' : e' ∈ satChecks h u.1 <;>
    simp [he, he', resample_mulVec, Finset.erase_right_comm, Finset.insert_comm, hee,
      Finset.erase_insert_of_ne, Ne.symm hee, (Finset.erase_insert_of_ne (Ne.symm hee))] <;> ring


lemma mu_mul {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (u v : (Fin n → ZMod 2) × Finset (Fin c))
    (a b : ℝ) (H : fkWeight h p u * a = fkWeight h p v * b) : fk h p u * a = fk h p v * b := by
  unfold fk
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, H]

lemma resample_aux {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (e : Fin c) (x : Fin n → ZMod 2) (hx : e ∈ satChecks h x)
    (A B : Finset (Fin c)) (hA : e ∉ A) (hB : e ∈ B) :
    fkWeight h p (x, A) * resample h p e (x, A) (x, B) =
      fkWeight h p (x, B) * resample h p e (x, B) (x, A) := by
  have hne : ¬ (A = insert e B) := fun H => hA (H ▸ Finset.mem_insert_self _ _)
  have hne2 : ¬ (B = A.erase e) := fun H => by rw [H] at hB; simp at hB
  have h1p : (1 - p) ≠ 0 := by linarith
  have hp' : (1 - p) * (p / (1 - p)) = p := by
    field_simp
  by_cases hBA : B = insert e A
  · subst hBA
    have hAB : A = (insert e A).erase e := by simp [hA]
    have hcard : (insert e A).card = A.card + 1 := Finset.card_insert_of_notMem hA
    have hsub : insert e A ⊆ satChecks h x ↔ A ⊆ satChecks h x := by
      rw [Finset.insert_subset_iff]; simp [hx]
    have r1 : resample h p e (x, A) (x, insert e A) = p := by simp [resample, hx]
    have r2 : resample h p e (x, insert e A) (x, A) = 1 - p := by
      simp only [resample, if_true, hx]
      rw [if_neg hne, if_pos hAB]
    rw [r1, r2]
    simp only [fkWeight, hcard, pow_succ]
    by_cases hs : A ⊆ satChecks h x
    · simp [hs, hsub.mpr hs]
      calc (p / (1 - p)) ^ A.card * p = (p / (1 - p)) ^ A.card * ((1 - p) * (p / (1 - p))) := by rw [hp']
        _ = _ := by ring
    · simp [hs, mt hsub.mp hs]
  · have hAB : ¬ A = B.erase e := fun H => hBA (by rw [H]; simp [hB])
    have r1 : resample h p e (x, A) (x, B) = 0 := by
      simp only [resample, if_true, hx]; rw [if_neg hBA, if_neg hne2]
    have r2 : resample h p e (x, B) (x, A) = 0 := by
      simp only [resample, if_true, hx]; rw [if_neg hne, if_neg hAB]
    rw [r1, r2]; simp

lemma resample_sa {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (e : Fin c) : IsSelfAdjointMu (fk h p) (resample h p e) := by
  apply isSA_of
  rintro ⟨x, A⟩ ⟨y, B⟩
  by_cases hxy : x = y
  · subst hxy
    apply mu_mul
    by_cases hAB : A = B
    · subst hAB; rfl
    by_cases hx : e ∈ satChecks h x
    · by_cases hA : e ∈ A <;> by_cases hB : e ∈ B
      · have r1 : resample h p e (x, A) (x, B) = 0 := by
          simp only [resample, if_true, hx]
          rw [if_neg, if_neg]
          · intro H; rw [H] at hB; simp at hB
          · intro H; exact hAB (by rw [H]; simp [hA])
        have r2 : resample h p e (x, B) (x, A) = 0 := by
          simp only [resample, if_true, hx]
          rw [if_neg, if_neg]
          · intro H; rw [H] at hA; simp at hA
          · intro H; exact hAB (by rw [H]; simp [hB])
        rw [r1, r2]; simp
      · exact (resample_aux h p hp0 hp1 e x hx B A hB hA).symm
      · exact resample_aux h p hp0 hp1 e x hx A B hA hB
      · have r1 : resample h p e (x, A) (x, B) = 0 := by
          simp only [resample, if_true, hx]
          rw [if_neg, if_neg]
          · rw [Finset.erase_eq_of_notMem hA]; exact fun H => hAB H.symm
          · intro H; rw [H] at hB; simp at hB
        have r2 : resample h p e (x, B) (x, A) = 0 := by
          simp only [resample, if_true, hx]
          rw [if_neg, if_neg]
          · rw [Finset.erase_eq_of_notMem hB]; exact hAB
          · intro H; rw [H] at hA; simp at hA
        rw [r1, r2]; simp
    · simp [resample, hx, hAB, Ne.symm hAB]
  · have r1 : resample h p e (x, A) (y, B) = 0 := by simp [resample, hxy]
    have r2 : resample h p e (y, B) (x, A) = 0 := by simp [resample, Ne.symm hxy]
    rw [r1, r2]; simp


open Classical in
lemma MsM_apply {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2))
    (u v : (Fin n → ZMod 2) × Finset (Fin c)) :
    (liftMStar (c := c) (n := n) * liftM h) u v =
      ((2 : ℝ) ^ kDim h v.2)⁻¹ * (if v.2 = u.2 then 1 else 0) *
        (if v.1 ∈ kerA h v.2 then 1 else 0) := by
  simp [Matrix.mul_apply, liftMStar, liftM, eq_comm (a := u.2)]

open Classical in
lemma MMs_eq {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) :
    liftM h * liftMStar (c := c) (n := n) = 1 := by
  ext B B'
  simp only [Matrix.mul_apply, liftM, liftMStar, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single B]
  · by_cases hB : B = B'
    · subst hB
      simp only [if_true, mul_one]
      rw [← Finset.mul_sum, Finset.sum_boole, card_ker h B]
      exact inv_mul_cancel₀ (by positivity)
    · simp [hB]
  · intro A _ hA; simp [hA]
  · simp


open Classical in
lemma MsM_sa {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) :
    IsSelfAdjointMu (fk h p) (liftMStar (c := c) (n := n) * liftM h) := by
  apply isSA_of
  rintro ⟨x, A⟩ ⟨y, B⟩
  apply mu_mul
  rw [MsM_apply, MsM_apply]
  by_cases hAB : A = B
  · subst hAB
    simp only [fkWeight, sub_sat_iff]
    by_cases hx : x ∈ kerA h A <;> by_cases hy : y ∈ kerA h A <;> simp [hx, hy]
  · simp [hAB, Ne.symm hAB]

open Classical in
lemma MsM_one {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) :
    (liftMStar (c := c) (n := n) * liftM h) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  funext u
  simp only [Matrix.mulVec, dotProduct, MsM_apply, mul_one, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single u.2]
  · simp only [if_true, mul_one]
    rw [← Finset.mul_sum, Finset.sum_boole, card_ker h u.2]
    exact inv_mul_cancel₀ (by positivity)
  · intro A _ hA; simp [hA]
  · simp

lemma resample_one {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (e : Fin c) :
    resample h p e *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  funext u
  rw [resample_mulVec]
  split_ifs <;> ring

end CodeSW.Dev.L28

namespace CodeSW
open CodeSW.Dev.L28

theorem chk_lemma_28 {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) :
    (IsSelfAdjointMu (fk h p) (liftMStar (c := c) (n := n) * liftM h) ∧
      ∀ e : Fin c, IsSelfAdjointMu (fk h p) (resample h p e)) ∧
    (liftM h * liftMStar (c := c) (n := n) = 1 ∧
      (liftMStar (c := c) (n := n) * liftM h) * (liftMStar (c := c) (n := n) * liftM h) =
        liftMStar (c := c) (n := n) * liftM h) ∧
    (∀ e : Fin c, resample h p e * resample h p e = resample h p e) ∧
    (∀ e e' : Fin c, resample h p e * resample h p e' = resample h p e' * resample h p e) ∧
    (∀ e : Fin c, opNormMu (fk h p) (resample h p e) = 1) ∧
    opNormMu (fk h p) (liftMStar (c := c) (n := n) * liftM h) = 1 := by
  have hid : (liftMStar (c := c) (n := n) * liftM h) * (liftMStar (c := c) (n := n) * liftM h) =
      liftMStar (c := c) (n := n) * liftM h := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (liftM h), MMs_eq, Matrix.one_mul]
  have hμ := fk_nonneg h p hp0 hp1
  have hs := fk_sum h p hp0 hp1
  refine ⟨⟨MsM_sa h p, resample_sa h p hp0 hp1⟩, ⟨MMs_eq h, hid⟩, resample_idem h p,
    resample_comm h p, fun e => ?_, ?_⟩
  · exact opNorm_eq_one _ hμ hs _ (resample_sa h p hp0 hp1 e) (resample_idem h p e)
      (resample_one h p e)
  · exact opNorm_eq_one _ hμ hs _ (MsM_sa h p) hid (MsM_one h)

end CodeSW
end

theorem solution : type_of% @CodeSW.chk_lemma_28 := @CodeSW.chk_lemma_28
