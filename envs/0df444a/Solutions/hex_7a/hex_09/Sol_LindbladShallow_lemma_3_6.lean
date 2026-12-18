-- Prove2me | solution 1 for LindbladShallow.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:17:06.785529+00:00
-- url     : https://prove2.me/submissions/b8a0bd89-5370-48f8-ae0d-03c2443158ba

import Mathlib
import Definitions.hex_2e.hex_2d.Def_LindbladShallow_occupation

open scoped Matrix ComplexOrder

open LindbladShallow

namespace W36L

open scoped Matrix.Norms.L2Operator

section ProjAlg
variable {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] {d : ℕ}

lemma opNorm_eq' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm A = ‖A‖ := rfl

lemma projOcc_mul (F G : Finset β) :
    projOcc (σ := σ) (d := d) F * projOcc (σ := σ) (d := d) G =
      projOcc (σ := σ) (d := d) (F ∪ G) := by
  classical
  simp only [projOcc, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  by_cases hF : ∀ b ∈ F, p.2 b ≠ 0 <;> by_cases hG : ∀ b ∈ G, p.2 b ≠ 0
  · have : ∀ b ∈ F ∪ G, p.2 b ≠ 0 := by
      intro b hb
      rcases Finset.mem_union.mp hb with h | h
      · exact hF b h
      · exact hG b h
    rw [if_pos hF, if_pos hG, if_pos this, mul_one]
  · have : ¬ ∀ b ∈ F ∪ G, p.2 b ≠ 0 := fun h => hG fun b hb => h b (Finset.mem_union_right _ hb)
    rw [if_pos hF, if_neg hG, if_neg this, mul_zero]
  · have : ¬ ∀ b ∈ F ∪ G, p.2 b ≠ 0 := fun h => hF fun b hb => h b (Finset.mem_union_left _ hb)
    rw [if_neg hF, if_pos hG, if_neg this, zero_mul]
  · have : ¬ ∀ b ∈ F ∪ G, p.2 b ≠ 0 := fun h => hF fun b hb => h b (Finset.mem_union_left _ hb)
    rw [if_neg hF, if_neg hG, if_neg this, zero_mul]

lemma projOcc_comm (F G : Finset β) :
    projOcc (σ := σ) (d := d) F * projOcc (σ := σ) (d := d) G =
      projOcc (σ := σ) (d := d) G * projOcc (σ := σ) (d := d) F := by
  rw [projOcc_mul, projOcc_mul, Finset.union_comm]

lemma projOcc_idem (F : Finset β) :
    projOcc (σ := σ) (d := d) F * projOcc (σ := σ) (d := d) F = projOcc (σ := σ) (d := d) F := by
  rw [projOcc_mul, Finset.union_self]

lemma projOcc_empty : projOcc (σ := σ) (β := β) (d := d) ∅ = 1 := by
  simp [projOcc]

lemma projOcc_conjTranspose (F : Finset β) :
    (projOcc (σ := σ) (d := d) F)ᴴ = projOcc (σ := σ) (d := d) F := by
  classical
  simp only [projOcc, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  by_cases h : ∀ b ∈ F, p.2 b ≠ 0 <;> simp [h]

lemma projOcc_commute_of (U : Matrix (OccSp σ β d) (OccSp σ β d) ℂ) (G : Finset β)
    (hG : ∀ c ∈ G, ¬ Touches U c) :
    projOcc (σ := σ) (d := d) G * U = U * projOcc (σ := σ) (d := d) G := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [projOcc_empty, Matrix.one_mul, Matrix.mul_one]
  | insert c G hc ih =>
    have hc' : projOcc (σ := σ) (d := d) {c} * U = U * projOcc (σ := σ) (d := d) {c} := by
      have := hG c (Finset.mem_insert_self c G)
      simp only [Touches, not_not] at this
      exact this
    have ih' := ih (fun c' hc'' => hG c' (Finset.mem_insert_of_mem hc''))
    have hins : projOcc (σ := σ) (d := d) (insert c G) =
        projOcc (σ := σ) (d := d) {c} * projOcc (σ := σ) (d := d) G := by
      rw [projOcc_mul]; rfl
    rw [hins, Matrix.mul_assoc, ih', ← Matrix.mul_assoc, hc', Matrix.mul_assoc]

lemma projOcc_vac (F : Finset β) (hF : F.Nonempty) :
    projOcc (σ := σ) (d := d) F * (vacOcc (σ := σ) (β := β) (d := d)) = 0 := by
  classical
  obtain ⟨b, hb⟩ := hF
  ext p i
  simp only [projOcc, vacOcc, vacIso, Matrix.diagonal_mul, Matrix.of_apply, Matrix.zero_apply]
  by_cases hp : p = (i, fun _ => (0 : Fin (d + 1)))
  · have : ¬ ∀ b ∈ F, p.2 b ≠ 0 := by
      intro h
      exact h b hb (by rw [hp])
    simp [this]
  · simp [hp]

lemma vacOcc_iso : (vacOcc (σ := σ) (β := β) (d := d))ᴴ * vacOcc (σ := σ) (β := β) (d := d) = 1 := by
  classical
  ext i j
  simp only [vacOcc, vacIso, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (i, fun _ => (0 : Fin (d + 1)))]
    · simp
    · intro p _ hp
      simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro p _
      by_cases h1 : p = (i, fun _ => (0 : Fin (d + 1)))
      · have h2 : p ≠ (j, fun _ => (0 : Fin (d + 1))) := by
          rw [h1]; intro h; exact hij (Prod.ext_iff.mp h).1
        simp [h2]
      · simp [h1]

end ProjAlg

section Norms
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

lemma norm_unitary_mul (U : Matrix m m ℂ) (hU : U ∈ Matrix.unitaryGroup m ℂ) (X : Matrix m n ℂ) :
    ‖U * X‖ = ‖X‖ := by
  have h1 : (U * X)ᴴ * (U * X) = Xᴴ * X := by
    have hUU : Uᴴ * U = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp hU
      rwa [Matrix.star_eq_conjTranspose] at this
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul]
  have h2 : ‖U * X‖ * ‖U * X‖ = ‖X‖ * ‖X‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self, h1]
  have h3 := norm_nonneg (U * X)
  have h4 := norm_nonneg X
  nlinarith [sq_nonneg (‖U * X‖ - ‖X‖), sq_nonneg (‖U * X‖ + ‖X‖)]

lemma norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i => by simp

lemma norm_le_one_of_iso (E : Matrix m n ℂ) (hE : Eᴴ * E = 1) : ‖E‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self E
  rw [hE] at h
  have h1 := norm_one_le (n := n)
  have h2 := norm_nonneg E
  nlinarith

end Norms

section Vec

/-- Euclidean norm of a vector -/
noncomputable def vn {κ : Type*} [Fintype κ] (v : κ → ℂ) : ℝ := ‖(EuclideanSpace.equiv κ ℂ).symm v‖

lemma vn_nonneg {κ : Type*} [Fintype κ] (v : κ → ℂ) : 0 ≤ vn v := norm_nonneg _

lemma vn_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (A : Matrix κ μ ℂ)
    (v : μ → ℂ) : vn (A *ᵥ v) ≤ ‖A‖ * vn v :=
  Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv μ ℂ).symm v)

lemma dot_self {κ : Type*} [Fintype κ] (v : κ → ℂ) : star v ⬝ᵥ v = ((vn v ^ 2 : ℝ) : ℂ) := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Complex.conj_mul']

lemma opNorm_le_of_vn {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (M : Matrix κ μ ℂ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ y, vn (M *ᵥ y) ≤ c * vn y) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc (fun x => h (WithLp.ofLp x))

lemma vn_sq {κ : Type*} [Fintype κ] (v : κ → ℂ) : vn v ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma star_dot_conjTranspose_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] (A : Matrix κ μ ℂ)
    (x : μ → ℂ) (v : κ → ℂ) : star x ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ x) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- `X†X ⪯ r I` whenever `‖X‖² ≤ r`. -/
lemma psd_of_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m n ℂ) (r : ℝ) (hr : ‖X‖ ^ 2 ≤ r) :
    (r • (1 : Matrix n n ℂ) - Xᴴ * X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    simp
  · intro v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, ← Matrix.mulVec_mulVec, star_dot_conjTranspose_mulVec, dot_self, dot_self]
    have h1 : vn (X *ᵥ v) ≤ ‖X‖ * vn v := vn_mulVec X v
    have h2 : vn (X *ᵥ v) ^ 2 ≤ r * vn v ^ 2 := by
      have h3 := vn_nonneg (X *ᵥ v)
      have h4 := vn_nonneg v
      have h5 : vn (X *ᵥ v) ^ 2 ≤ (‖X‖ * vn v) ^ 2 := pow_le_pow_left₀ h3 h1 2
      nlinarith [sq_nonneg (vn v)]
    have : (r • ((vn v ^ 2 : ℝ) : ℂ) - ((vn (X *ᵥ v) ^ 2 : ℝ) : ℂ)) =
        (((r * vn v ^ 2 - vn (X *ᵥ v) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [this]
    exact Complex.zero_le_real.mpr (by linarith)

end Vec

section Occ12
variable {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] {d : ℕ}

lemma orderedProd_append (Us : List (Matrix (OccSp σ β d) (OccSp σ β d) ℂ))
    (V : Matrix (OccSp σ β d) (OccSp σ β d) ℂ) :
    orderedProd (Us ++ [V]) = V * orderedProd Us := by
  simp [orderedProd, List.foldl_append]

lemma aBound_append_touch (Us : List (Matrix (OccSp σ β d) (OccSp σ β d) ℂ))
    (V : Matrix (OccSp σ β d) (OccSp σ β d) ℂ) (b : β) (h : Touches V b) :
    aBound (Us ++ [V]) b = aBound Us b +
      ‖projOcc (σ := σ) (d := d) {b} * V - V * projOcc (σ := σ) (d := d) {b}‖ := by
  simp [aBound, List.map_append, List.sum_append, h, opNorm_eq']

lemma aBound_append_notouch (Us : List (Matrix (OccSp σ β d) (OccSp σ β d) ℂ))
    (V : Matrix (OccSp σ β d) (OccSp σ β d) ℂ) (b : β) (h : ¬ Touches V b) :
    aBound (Us ++ [V]) b = aBound Us b := by
  simp [aBound, List.map_append, List.sum_append, h]

lemma aBound_nonneg (Us : List (Matrix (OccSp σ β d) (OccSp σ β d) ℂ)) (b : β) :
    0 ≤ aBound Us b := by
  classical
  unfold aBound
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨U, _, rfl⟩ := hx
  split_ifs
  · exact norm_nonneg _
  · exact le_refl _

lemma aBound_nil (b : β) : aBound (σ := σ) (d := d) [] b = 0 := by
  simp [aBound]

/-- **Eq. (12)**, for every finite set of baths. -/
theorem occ12 (Us : List (Matrix (OccSp σ β d) (OccSp σ β d) ℂ))
    (hU : ∀ U ∈ Us, U ∈ Matrix.unitaryGroup (OccSp σ β d) ℂ)
    (h1 : ∀ U ∈ Us, ∀ b c, Touches U b → Touches U c → b = c) (F : Finset β) :
    ‖projOcc (σ := σ) (d := d) F * (orderedProd Us * vacOcc (σ := σ) (β := β) (d := d))‖ ≤
      ∏ b ∈ F, aBound Us b := by
  classical
  induction Us using List.reverseRecOn generalizing F with
  | nil =>
    simp only [orderedProd, List.foldl_nil, Matrix.one_mul]
    rcases F.eq_empty_or_nonempty with hF | hF
    · subst hF
      rw [projOcc_empty, Matrix.one_mul, Finset.prod_empty]
      exact norm_le_one_of_iso _ vacOcc_iso
    · rw [projOcc_vac F hF, norm_zero]
      exact Finset.prod_nonneg fun b _ => aBound_nonneg _ b
  | append_singleton Us V ih =>
    have hU' : ∀ U ∈ Us, U ∈ Matrix.unitaryGroup (OccSp σ β d) ℂ :=
      fun U hU'' => hU U (List.mem_append_left _ hU'')
    have h1' : ∀ U ∈ Us, ∀ b c, Touches U b → Touches U c → b = c :=
      fun U hU'' => h1 U (List.mem_append_left _ hU'')
    have hV : V ∈ Matrix.unitaryGroup (OccSp σ β d) ℂ := hU V (by simp)
    have h1V : ∀ b c, Touches V b → Touches V c → b = c := h1 V (by simp)
    have ih' := ih hU' h1'
    rw [orderedProd_append, Matrix.mul_assoc]
    set Y := orderedProd Us * (vacOcc (σ := σ) (β := β) (d := d)) with hY
    clear_value Y
    by_cases hT : ∃ b₀ ∈ F, Touches V b₀
    · obtain ⟨b₀, hb₀, hTb⟩ := hT
      set G := F.erase b₀ with hG
      have hGt : ∀ c ∈ G, ¬ Touches V c := by
        intro c hc hTc
        exact (Finset.mem_erase.mp hc).1 (h1V c b₀ hTc hTb)
      have hPF : projOcc (σ := σ) (d := d) F =
          projOcc (σ := σ) (d := d) G * projOcc (σ := σ) (d := d) {b₀} := by
        rw [projOcc_mul, hG, Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hb₀]
      set C := projOcc (σ := σ) (d := d) {b₀} * V - V * projOcc (σ := σ) (d := d) {b₀} with hC
      have hGV := projOcc_commute_of V G hGt
      have hGb := projOcc_comm (σ := σ) (d := d) G {b₀}
      have hGC : projOcc (σ := σ) (d := d) G * C = C * projOcc (σ := σ) (d := d) G := by
        rw [hC, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hGb, Matrix.mul_assoc, hGV,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGV, Matrix.mul_assoc V, hGb,
          Matrix.mul_assoc, Matrix.mul_assoc]
      have hbV : projOcc (σ := σ) (d := d) {b₀} * V =
          V * projOcc (σ := σ) (d := d) {b₀} + C := by rw [hC]; abel
      have hkey : projOcc (σ := σ) (d := d) F * (V * Y) =
          V * (projOcc (σ := σ) (d := d) F * Y) + C * (projOcc (σ := σ) (d := d) G * Y) := by
        calc projOcc (σ := σ) (d := d) F * (V * Y)
            = projOcc (σ := σ) (d := d) G * ((projOcc (σ := σ) (d := d) {b₀} * V) * Y) := by
              rw [hPF, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = projOcc (σ := σ) (d := d) G * (V * (projOcc (σ := σ) (d := d) {b₀} * Y)) +
                projOcc (σ := σ) (d := d) G * (C * Y) := by
              rw [hbV, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          _ = V * (projOcc (σ := σ) (d := d) G * (projOcc (σ := σ) (d := d) {b₀} * Y)) +
                C * (projOcc (σ := σ) (d := d) G * Y) := by
              rw [← Matrix.mul_assoc, hGV, ← Matrix.mul_assoc (projOcc G) C, hGC,
                Matrix.mul_assoc, Matrix.mul_assoc]
          _ = V * (projOcc (σ := σ) (d := d) F * Y) + C * (projOcc (σ := σ) (d := d) G * Y) := by
              rw [hPF, Matrix.mul_assoc]
      rw [hkey]
      calc ‖V * (projOcc (σ := σ) (d := d) F * Y) + C * (projOcc (σ := σ) (d := d) G * Y)‖
          ≤ ‖V * (projOcc (σ := σ) (d := d) F * Y)‖ + ‖C * (projOcc (σ := σ) (d := d) G * Y)‖ :=
            norm_add_le _ _
        _ ≤ ‖projOcc (σ := σ) (d := d) F * Y‖ + ‖C‖ * ‖projOcc (σ := σ) (d := d) G * Y‖ := by
            rw [norm_unitary_mul V hV]
            exact add_le_add (le_refl _) (Matrix.l2_opNorm_mul _ _)
        _ ≤ (∏ b ∈ F, aBound Us b) + ‖C‖ * ∏ b ∈ G, aBound Us b := by
            exact add_le_add (ih' F) (mul_le_mul_of_nonneg_left (ih' G) (norm_nonneg _))
        _ = ∏ b ∈ F, aBound (Us ++ [V]) b := by
            rw [← Finset.mul_prod_erase F (aBound (Us ++ [V])) hb₀,
              ← Finset.mul_prod_erase F (aBound Us) hb₀, aBound_append_touch Us V b₀ hTb]
            have : ∏ x ∈ F.erase b₀, aBound (Us ++ [V]) x = ∏ x ∈ F.erase b₀, aBound Us x :=
              Finset.prod_congr rfl fun c hc => aBound_append_notouch Us V c (hGt c hc)
            rw [this, hC]
            ring
    · push_neg at hT
      have hFt : ∀ c ∈ F, ¬ Touches V c := hT
      have hFV := projOcc_commute_of V F hFt
      rw [← Matrix.mul_assoc, hFV, Matrix.mul_assoc, norm_unitary_mul V hV]
      refine (ih' F).trans ?_
      refine Finset.prod_le_prod (fun b _ => aBound_nonneg _ b) fun b _ => ?_
      by_cases hb : Touches V b
      · rw [aBound_append_touch Us V b hb]
        linarith [norm_nonneg (projOcc (σ := σ) (d := d) {b} * V - V * projOcc (σ := σ) (d := d) {b})]
      · rw [aBound_append_notouch Us V b hb]

end Occ12

section Occ1314
variable {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] {d : ℕ}

/-- `z^{#occupied in T} = Σ_{F ⊆ T} (z-1)^{|F|} [F occupied]`. -/
lemma pow_nOcc_expand (T : Finset β) (x : β → Fin (d + 1)) (z : ℝ) :
    z ^ nOcc T x = ∑ F ∈ T.powerset, (if ∀ b ∈ F, x b ≠ 0 then (z - 1) ^ F.card else 0) := by
  classical
  rw [← Finset.sum_filter]
  have hset : (T.powerset.filter fun F => ∀ b ∈ F, x b ≠ 0) =
      (T.filter fun b => x b ≠ 0).powerset := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hFT, hF⟩ b hb
      exact Finset.mem_filter.mpr ⟨hFT hb, hF b hb⟩
    · intro hF
      exact ⟨fun b hb => (Finset.mem_filter.mp (hF hb)).1,
        fun b hb => (Finset.mem_filter.mp (hF hb)).2⟩
  rw [hset]
  have := Finset.sum_pow_mul_eq_add_pow (z - 1) 1 (T.filter fun b => x b ≠ 0)
  simp only [one_pow, mul_one, sub_add_cancel] at this
  rw [this]
  rfl

lemma zPow_expand (Bcat : Finset β) (z : ℝ) :
    zPowOcc (σ := σ) (d := d) Bcat z =
      ∑ F ∈ Bcat.powerset, ((z - 1) ^ F.card) • projOcc (σ := σ) (d := d) F := by
  classical
  ext p q
  simp only [zPowOcc, projOcc, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [if_true]
    rw [pow_nOcc_expand Bcat p.2 z]
    push_cast
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : ∀ b ∈ F, p.2 b ≠ 0
    · rw [if_pos hF, if_pos hF]
      simp
    · rw [if_neg hF, if_neg hF]
      simp
  · simp [hpq]

lemma projZPow_expand (Bcat : Finset β) (b : β) (z : ℝ) :
    projZPowOcc (σ := σ) (d := d) Bcat b z =
      ∑ F ∈ (Bcat.erase b).powerset,
        ((z - 1) ^ F.card) • projOcc (σ := σ) (d := d) (insert b F) := by
  classical
  ext p q
  simp only [projZPowOcc, projOcc, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [if_true]
    by_cases hb : p.2 b ≠ 0
    · rw [if_pos hb, pow_nOcc_expand (Bcat.erase b) p.2 z]
      push_cast
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases hF : ∀ c ∈ F, p.2 c ≠ 0
      · have hF' : ∀ c ∈ insert b F, p.2 c ≠ 0 := by
          intro c hc
          rcases Finset.mem_insert.mp hc with h | h
          · rw [h]; exact hb
          · exact hF c h
        rw [if_pos hF, if_pos hF']
        simp
      · have hF' : ¬ ∀ c ∈ insert b F, p.2 c ≠ 0 :=
          fun h => hF fun c hc => h c (Finset.mem_insert_of_mem hc)
        rw [if_neg hF, if_neg hF']
        simp
    · rw [if_neg hb]
      symm
      refine Finset.sum_eq_zero fun F _ => ?_
      have hF' : ¬ ∀ c ∈ insert b F, p.2 c ≠ 0 :=
        fun h => hb (h b (Finset.mem_insert_self b F))
      rw [if_neg hF']
      simp
  · simp [hpq]

/-- The quadratic form of `P_F` on `Y` is that of `P_F Y`. -/
lemma conj_projOcc (Y : Matrix (OccSp σ β d) σ ℂ) (F : Finset β) :
    Yᴴ * projOcc (σ := σ) (d := d) F * Y =
      (projOcc (σ := σ) (d := d) F * Y)ᴴ * (projOcc (σ := σ) (d := d) F * Y) := by
  rw [Matrix.conjTranspose_mul, projOcc_conjTranspose,
    ← Matrix.mul_assoc (Yᴴ * projOcc (σ := σ) (d := d) F) (projOcc (σ := σ) (d := d) F) Y,
    Matrix.mul_assoc Yᴴ (projOcc (σ := σ) (d := d) F) (projOcc (σ := σ) (d := d) F), projOcc_idem]

/-- A weighted sum of the bounds `Y†P_F Y ⪯ m_F I`. -/
lemma loewner_sum (Y : Matrix (OccSp σ β d) σ ℂ) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (G : ι → Finset β) (m : ι → ℝ)
    (hm : ∀ i ∈ s, ‖projOcc (σ := σ) (d := d) (G i) * Y‖ ^ 2 ≤ m i) :
    LoewnerLE (Yᴴ * (∑ i ∈ s, c i • projOcc (σ := σ) (d := d) (G i)) * Y)
      (((∑ i ∈ s, c i * m i : ℝ) : ℂ) • (1 : Matrix σ σ ℂ)) := by
  unfold LoewnerLE
  have hrw : ((∑ i ∈ s, c i * m i : ℝ) : ℂ) • (1 : Matrix σ σ ℂ) -
      Yᴴ * (∑ i ∈ s, c i • projOcc (σ := σ) (d := d) (G i)) * Y =
      ∑ i ∈ s, c i • (m i • (1 : Matrix σ σ ℂ) -
        (projOcc (σ := σ) (d := d) (G i) * Y)ᴴ * (projOcc (σ := σ) (d := d) (G i) * Y)) := by
    rw [Complex.coe_smul, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_smul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← conj_projOcc, smul_sub, smul_smul]
  rw [hrw]
  refine Matrix.posSemidef_sum s fun i hi => ?_
  exact (psd_of_norm _ _ (hm i hi)).smul (hc i hi)

/-- **Eqs. (12)–(14)** for a gate sequence. -/
theorem occBounds_of (Bcat : Finset β) (Us : List (Matrix (OccSp σ β d) (OccSp σ β d) ℂ))
    (hU : ∀ U ∈ Us, U ∈ Matrix.unitaryGroup (OccSp σ β d) ℂ)
    (h1 : ∀ U ∈ Us, ∀ b c, Touches U b → Touches U c → b = c) :
    OccBounds Bcat (aBound Us) (orderedProd Us * vacOcc (σ := σ) (β := β) (d := d)) := by
  classical
  set Y := orderedProd Us * vacOcc (σ := σ) (β := β) (d := d) with hY
  have h12 := occ12 Us hU h1
  rw [← hY] at h12
  have ha := aBound_nonneg (σ := σ) (d := d) Us
  refine ⟨fun F _ => h12 F, ?_, ?_⟩
  · intro z hz
    rw [zPow_expand]
    have hsum : (∏ b ∈ Bcat, (1 + (z - 1) * aBound Us b ^ 2)) =
        ∑ F ∈ Bcat.powerset, (z - 1) ^ F.card * ∏ b ∈ F, aBound Us b ^ 2 := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hsum]
    refine loewner_sum Y Bcat.powerset (fun F => (z - 1) ^ F.card)
      (fun F _ => pow_nonneg (by linarith) _) id (fun F => ∏ b ∈ F, aBound Us b ^ 2) ?_
    intro F _
    have h := h12 F
    have h0 := norm_nonneg (projOcc (σ := σ) (d := d) F * Y)
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ h0 h 2
  · intro b hb z hz
    rw [projZPow_expand]
    have hsum : aBound Us b ^ 2 * (∏ c ∈ Bcat.erase b, (1 + (z - 1) * aBound Us c ^ 2)) =
        ∑ F ∈ (Bcat.erase b).powerset,
          (z - 1) ^ F.card * (aBound Us b ^ 2 * ∏ c ∈ F, aBound Us c ^ 2) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      ring
    rw [hsum]
    refine loewner_sum Y (Bcat.erase b).powerset (fun F => (z - 1) ^ F.card)
      (fun F _ => pow_nonneg (by linarith) _) (fun F => insert b F)
      (fun F => aBound Us b ^ 2 * ∏ c ∈ F, aBound Us c ^ 2) ?_
    intro F hF
    have hbF : b ∉ F := by
      intro h
      have := Finset.mem_powerset.mp hF h
      simp at this
    have h := h12 (insert b F)
    rw [Finset.prod_insert hbF] at h
    have h0 := norm_nonneg (projOcc (σ := σ) (d := d) (insert b F) * Y)
    have h2 := pow_le_pow_left₀ h0 h 2
    rw [mul_pow] at h2
    show ‖projOcc (σ := σ) (d := d) (insert b F) * Y‖ ^ 2 ≤
      aBound Us b ^ 2 * ∏ c ∈ F, aBound Us c ^ 2
    rw [Finset.prod_pow]
    exact h2

end Occ1314

section FiberNorm

/-- A block-diagonal operator `X ⊗ I` (in a reindexed basis) has norm at most `‖X‖`. -/
lemma norm_fiber_le {S T R : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    [Fintype R] [DecidableEq R] (e : S ≃ T × R) (M : Matrix S S ℂ) (X : Matrix T T ℂ)
    (hM : ∀ p q, M p q = if (e p).2 = (e q).2 then X (e p).1 (e q).1 else 0) :
    ‖M‖ ≤ ‖X‖ := by
  refine opNorm_le_of_vn M ‖X‖ (norm_nonneg _) fun v => ?_
  let vr : R → T → ℂ := fun r y => v (e.symm (y, r))
  have hMv : ∀ p, (M *ᵥ v) p = (X *ᵥ vr (e p).2) (e p).1 := by
    intro p
    simp only [Matrix.mulVec, dotProduct, hM]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq]
    simp [vr]
  have hsq : vn (M *ᵥ v) ^ 2 ≤ (‖X‖ * vn v) ^ 2 := by
    rw [mul_pow, vn_sq, vn_sq, ← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm (fun p => ‖v p‖ ^ 2),
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have h1 : ∑ x, ‖(M *ᵥ v) (e.symm (x, r))‖ ^ 2 = vn (X *ᵥ vr r) ^ 2 := by
      rw [vn_sq]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hMv, Equiv.apply_symm_apply]
    have h2 : ∑ y, ‖v (e.symm (y, r))‖ ^ 2 = vn (vr r) ^ 2 := by
      rw [vn_sq]
    rw [h1, h2]
    have h3 := vn_mulVec X (vr r)
    have h4 := vn_nonneg (X *ᵥ vr r)
    have h5 := pow_le_pow_left₀ h4 h3 2
    rw [mul_pow] at h5
    exact h5
  have h6 := vn_nonneg (M *ᵥ v)
  have h7 : 0 ≤ ‖X‖ * vn v := mul_nonneg (norm_nonneg _) (vn_nonneg v)
  exact (pow_le_pow_iff_left₀ h6 h7 two_ne_zero).mp hsq

end FiberNorm

section Bath
variable {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] {d : ℕ}

/-- Split the bath configuration at bath `b`. -/
def eB (b : β) : OccSp σ β d ≃ (σ × Fin (d + 1)) × ({c // c ≠ b} → Fin (d + 1)) :=
  ((Equiv.refl σ).prodCongr (Equiv.funSplitAt b (Fin (d + 1)))).trans (Equiv.prodAssoc _ _ _).symm

lemma eB_apply (b : β) (p : OccSp σ β d) :
    eB b p = ((p.1, p.2 b), fun c => p.2 c.1) := rfl

lemma norm_onBath_le (b : β) (X : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) :
    ‖onBath (σ := σ) (β := β) (d := d) b X‖ ≤ ‖X‖ := by
  classical
  refine norm_fiber_le (eB b) _ X fun p q => ?_
  have hiff : (∀ c, c ≠ b → p.2 c = q.2 c) ↔ (eB b p).2 = (eB b q).2 := by
    rw [eB_apply, eB_apply]
    constructor
    · intro h; funext c; exact h c.1 c.2
    · intro h c hc; exact congrFun h ⟨c, hc⟩
  have h1 : (eB b p).1 = (p.1, p.2 b) := rfl
  have h2 : (eB b q).1 = (q.1, q.2 b) := rfl
  simp only [onBath, Matrix.of_apply]
  rw [h1, h2]
  by_cases h : ∀ c, c ≠ b → p.2 c = q.2 c
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-- Occupation projector of the single bath, on system ⊗ bath. -/
noncomputable def Qocc : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ :=
  Matrix.diagonal fun x => if x.2 ≠ 0 then 1 else 0

lemma onBath_sub (b : β) (X Y : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) :
    onBath (σ := σ) (β := β) (d := d) b (X - Y) =
      onBath (σ := σ) (β := β) (d := d) b X - onBath (σ := σ) (β := β) (d := d) b Y := by
  classical
  ext p q
  simp only [onBath, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

lemma comm_onBath (b : β) (W : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) :
    projOcc (σ := σ) (d := d) {b} * onBath (σ := σ) (β := β) (d := d) b W -
        onBath (σ := σ) (β := β) (d := d) b W * projOcc (σ := σ) (d := d) {b} =
      onBath (σ := σ) (β := β) (d := d) b (Qocc * W - W * Qocc) := by
  classical
  rw [onBath_sub]
  ext p q
  simp only [projOcc, Qocc, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, onBath,
    Matrix.of_apply, Finset.mem_singleton, forall_eq]
  split_ifs <;> simp_all

/-- A gate that preserves the occupation of bath `b` does not touch it. -/
lemma not_touches_of (M : Matrix (OccSp σ β d) (OccSp σ β d) ℂ) (b : β)
    (hM : ∀ p q, M p q ≠ 0 → p.2 b = q.2 b) : ¬ Touches M b := by
  classical
  simp only [Touches, not_not]
  ext p q
  simp only [projOcc, Matrix.diagonal_mul, Matrix.mul_diagonal, Finset.mem_singleton, forall_eq]
  by_cases h : M p q = 0
  · simp [h]
  · rw [hM p q h, mul_comm]

lemma not_touches_sysOnly (U : Matrix σ σ ℂ) (b : β) :
    ¬ Touches (sysOnly (β := β) (d := d) U) b := by
  refine not_touches_of _ b fun p q hpq => ?_
  simp only [sysOnly, Matrix.of_apply] at hpq
  by_cases h : p.2 = q.2
  · rw [h]
  · simp [h] at hpq

lemma not_touches_onBath (b b' : β) (hb : b' ≠ b)
    (A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) :
    ¬ Touches (onBath (σ := σ) (β := β) (d := d) b' A) b := by
  classical
  refine not_touches_of _ b fun p q hpq => ?_
  simp only [onBath, Matrix.of_apply] at hpq
  by_cases h : ∀ c, c ≠ b' → p.2 c = q.2 c
  · exact h b (Ne.symm hb)
  · simp [h] at hpq

end Bath

section Cayley
variable {T : Type*} [Fintype T] [DecidableEq T]

lemma vn_eq_zero {κ : Type*} [Fintype κ] (v : κ → ℂ) (h : vn v = 0) : v = 0 := by
  have h2 : ∑ k, ‖v k‖ ^ 2 = 0 := by rw [← vn_sq, h]; ring
  funext k
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp h2 k
    (Finset.mem_univ k)
  simpa using h3

lemma vn_le_cayley_den (A : Matrix T T ℂ) (hA : A.IsHermitian) (v : T → ℂ) :
    vn v ≤ vn ((1 + (Complex.I / 2) • A) *ᵥ v) := by
  set N : Matrix T T ℂ := 1 + (Complex.I / 2) • A with hN
  have hNN : Nᴴ * N = 1 + ((1 / 4 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [hN, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hA.eq]
    have hc : star (Complex.I / 2) = -(Complex.I / 2) := by
      simp [Complex.ext_iff]; norm_num
    rw [hc, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : Complex.I / 2 * -(Complex.I / 2) = ((1 / 4 : ℝ) : ℂ) := by
      push_cast
      rw [show Complex.I / 2 * -(Complex.I / 2) = -(Complex.I * Complex.I) / 4 by ring,
        Complex.I_mul_I]
      ring
    rw [hI, neg_smul]
    abel
  have h1 : star (N *ᵥ v) ⬝ᵥ (N *ᵥ v) = star v ⬝ᵥ v +
      ((1 / 4 : ℝ) : ℂ) * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    rw [← star_dot_conjTranspose_mulVec, Matrix.mulVec_mulVec, hNN, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      ← Matrix.mulVec_mulVec, star_dot_conjTranspose_mulVec, smul_eq_mul]
  rw [dot_self, dot_self, dot_self] at h1
  have h2 : vn (N *ᵥ v) ^ 2 = vn v ^ 2 + (1 / 4) * vn (A *ᵥ v) ^ 2 := by
    have := h1
    exact_mod_cast this
  have h3 : vn v ^ 2 ≤ vn (N *ᵥ v) ^ 2 := by
    rw [h2]; nlinarith [sq_nonneg (vn (A *ᵥ v))]
  exact (pow_le_pow_iff_left₀ (vn_nonneg v) (vn_nonneg _) two_ne_zero).mp h3

lemma isUnit_cayley_den (A : Matrix T T ℂ) (hA : A.IsHermitian) :
    IsUnit (1 + (Complex.I / 2) • A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : (1 + (Complex.I / 2) • A) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hvw
  have h1 := vn_le_cayley_den A hA (v - w)
  rw [h0] at h1
  have h2 : vn (0 : T → ℂ) = 0 := by unfold vn; simp
  rw [h2] at h1
  have h3 : vn (v - w) = 0 := le_antisymm h1 (vn_nonneg _)
  exact sub_eq_zero.mp (vn_eq_zero _ h3)

lemma norm_inv_cayley_den_le (A : Matrix T T ℂ) (hA : A.IsHermitian) :
    ‖(1 + (Complex.I / 2) • A)⁻¹‖ ≤ 1 := by
  refine opNorm_le_of_vn _ 1 zero_le_one fun w => ?_
  have h1 := vn_le_cayley_den A hA ((1 + (Complex.I / 2) • A)⁻¹ *ᵥ w)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_cayley_den A hA),
    Matrix.one_mulVec] at h1
  linarith

/-- `‖[Q, cayley A]‖ ≤ ‖[Q, A]‖` for Hermitian `A`. -/
lemma norm_comm_cayley (Q A : Matrix T T ℂ) (hA : A.IsHermitian) :
    ‖Q * cayley A - cayley A * Q‖ ≤ ‖Q * A - A * Q‖ := by
  set N : Matrix T T ℂ := 1 + (Complex.I / 2) • A with hN
  set B : Matrix T T ℂ := N⁻¹ with hB
  have hu := isUnit_cayley_den A hA
  have hNB : N * B = 1 := Matrix.mul_nonsing_inv N hu
  have hBN : B * N = 1 := Matrix.nonsing_inv_mul N hu
  have hBn : ‖B‖ ≤ 1 := norm_inv_cayley_den_le A hA
  have hW : cayley A = (2 : ℂ) • B - 1 := by
    unfold cayley
    have : (1 : Matrix T T ℂ) - (Complex.I / 2) • A = (2 : ℂ) • 1 - N := by
      rw [hN, two_smul]; abel
    rw [this, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, ← hB, hNB]
  have e1 : B * (N * Q - Q * N) * B = Q * B - B * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc B N Q, hBN, Matrix.one_mul,
      ← Matrix.mul_assoc B Q N, Matrix.mul_assoc (B * Q) N B, hNB, Matrix.mul_one]
  have e2 : N * Q - Q * N = (Complex.I / 2) • (A * Q - Q * A) := by
    rw [hN, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub]
    abel
  have key : Q * cayley A - cayley A * Q = Complex.I • (B * (A * Q - Q * A) * B) := by
    rw [hW]
    calc Q * ((2 : ℂ) • B - 1) - ((2 : ℂ) • B - 1) * Q = (2 : ℂ) • (Q * B - B * Q) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            Matrix.one_mul, smul_sub]
          abel
      _ = (2 : ℂ) • (B * ((Complex.I / 2) • (A * Q - Q * A)) * B) := by rw [← e2, e1]
      _ = Complex.I • (B * (A * Q - Q * A) * B) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          congr 1
          ring
  rw [key, norm_smul, Complex.norm_I, one_mul]
  calc ‖B * (A * Q - Q * A) * B‖ ≤ ‖B‖ * ‖A * Q - Q * A‖ * ‖B‖ := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 * ‖A * Q - Q * A‖ * 1 := by
        have h0 := norm_nonneg (A * Q - Q * A)
        have hB0 := norm_nonneg B
        nlinarith [mul_le_mul_of_nonneg_right hBn h0]
    _ = ‖Q * A - A * Q‖ := by rw [one_mul, mul_one, norm_sub_rev]

end Cayley

section GJ
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

lemma occ_zero : occ (0 : Fin (d + 1)) = none := rfl

lemma occ_succ (k : Fin d) : occ k.succ = some k := rfl

lemma gJ_isHermitian (J : Matrix (Fin d × σ) σ ℂ) : (gJ J).IsHermitian := by
  ext ⟨i, μ⟩ ⟨j, ν⟩
  simp only [Matrix.conjTranspose_apply, gJ, Matrix.of_apply]
  cases μ using Fin.cases <;> cases ν using Fin.cases <;> simp [occ_zero, occ_succ]

lemma Qocc_isHermitian : (Qocc (σ := σ) (d := d)).IsHermitian := by
  unfold Qocc
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  by_cases h : x.2 ≠ 0 <;> simp [h]

/-- The commutator `[Q, G_J]`. -/
noncomputable def Kc (J : Matrix (Fin d × σ) σ ℂ) : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ :=
  Qocc * gJ J - gJ J * Qocc

lemma K_apply (J : Matrix (Fin d × σ) σ ℂ) (p q : σ × Fin (d + 1)) :
    Kc J p q = ((if p.2 ≠ 0 then 1 else 0) - (if q.2 ≠ 0 then 1 else 0)) * gJ J p q := by
  simp only [Kc, Qocc, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

lemma K_zero_zero (J : Matrix (Fin d × σ) σ ℂ) (i j : σ) :
    Kc J (i, 0) (j, 0) = 0 := by
  rw [K_apply]; simp

lemma K_zero_succ (J : Matrix (Fin d × σ) σ ℂ) (i j : σ) (k : Fin d) :
    Kc J (i, 0) (j, k.succ) = -star (J (k, j) i) := by
  rw [K_apply]; simp [gJ, occ_zero, occ_succ]

lemma K_succ_zero (J : Matrix (Fin d × σ) σ ℂ) (i j : σ) (k : Fin d) :
    Kc J (i, k.succ) (j, 0) = J (k, i) j := by
  rw [K_apply]; simp [gJ, occ_zero, occ_succ]

lemma K_succ_succ (J : Matrix (Fin d × σ) σ ℂ) (i j : σ) (k k' : Fin d) :
    Kc J (i, k.succ) (j, k'.succ) = 0 := by
  rw [K_apply]; simp

/-- `‖[Q, G_J]‖ ≤ ‖J‖`. -/
lemma norm_K_le (J : Matrix (Fin d × σ) σ ℂ) : ‖Kc J‖ ≤ ‖J‖ := by
  set K := Kc J with hK
  refine opNorm_le_of_vn K ‖J‖ (norm_nonneg _) fun v => ?_
  let w : σ → ℂ := fun j => v (j, 0)
  let u : Fin d × σ → ℂ := fun kj => v (kj.2, kj.1.succ)
  have hK0 : ∀ i, (K *ᵥ v) (i, 0) = -(Jᴴ *ᵥ u) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, hK,
      K_zero_zero, K_zero_succ, zero_mul, zero_add, Matrix.conjTranspose_apply, u]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hKs : ∀ i (k : Fin d), (K *ᵥ v) (i, k.succ) = (J *ᵥ w) (k, i) := by
    intro i k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, hK,
      K_succ_zero, K_succ_succ, zero_mul, Finset.sum_const_zero, add_zero, w]
  have hsqK : vn (K *ᵥ v) ^ 2 = vn (Jᴴ *ᵥ u) ^ 2 + vn (J *ᵥ w) ^ 2 := by
    rw [vn_sq, vn_sq, vn_sq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_succ, hK0, hKs, norm_neg]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x y => ‖(J *ᵥ w) (x, y)‖ ^ 2)]
  have hsqv : vn v ^ 2 = vn u ^ 2 + vn w ^ 2 := by
    rw [vn_sq, vn_sq, vn_sq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_succ, u, w]
    rw [Finset.sum_add_distrib, add_comm, Finset.sum_comm (s := Finset.univ)
      (t := Finset.univ) (f := fun (x : Fin d) (y : σ) => ‖v (y, x.succ)‖ ^ 2)]
  have h1 := vn_mulVec Jᴴ u
  have h2 := vn_mulVec J w
  rw [Matrix.l2_opNorm_conjTranspose] at h1
  have h3 : vn (K *ᵥ v) ^ 2 ≤ (‖J‖ * vn v) ^ 2 := by
    rw [hsqK, mul_pow, hsqv]
    have a1 := pow_le_pow_left₀ (vn_nonneg _) h1 2
    have a2 := pow_le_pow_left₀ (vn_nonneg _) h2 2
    rw [mul_pow] at a1 a2
    nlinarith
  exact (pow_le_pow_iff_left₀ (vn_nonneg _) (mul_nonneg (norm_nonneg _) (vn_nonneg _))
    two_ne_zero).mp h3

/-- `‖[Q, V_{J,h}]‖ ≤ √h ‖J‖` and the same for the adjoint gate. -/
lemma norm_comm_cayleyJ (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (adj : Bool) :
    ‖Qocc * (if adj then (cayleyJ h J)ᴴ else cayleyJ h J) -
        (if adj then (cayleyJ h J)ᴴ else cayleyJ h J) * Qocc‖ ≤ Real.sqrt h * ‖J‖ := by
  set A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ := ((Real.sqrt h : ℝ) : ℂ) • gJ J with hA
  have hAH : A.IsHermitian := by
    rw [hA, Matrix.IsHermitian, Matrix.conjTranspose_smul, (gJ_isHermitian J).eq]
    simp
  have hbase : ‖Qocc * cayleyJ h J - cayleyJ h J * Qocc‖ ≤ Real.sqrt h * ‖J‖ := by
    have e : cayleyJ h J = cayley A := rfl
    rw [e]
    refine (norm_comm_cayley Qocc A hAH).trans ?_
    have e2 : Qocc * A - A * Qocc = ((Real.sqrt h : ℝ) : ℂ) • (Qocc * gJ J - gJ J * Qocc) := by
      rw [hA, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [e2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_K_le J) (Real.sqrt_nonneg _)
  cases adj with
  | false => simpa using hbase
  | true =>
    simp only [if_true]
    have e3 : Qocc * (cayleyJ h J)ᴴ - (cayleyJ h J)ᴴ * Qocc =
        (cayleyJ h J * Qocc - Qocc * cayleyJ h J)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Qocc_isHermitian.eq]
    rw [e3, Matrix.l2_opNorm_conjTranspose, norm_sub_rev]
    exact hbase

end GJ

section Visits
variable {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] {d : ℕ}

/-- Is `g` a visit (jump gate) of bath `b`? -/
def isJ (b : β) : CollGate σ β d → Bool
  | .jump b' _ _ _ _ => decide (b' = b)
  | .ham _ => false

/-- Interaction weight `hλ` of a gate. -/
noncomputable def wt : CollGate σ β d → ℝ
  | .jump _ _ h lam _ => h * lam
  | .ham _ => 0

/-- The visit bound `√(hλ)/2` at bath `b`. -/
noncomputable def sb (b : β) : CollGate σ β d → ℝ
  | .jump b' _ h lam _ => if b' = b then Real.sqrt (h * lam) / 2 else 0
  | .ham _ => 0

lemma sb_nonneg (b : β) (g : CollGate σ β d) : 0 ≤ sb b g := by
  cases g with
  | ham U => simp [sb]
  | jump b' J h lam adj =>
    simp only [sb]
    split_ifs
    · positivity
    · exact le_refl _

lemma sb_eq_zero (b : β) (g : CollGate σ β d) (hg : isJ b g = false) : sb b g = 0 := by
  cases g with
  | ham U => simp [sb]
  | jump b' J h lam adj =>
    simp only [isJ, decide_eq_false_iff_not] at hg
    simp [sb, hg]

open Classical in
/-- Each gate's contribution to `a_b` is at most its visit bound. -/
lemma term_le (b : β) (g : CollGate σ β d)
    (hg : ∀ b J h lam adj, g = .jump b J h lam adj → 0 ≤ h ∧ 4 * opNorm J ^ 2 ≤ lam) :
    (if Touches g.mat b then
        opNorm (projOcc (σ := σ) (d := d) {b} * g.mat - g.mat * projOcc (σ := σ) (d := d) {b})
      else 0) ≤ sb b g := by
  classical
  cases g with
  | ham U =>
    have : ¬ Touches (CollGate.mat (CollGate.ham (β := β) (d := d) U)) b :=
      not_touches_sysOnly U b
    rw [if_neg this]
    simp [sb]
  | jump b' J h lam adj =>
    by_cases hb : b' = b
    · subst hb
      obtain ⟨hh, hJ⟩ := hg b' J h lam adj rfl
      simp only [sb, if_true]
      have hmain : opNorm (projOcc (σ := σ) (d := d) {b'} * (CollGate.jump b' J h lam adj).mat -
          (CollGate.jump b' J h lam adj).mat * projOcc (σ := σ) (d := d) {b'}) ≤
          Real.sqrt h * ‖J‖ := by
        rw [opNorm_eq']
        simp only [CollGate.mat]
        rw [comm_onBath]
        exact (norm_onBath_le _ _).trans (norm_comm_cayleyJ J h adj)
      have hsq : Real.sqrt h * ‖J‖ ≤ Real.sqrt (h * lam) / 2 := by
        rw [opNorm_eq'] at hJ
        have hl : 0 ≤ lam := by nlinarith [sq_nonneg ‖J‖]
        rw [Real.sqrt_mul hh]
        have h1 : ‖J‖ ≤ Real.sqrt lam / 2 := by
          rw [show Real.sqrt lam / 2 = Real.sqrt (lam / 4) by
            rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.le_sqrt_of_sq_le (by linarith)
        calc Real.sqrt h * ‖J‖ ≤ Real.sqrt h * (Real.sqrt lam / 2) :=
              mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = Real.sqrt h * Real.sqrt lam / 2 := by ring
      split_ifs
      · exact hmain.trans hsq
      · positivity
    · have : ¬ Touches (CollGate.mat (CollGate.jump b' J h lam adj)) b := by
        simp only [CollGate.mat]
        exact not_touches_onBath b b' hb _
      rw [if_neg this]
      simp [sb, hb]

lemma sb_sq_le (b : β) (g : CollGate σ β d)
    (hg : ∀ b J h lam adj, g = .jump b J h lam adj → 0 ≤ h ∧ 4 * opNorm J ^ 2 ≤ lam) :
    sb b g ^ 2 = if isJ b g then wt g / 4 else 0 := by
  cases g with
  | ham U => simp [sb, isJ]
  | jump b' J h lam adj =>
    obtain ⟨hh, hJ⟩ := hg b' J h lam adj rfl
    have hl : 0 ≤ lam := by nlinarith [sq_nonneg (opNorm J)]
    by_cases hb : b' = b
    · simp only [sb, isJ, hb, if_true, decide_true, wt]
      rw [div_pow, Real.sq_sqrt (mul_nonneg hh hl)]
      norm_num
    · simp [sb, isJ, hb]

/-- Cauchy–Schwarz over the visits of bath `b`. -/
lemma cs_visits (b : β) (l : List (CollGate σ β d)) :
    (l.map (sb b)).sum ^ 2 ≤ ((l.filter (isJ b)).length : ℝ) * (l.map fun g => sb b g ^ 2).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    have hA : 0 ≤ (l.map (sb b)).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hx
      exact sb_nonneg b g')
    have hQ : 0 ≤ (l.map fun g => sb b g ^ 2).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hx
      positivity)
    have hN : (0 : ℝ) ≤ ((l.filter (isJ b)).length : ℝ) := Nat.cast_nonneg _
    have hx := sb_nonneg b g
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hj : isJ b g = true
    · rw [if_pos hj, List.length_cons]
      push_cast
      set A := (l.map (sb b)).sum
      set Q := (l.map fun g => sb b g ^ 2).sum
      set N := ((l.filter (isJ b)).length : ℝ)
      set x := sb b g
      by_cases hN0 : N = 0
      · rw [hN0] at ih ⊢
        have hA0 : A = 0 := by nlinarith [sq_nonneg A]
        rw [hA0]
        nlinarith
      · have hNp : 0 < N := lt_of_le_of_ne hN (Ne.symm hN0)
        have key : 0 ≤ N * (N * x ^ 2 + Q - 2 * x * A) := by
          nlinarith [sq_nonneg (N * x - A)]
        have key2 : 0 ≤ N * x ^ 2 + Q - 2 * x * A := by
          by_contra hc
          push_neg at hc
          have := mul_neg_of_pos_of_neg hNp hc
          linarith
        nlinarith
    · have hj' : isJ b g = false := by simpa using hj
      rw [if_neg hj, sb_eq_zero b g hj']
      simpa using ih

lemma sum_bath_sb_sq_le (Bcat : Finset β) (g : CollGate σ β d)
    (hg : ∀ b J h lam adj, g = .jump b J h lam adj → 0 ≤ h ∧ 4 * opNorm J ^ 2 ≤ lam) :
    ∑ b ∈ Bcat, sb b g ^ 2 ≤ wt g / 4 := by
  classical
  simp_rw [sb_sq_le _ g hg]
  cases g with
  | ham U => simp [isJ, wt]
  | jump b' J h lam adj =>
    obtain ⟨hh, hJ⟩ := hg b' J h lam adj rfl
    have hl : 0 ≤ lam := by nlinarith [sq_nonneg (opNorm J)]
    simp only [isJ, decide_eq_true_eq]
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact le_refl _
    · simp only [wt]; positivity

lemma sum_bath_list (Bcat : Finset β) (l : List (CollGate σ β d)) (f : β → CollGate σ β d → ℝ) :
    ∑ b ∈ Bcat, (l.map (f b)).sum = (l.map fun g => ∑ b ∈ Bcat, f b g).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The last clause of Lemma 3.6: `Σ_b a_b² ≤ νΣ/4`. -/
theorem sum_aBound_sq (Bcat : Finset β) (gs : List (CollGate σ β d)) (ν : ℕ) (Sig : ℝ)
    (hg : ∀ g ∈ gs, ∀ b J h lam adj, g = .jump b J h lam adj → 0 ≤ h ∧ 4 * opNorm J ^ 2 ≤ lam)
    (hν : ∀ b, (gs.filter (isJ b)).length ≤ ν)
    (hS : (gs.map wt).sum ≤ Sig) :
    ∑ b ∈ Bcat, aBound (gs.map CollGate.mat) b ^ 2 ≤ ν * Sig / 4 := by
  classical
  have hab : ∀ b, aBound (gs.map CollGate.mat) b ≤ (gs.map (sb b)).sum := by
    intro b
    unfold aBound
    rw [List.map_map]
    apply List.sum_le_sum
    intro g hgs
    exact term_le b g (hg g hgs)
  have hstep : ∀ b, aBound (gs.map CollGate.mat) b ^ 2 ≤
      (ν : ℝ) * (gs.map fun g => sb b g ^ 2).sum := by
    intro b
    have h0 := aBound_nonneg (gs.map CollGate.mat) b
    have h1 := pow_le_pow_left₀ h0 (hab b) 2
    refine h1.trans ((cs_visits b gs).trans ?_)
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast hν b
    · exact List.sum_nonneg (by
        intro x hx
        obtain ⟨g', _, rfl⟩ := List.mem_map.mp hx
        positivity)
  calc ∑ b ∈ Bcat, aBound (gs.map CollGate.mat) b ^ 2
      ≤ ∑ b ∈ Bcat, (ν : ℝ) * (gs.map fun g => sb b g ^ 2).sum := Finset.sum_le_sum fun b _ => hstep b
    _ = (ν : ℝ) * (gs.map fun g => ∑ b ∈ Bcat, sb b g ^ 2).sum := by
        rw [← Finset.mul_sum, sum_bath_list Bcat gs (fun b g => sb b g ^ 2)]
    _ ≤ (ν : ℝ) * (gs.map fun g => wt g / 4).sum := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply List.sum_le_sum
        intro g hgs
        exact sum_bath_sb_sq_le Bcat g (hg g hgs)
    _ = (ν : ℝ) * ((gs.map wt).sum / 4) := by
        congr 1
        clear hab hstep hS hν hg
        induction gs with
        | nil => simp
        | cons g l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    _ ≤ ν * Sig / 4 := by
        have : (gs.map wt).sum / 4 ≤ Sig / 4 := by linarith
        have h2 := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) ν)
        linarith [h2]

end Visits

end W36L

theorem solution {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] {d : ℕ}
    (Bcat : Finset β) :
    (∀ Us : List (Matrix (OccSp σ β d) (OccSp σ β d) ℂ),
      (∀ U ∈ Us, U ∈ Matrix.unitaryGroup (OccSp σ β d) ℂ) →
      (∀ U ∈ Us, ∀ b c, Touches U b → Touches U c → b = c) →
      OccBounds Bcat (aBound Us) (orderedProd Us * vacOcc)) ∧
    (∀ (gs : List (CollGate σ β d)) (ν : ℕ) (Sig : ℝ),
      (∀ g ∈ gs, ∀ b J h lam adj, g = .jump b J h lam adj → 0 ≤ h ∧ 4 * opNorm J ^ 2 ≤ lam) →
      (∀ b, (gs.filter fun g => match g with
          | .jump b' _ _ _ _ => decide (b' = b)
          | .ham _ => false).length ≤ ν) →
      (gs.map fun g => match g with
          | .jump _ _ h lam _ => h * lam
          | .ham _ => 0).sum ≤ Sig →
      ∑ b ∈ Bcat, aBound (gs.map CollGate.mat) b ^ 2 ≤ ν * Sig / 4) := by
  refine ⟨fun Us hU h1 => W36L.occBounds_of Bcat Us hU h1, ?_⟩
  intro gs ν Sig hg hν hS
  refine W36L.sum_aBound_sq Bcat gs ν Sig hg ?_ ?_
  · intro b
    have hfe : (W36L.isJ b : CollGate σ β d → Bool) = fun g => match g with
        | .jump b' _ _ _ _ => decide (b' = b)
        | .ham _ => false := by
      funext g; cases g <;> rfl
    rw [hfe]
    exact hν b
  · have hfe : (W36L.wt : CollGate σ β d → ℝ) = fun g => match g with
        | .jump _ _ h lam _ => h * lam
        | .ham _ => 0 := by
      funext g; cases g <;> rfl
    rw [hfe]
    exact hS
