-- Prove2me | solution 1 for InvariantMoneySecurity.Decomposition.acceptance_vs_accepted_weight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:46:38.600487+00:00
-- url     : https://prove2.me/submissions/a1ac1b59-8b7d-4ad9-842a-df2620b957db

import Definitions.hex_59.hex_c9.Def_InvariantMoneySecurity_Decomposition_MintVerifier
set_option autoImplicit false
open scoped ComplexOrder
open Classical

namespace InvariantMoneySecurity.Decomposition
namespace LA3

variable {n : ℕ} (D : FiniteScheme n)

theorem G_apply (x y : Bits n) :
    D.groundProjector x y = if x = y then (if x ∈ D.ground then 1 else 0) else 0 := by
  unfold FiniteScheme.groundProjector
  rw [Matrix.diagonal_apply]

theorem P_apply (j : Fin D.moveCount) (y x : Bits n) :
    D.moveOperator j y x =
      if h : x ∈ D.ground then if (D.move j ⟨x, h⟩).val = y then 1 else 0 else 0 := rfl

theorem G_herm : D.groundProjector.conjTranspose = D.groundProjector := by
  ext x y
  simp only [Matrix.conjTranspose_apply, G_apply]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

theorem G_mul_G : D.groundProjector * D.groundProjector = D.groundProjector := by
  unfold FiniteScheme.groundProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x; split_ifs <;> simp

theorem G_mul_P (j : Fin D.moveCount) : D.groundProjector * D.moveOperator j = D.moveOperator j := by
  ext y x
  unfold FiniteScheme.groundProjector
  rw [Matrix.diagonal_mul, P_apply]
  by_cases hx : x ∈ D.ground
  · rw [dif_pos hx]
    by_cases hy : (D.move j ⟨x, hx⟩).val = y
    · subst hy; simp [(D.move j ⟨x, hx⟩).property]
    · simp [hy]
  · simp [hx]

theorem P_mul_G (j : Fin D.moveCount) : D.moveOperator j * D.groundProjector = D.moveOperator j := by
  ext y x
  unfold FiniteScheme.groundProjector
  rw [Matrix.mul_diagonal, P_apply]
  by_cases hx : x ∈ D.ground <;> simp [hx]

theorem PH_apply (j : Fin D.moveCount) (y x : Bits n) :
    (D.moveOperator j).conjTranspose y x =
      if h : y ∈ D.ground then if (D.move j ⟨y, h⟩).val = x then 1 else 0 else 0 := by
  rw [Matrix.conjTranspose_apply, P_apply]
  split_ifs <;> simp

theorem PH_eq (j : Fin D.moveCount) :
    (D.moveOperator j).conjTranspose = D.moveOperator (D.inverseIndex j) := by
  ext y x
  rw [PH_apply, P_apply, D.inverse_eq]
  by_cases hy : y ∈ D.ground
  · by_cases hx : x ∈ D.ground
    · rw [dif_pos hy, dif_pos hx]
      have : (D.move j ⟨y, hy⟩).val = x ↔ ((D.move j).symm ⟨x, hx⟩).val = y := by
        constructor
        · intro h
          have h' : D.move j ⟨y, hy⟩ = ⟨x, hx⟩ := Subtype.ext h
          rw [← h']; simp
        · intro h
          have h' : (D.move j).symm ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext h
          rw [← h']; simp
      by_cases h1 : (D.move j ⟨y, hy⟩).val = x
      · rw [if_pos h1, if_pos (this.mp h1)]
      · rw [if_neg h1, if_neg (fun h => h1 (this.mpr h))]
    · rw [dif_pos hy, dif_neg hx]
      have : (D.move j ⟨y, hy⟩).val ≠ x := fun h => hx (h ▸ (D.move j ⟨y, hy⟩).property)
      rw [if_neg this]
  · rw [dif_neg hy]
    by_cases hx : x ∈ D.ground
    · rw [dif_pos hx]
      have : ((D.move j).symm ⟨x, hx⟩).val ≠ y := fun h => hy (h ▸ ((D.move j).symm ⟨x, hx⟩).property)
      rw [if_neg this]
    · rw [dif_neg hx]

theorem PH_mul_P (j : Fin D.moveCount) :
    (D.moveOperator j).conjTranspose * D.moveOperator j = D.groundProjector := by
  ext x z
  rw [Matrix.mul_apply, G_apply]
  simp_rw [PH_apply, P_apply]
  by_cases hx : x ∈ D.ground
  · by_cases hz : z ∈ D.ground
    · simp only [dif_pos hx, dif_pos hz]
      rw [Finset.sum_eq_single (D.move j ⟨x, hx⟩).val]
      · by_cases hxz : x = z
        · subst hxz; simp [hx]
        · have : (D.move j ⟨z, hz⟩).val ≠ (D.move j ⟨x, hx⟩).val := by
            intro h
            have := (D.move j).injective (Subtype.ext h)
            exact hxz (congrArg Subtype.val this).symm
          simp [hxz, this]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · have hxz : x ≠ z := fun h => hz (h ▸ hx)
      simp [hz, hxz]
  · have hxz : ¬ (x = z ∧ x ∈ D.ground) := fun h => hx h.2
    simp [hx]

theorem sum_PH : (∑ j, D.moveOperator j).conjTranspose = ∑ j, D.moveOperator j := by
  rw [Matrix.conjTranspose_sum]
  simp_rw [PH_eq]
  exact Equiv.sum_comp D.inverseIndex (fun j => D.moveOperator j)

theorem m_pos : (0 : ℝ) < D.moveCount := by exact_mod_cast D.moves_nonempty

theorem walk_herm : D.walk.IsHermitian := by
  unfold Matrix.IsHermitian FiniteScheme.walk
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, G_herm,
    sum_PH]
  congr 1
  · simp
  · congr 1; simp

theorem GP_sq (j : Fin D.moveCount) :
    (D.groundProjector + D.moveOperator j).conjTranspose * (D.groundProjector + D.moveOperator j) =
      (2 : ℂ) • D.groundProjector + D.moveOperator j + (D.moveOperator j).conjTranspose := by
  rw [Matrix.conjTranspose_add, G_herm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, G_mul_G,
    G_mul_P, PH_mul_P]
  have : (D.moveOperator j).conjTranspose * D.groundProjector = (D.moveOperator j).conjTranspose := by
    conv_lhs => rw [← G_herm D]
    rw [← Matrix.conjTranspose_mul, G_mul_P]
  rw [this, two_smul]; abel

theorem GmP_sq (j : Fin D.moveCount) :
    (D.groundProjector - D.moveOperator j).conjTranspose * (D.groundProjector - D.moveOperator j) =
      (2 : ℂ) • D.groundProjector - D.moveOperator j - (D.moveOperator j).conjTranspose := by
  rw [Matrix.conjTranspose_sub, G_herm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, G_mul_G,
    G_mul_P, PH_mul_P]
  have : (D.moveOperator j).conjTranspose * D.groundProjector = (D.moveOperator j).conjTranspose := by
    conv_lhs => rw [← G_herm D]
    rw [← Matrix.conjTranspose_mul, G_mul_P]
  rw [this, two_smul]; abel

theorem walk_eq_sum : D.walk = ((4 * D.moveCount : ℂ)⁻¹) •
    ∑ j, (D.groundProjector + D.moveOperator j).conjTranspose *
      (D.groundProjector + D.moveOperator j) := by
  simp_rw [GP_sq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Matrix.conjTranspose_sum, sum_PH]
  have hm : (D.moveCount : ℂ) ≠ 0 := by exact_mod_cast D.moves_nonempty.ne'
  unfold FiniteScheme.walk
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  simp only [nsmul_eq_mul]
  field_simp
  ring

theorem one_sub_walk_eq : 1 - D.walk = (1 - D.groundProjector) + ((4 * D.moveCount : ℂ)⁻¹) •
    ∑ j, (D.groundProjector - D.moveOperator j).conjTranspose *
      (D.groundProjector - D.moveOperator j) := by
  simp_rw [GmP_sq]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Matrix.conjTranspose_sum, sum_PH]
  have hm : (D.moveCount : ℂ) ≠ 0 := by exact_mod_cast D.moves_nonempty.ne'
  unfold FiniteScheme.walk
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  simp only [nsmul_eq_mul]
  field_simp
  ring

theorem inv4m_nonneg : (0 : ℂ) ≤ ((4 * D.moveCount : ℂ)⁻¹) := by
  have : ((4 * D.moveCount : ℂ)⁻¹) = (((4 * D.moveCount : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact_mod_cast (inv_nonneg.mpr (by positivity))

theorem walk_psd : D.walk.PosSemidef := by
  rw [walk_eq_sum]
  refine Matrix.PosSemidef.smul ?_ (inv4m_nonneg D)
  exact Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_conjTranspose_mul_self _)

theorem one_sub_G_psd : (1 - D.groundProjector).PosSemidef := by
  have : 1 - D.groundProjector = Matrix.diagonal (fun x => if x ∈ D.ground then 0 else 1) := by
    ext x y
    rw [Matrix.sub_apply, G_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; split_ifs <;> simp
    · simp [h]
  rw [this, Matrix.posSemidef_diagonal_iff]
  intro x; split_ifs <;> simp

theorem one_sub_walk_psd : (1 - D.walk).PosSemidef := by
  rw [one_sub_walk_eq]
  refine (one_sub_G_psd D).add (Matrix.PosSemidef.smul ?_ (inv4m_nonneg D))
  exact Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_conjTranspose_mul_self _)


/-! ### Orbits and the averaging projector -/

theorem reaches_symm {a b : D.Object} (h : D.Reaches a b) : D.Reaches b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨j, hj⟩ := hbc
    refine Relation.ReflTransGen.head ⟨D.inverseIndex j, ?_⟩ ih
    rw [D.inverse_eq, ← hj]; simp

theorem reaches_step (j : Fin D.moveCount) (a : D.Object) : D.Reaches a (D.move j a) :=
  Relation.ReflTransGen.single ⟨j, rfl⟩

theorem invariant_reaches {a b : D.Object} (h : D.Reaches a b) : D.invariant a = D.invariant b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨j, hj⟩ := hbc
    rw [ih, ← hj, D.invariant_move]

theorem mem_orbit (a : D.Object) (y : Bits n) :
    y ∈ D.orbit a ↔ ∃ hy : y ∈ D.ground, D.Reaches a ⟨y, hy⟩ := by
  unfold FiniteScheme.orbit
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hy, h⟩; exact ⟨hy, hy, h⟩

theorem orbit_eq {a b : D.Object} (h : D.Reaches a b) : D.orbit a = D.orbit b := by
  ext y
  simp only [mem_orbit]
  constructor
  · rintro ⟨hy, h'⟩; exact ⟨hy, (reaches_symm D h).trans h'⟩
  · rintro ⟨hy, h'⟩; exact ⟨hy, h.trans h'⟩

theorem card_orbit_pos (a : D.Object) : 0 < (D.orbit a).card :=
  Finset.card_pos.mpr ⟨a.val, (mem_orbit D a a.val).mpr ⟨a.property, Relation.ReflTransGen.refl⟩⟩

theorem F_apply_mem (x : Bits n) (hx : x ∈ D.ground) (y : Bits n) :
    D.fixedProjector x y =
      if y ∈ D.orbit ⟨x, hx⟩ then ((D.orbit ⟨x, hx⟩).card : ℂ)⁻¹ else 0 := by
  unfold FiniteScheme.fixedProjector
  rw [dif_pos hx]
  by_cases hy : y ∈ D.ground
  · rw [dif_pos hy]
    by_cases hr : D.Reaches ⟨x, hx⟩ ⟨y, hy⟩
    · rw [if_pos hr, if_pos ((mem_orbit D _ y).mpr ⟨hy, hr⟩)]
    · rw [if_neg hr, if_neg]
      rintro h; obtain ⟨hy', h'⟩ := (mem_orbit D _ y).mp h; exact hr h'
  · rw [dif_neg hy, if_neg]
    rintro h; obtain ⟨hy', _⟩ := (mem_orbit D _ y).mp h; exact hy hy'

theorem F_apply_left (x : Bits n) (hx : x ∉ D.ground) (y : Bits n) : D.fixedProjector x y = 0 := by
  unfold FiniteScheme.fixedProjector; rw [dif_neg hx]

theorem F_apply_right (x y : Bits n) (hy : y ∉ D.ground) : D.fixedProjector x y = 0 := by
  unfold FiniteScheme.fixedProjector; split_ifs <;> rfl

theorem F_row_eq (x : Bits n) (hx : x ∈ D.ground) (y : Bits n) (hy : y ∈ D.ground)
    (h : D.Reaches ⟨x, hx⟩ ⟨y, hy⟩) (z : Bits n) :
    D.fixedProjector y z = D.fixedProjector x z := by
  rw [F_apply_mem D y hy, F_apply_mem D x hx, orbit_eq D (reaches_symm D h)]

theorem F_herm : D.fixedProjector.conjTranspose = D.fixedProjector := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hx : x ∈ D.ground
  · by_cases hy : y ∈ D.ground
    · rw [F_apply_mem D y hy, F_apply_mem D x hx]
      by_cases hr : D.Reaches ⟨x, hx⟩ ⟨y, hy⟩
      · rw [if_pos ((mem_orbit D _ y).mpr ⟨hy, hr⟩),
          if_pos ((mem_orbit D _ x).mpr ⟨hx, reaches_symm D hr⟩), orbit_eq D hr]
        simp
      · have h1 : y ∉ D.orbit ⟨x, hx⟩ := by
          rintro h; obtain ⟨_, h'⟩ := (mem_orbit D _ y).mp h; exact hr h'
        have h2 : x ∉ D.orbit ⟨y, hy⟩ := by
          rintro h; obtain ⟨_, h'⟩ := (mem_orbit D _ x).mp h; exact hr (reaches_symm D h')
        rw [if_neg h1, if_neg h2]; simp
    · rw [F_apply_left D y hy, F_apply_right D x y hy]; simp
  · rw [F_apply_right D y x hx, F_apply_left D x hx]; simp

theorem F_mul_F : D.fixedProjector * D.fixedProjector = D.fixedProjector := by
  ext x z
  rw [Matrix.mul_apply]
  by_cases hx : x ∈ D.ground
  · simp_rw [F_apply_mem D x hx, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    have : ∀ y ∈ D.orbit ⟨x, hx⟩, ((D.orbit ⟨x, hx⟩).card : ℂ)⁻¹ * D.fixedProjector y z =
        ((D.orbit ⟨x, hx⟩).card : ℂ)⁻¹ * D.fixedProjector x z := by
      intro y hy
      obtain ⟨hy', hr⟩ := (mem_orbit D _ y).mp hy
      rw [F_row_eq D x hx y hy' hr]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀, one_mul, F_apply_mem D x hx]
    exact_mod_cast (card_orbit_pos D _).ne'
  · simp [F_apply_left D x hx]

theorem F_mul_P (j : Fin D.moveCount) : D.fixedProjector * D.moveOperator j = D.fixedProjector := by
  ext x z
  rw [Matrix.mul_apply]
  simp_rw [P_apply]
  by_cases hz : z ∈ D.ground
  · simp only [dif_pos hz]
    rw [Finset.sum_eq_single (D.move j ⟨z, hz⟩).val]
    · rw [if_pos rfl, mul_one]
      by_cases hx : x ∈ D.ground
      · rw [F_apply_mem D x hx, F_apply_mem D x hx]
        have : (D.move j ⟨z, hz⟩).val ∈ D.orbit ⟨x, hx⟩ ↔ z ∈ D.orbit ⟨x, hx⟩ := by
          simp only [mem_orbit]
          constructor
          · rintro ⟨_, h⟩
            exact ⟨hz, h.trans (reaches_symm D (reaches_step D j ⟨z, hz⟩))⟩
          · rintro ⟨_, h⟩
            exact ⟨(D.move j ⟨z, hz⟩).property, h.trans (reaches_step D j ⟨z, hz⟩)⟩
        by_cases hm : z ∈ D.orbit ⟨x, hx⟩
        · rw [if_pos (this.mpr hm), if_pos hm]
        · rw [if_neg (fun h => hm (this.mp h)), if_neg hm]
      · rw [F_apply_left D x hx, F_apply_left D x hx]
    · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
    · simp
  · simp [hz, F_apply_right D x z hz]

theorem F_mul_G : D.fixedProjector * D.groundProjector = D.fixedProjector := by
  ext x z
  unfold FiniteScheme.groundProjector
  rw [Matrix.mul_diagonal]
  by_cases hz : z ∈ D.ground
  · simp [hz]
  · simp [hz, F_apply_right D x z hz]

theorem G_mul_F : D.groundProjector * D.fixedProjector = D.fixedProjector := by
  have := congrArg Matrix.conjTranspose (F_mul_G D)
  rwa [Matrix.conjTranspose_mul, F_herm, G_herm] at this

theorem F_mul_W : D.fixedProjector * D.walk = D.fixedProjector := by
  unfold FiniteScheme.walk
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, F_mul_G]
  simp_rw [F_mul_P]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hm : (D.moveCount : ℂ) ≠ 0 := by exact_mod_cast D.moves_nonempty.ne'
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm, one_smul, ← two_smul ℂ, smul_smul]
  norm_num

theorem W_mul_F : D.walk * D.fixedProjector = D.fixedProjector := by
  have := congrArg Matrix.conjTranspose (F_mul_W D)
  rwa [Matrix.conjTranspose_mul, F_herm, (walk_herm D).eq] at this

/-! ### Serial projector -/

theorem Pi_apply (p : Bits D.serialBits) (x y : Bits n) :
    D.serialProjector p x y = if x = y then (if x ∈ D.level p then 1 else 0) else 0 := by
  unfold FiniteScheme.serialProjector
  rw [Matrix.diagonal_apply]

theorem level_sub (p : Bits D.serialBits) (x : Bits n) (h : x ∈ D.level p) : x ∈ D.ground := by
  unfold FiniteScheme.level at h; exact (Finset.mem_filter.mp h).1

theorem Pi_herm (p : Bits D.serialBits) : (D.serialProjector p).conjTranspose = D.serialProjector p := by
  ext x y
  simp only [Matrix.conjTranspose_apply, Pi_apply]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

theorem Pi_mul_Pi (p : Bits D.serialBits) : D.serialProjector p * D.serialProjector p = D.serialProjector p := by
  unfold FiniteScheme.serialProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x; split_ifs <;> simp

theorem Pi_mul_G (p : Bits D.serialBits) : D.serialProjector p * D.groundProjector = D.serialProjector p := by
  unfold FiniteScheme.serialProjector FiniteScheme.groundProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x
  by_cases h : x ∈ D.level p
  · simp [h, level_sub D p x h]
  · simp [h]

theorem G_mul_Pi (p : Bits D.serialBits) : D.groundProjector * D.serialProjector p = D.serialProjector p := by
  have := congrArg Matrix.conjTranspose (Pi_mul_G D p)
  rwa [Matrix.conjTranspose_mul, Pi_herm, G_herm] at this

theorem Pi_mul_F (p : Bits D.serialBits) :
    D.serialProjector p * D.fixedProjector = D.fixedProjector * D.serialProjector p := by
  ext x y
  unfold FiniteScheme.serialProjector
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hx : x ∈ D.ground
  · rw [F_apply_mem D x hx]
    by_cases hy : y ∈ D.orbit ⟨x, hx⟩
    · obtain ⟨hy', hr⟩ := (mem_orbit D _ y).mp hy
      have hinv := invariant_reaches D hr
      have : x ∈ D.level p ↔ y ∈ D.level p := by
        unfold FiniteScheme.level
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, _, h⟩; exact ⟨hy', hy', by rw [← hinv]; exact h⟩
        · rintro ⟨_, _, h⟩; exact ⟨hx, hx, by rw [hinv]; exact h⟩
      by_cases hl : x ∈ D.level p
      · rw [if_pos hl, if_pos (this.mp hl)]; ring
      · rw [if_neg hl, if_neg (fun h => hl (this.mpr h))]; ring
    · simp [hy]
  · simp [F_apply_left D x hx]

/-! ### The non-fixed part of the walk -/

/-- `A = W - F`. -/
noncomputable def Aop : Matrix (Bits n) (Bits n) ℂ := D.walk - D.fixedProjector

/-- `P = G - F`, the projector onto the non-fixed valid subspace. -/
noncomputable def Pop : Matrix (Bits n) (Bits n) ℂ := D.groundProjector - D.fixedProjector

theorem G_mul_W : D.groundProjector * D.walk = D.walk := by
  unfold FiniteScheme.walk
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, G_mul_G]
  simp_rw [G_mul_P]

theorem Aop_herm : (Aop D).IsHermitian := by
  unfold Aop Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, (walk_herm D).eq, F_herm]

theorem Pop_herm : (Pop D).IsHermitian := by
  unfold Pop Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, G_herm, F_herm]

theorem Wpow_mul_F (k : ℕ) : D.walk ^ k * D.fixedProjector = D.fixedProjector := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, W_mul_F, ih]

theorem F_mul_Wpow (k : ℕ) : D.fixedProjector * D.walk ^ k = D.fixedProjector := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, F_mul_W]

theorem Aop_pow (k : ℕ) (hk : 1 ≤ k) : (Aop D) ^ k = D.walk ^ k - D.fixedProjector := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [Aop]
    · rw [pow_succ, ih h, Aop, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Wpow_mul_F,
        F_mul_W, F_mul_F, pow_succ]
      abel

theorem Pop_mul_Aop : Pop D * Aop D = Aop D := by
  unfold Pop Aop
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, G_mul_W, G_mul_F, F_mul_W, F_mul_F]
  abel

theorem Pop_mul_Pop : Pop D * Pop D = Pop D := by
  unfold Pop
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, G_mul_G, G_mul_F, F_mul_G, F_mul_F]
  abel

theorem F_mul_Pop : D.fixedProjector * Pop D = 0 := by
  unfold Pop
  rw [Matrix.mul_sub, F_mul_G, F_mul_F, sub_self]

/-- Real eigenvalues of the walk lie in `[0,1]`. -/
theorem eig_bounds (v : Bits n → ℂ) (hv0 : v ≠ 0) (t : ℝ) (hv : D.walk.mulVec v = (t : ℂ) • v) :
    0 ≤ t ∧ t ≤ 1 := by
  have hs := (Matrix.dotProduct_star_self_pos_iff (v := v)).mpr hv0
  rw [Complex.lt_def] at hs
  obtain ⟨hsre, hsim⟩ := hs
  simp only [Complex.zero_re, Complex.zero_im] at hsre hsim
  have h1 := (walk_psd D).re_dotProduct_nonneg v
  have h2 := (one_sub_walk_psd D).re_dotProduct_nonneg v
  rw [hv, dotProduct_smul] at h1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, dotProduct_sub, dotProduct_smul] at h2
  simp only [RCLike.re_to_complex, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re] at h1 h2
  rw [← hsim] at h1 h2
  constructor
  · nlinarith
  · nlinarith

theorem S_bdd : BddAbove (insert 0 D.nonfixedEigenvalues) := by
  refine ⟨1, ?_⟩
  rintro t ht
  rcases Set.mem_insert_iff.mp ht with h | h
  · rw [h]; norm_num
  · obtain ⟨v, hv0, _, _, hv⟩ := h
    exact (eig_bounds D v hv0 t hv).2

/-- The eigen-data of `A`. -/
theorem Aop_spec : Aop D = ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) *
    Matrix.diagonal (fun i => ((Aop_herm D).eigenvalues i : ℂ)) *
    star ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) := by
  conv_lhs => rw [(Aop_herm D).spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

theorem col_eigen (i : Bits n) :
    (Aop D).mulVec (fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i) =
      ((Aop_herm D).eigenvalues i : ℂ) •
        (fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i) := by
  set U : Matrix (Bits n) (Bits n) ℂ := ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ)
  have hAU : Aop D * U = U * Matrix.diagonal (fun i => ((Aop_herm D).eigenvalues i : ℂ)) := by
    conv_lhs => rw [Aop_spec D]
    rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
  funext x
  have := congrFun (congrFun hAU x) i
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [this, mul_comm]

theorem col_ne_zero (i : Bits n) :
    (fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (Unitary.coe_star_mul_self (Aop_herm D).eigenvectorUnitary) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have : ∀ x, ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i = 0 :=
    fun x => congrFun h x
  rw [Finset.sum_eq_zero (fun x _ => by rw [Matrix.star_apply, this x]; simp)] at h1
  exact zero_ne_one h1

theorem col_facts (i : Bits n) (hi : (Aop_herm D).eigenvalues i ≠ 0) :
    (Pop D).mulVec (fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i) =
      (fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i) ∧
    (Aop_herm D).eigenvalues i ∈ D.nonfixedEigenvalues := by
  set v : Bits n → ℂ := fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i
  set t := (Aop_herm D).eigenvalues i
  have hAv : (Aop D).mulVec v = (t : ℂ) • v := col_eigen D i
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast hi
  have hv_eq : v = (t : ℂ)⁻¹ • (Aop D).mulVec v := by
    rw [hAv, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hP : (Pop D).mulVec v = v := by
    conv_lhs => rw [hv_eq]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pop_mul_Aop, ← hv_eq]
  have hF : D.fixedProjector.mulVec v = 0 := by
    rw [← hP, Matrix.mulVec_mulVec, F_mul_Pop, Matrix.zero_mulVec]
  refine ⟨hP, v, col_ne_zero D i, ?_, hF, ?_⟩
  · intro x hx
    have h1 := congrFun hP x
    rw [Pop, Matrix.sub_mulVec, hF, sub_zero] at h1
    rw [← h1]
    simp only [Matrix.mulVec, dotProduct, G_apply]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hxy : x = y
    · subst hxy; simp [hx]
    · simp [hxy]
  · have : D.walk = Aop D + D.fixedProjector := by unfold Aop; abel
    rw [this, Matrix.add_mulVec, hAv, hF, add_zero]

/-! ### Loewner bounds -/

noncomputable abbrev Uop : Matrix (Bits n) (Bits n) ℂ :=
  ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ)

noncomputable abbrev lam (i : Bits n) : ℝ := (Aop_herm D).eigenvalues i

theorem U_star_U : star (Uop D) * Uop D = 1 := Unitary.coe_star_mul_self _

theorem U_U_star : Uop D * star (Uop D) = 1 := Unitary.coe_mul_star_self _

theorem conj_mul (d e : Bits n → ℂ) :
    (Uop D * Matrix.diagonal d * star (Uop D)) * (Uop D * Matrix.diagonal e * star (Uop D)) =
      Uop D * Matrix.diagonal (fun i => d i * e i) * star (Uop D) := by
  calc _ = Uop D * Matrix.diagonal d * (star (Uop D) * Uop D) * Matrix.diagonal e * star (Uop D) := by
          simp only [mul_assoc]
    _ = _ := by rw [U_star_U, mul_one, mul_assoc (Uop D), Matrix.diagonal_mul_diagonal]

theorem Aop_pow_spec (k : ℕ) :
    (Aop D) ^ k = Uop D * Matrix.diagonal (fun i => ((lam D i : ℂ)) ^ k) * star (Uop D) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    rw [show (Matrix.diagonal fun _ : Bits n => (1 : ℂ)) = 1 from rfl, mul_one, U_U_star]
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => rw [Aop_spec D]
    rw [conj_mul]
    simp only [pow_succ]

theorem conj_psd (d : Bits n → ℂ) (hd : ∀ i, 0 ≤ d i) :
    (Uop D * Matrix.diagonal d * star (Uop D)).PosSemidef := by
  have := (Matrix.posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same (Uop D)
  rwa [← Matrix.star_eq_conjTranspose] at this

noncomputable abbrev dq (i : Bits n) : ℂ := if lam D i = 0 then 0 else 1

noncomputable abbrev Qop : Matrix (Bits n) (Bits n) ℂ :=
  Uop D * Matrix.diagonal (dq D) * star (Uop D)

theorem Pop_mul_Udq : Pop D * (Uop D * Matrix.diagonal (dq D)) = Uop D * Matrix.diagonal (dq D) := by
  ext x i
  rw [← mul_assoc, Matrix.mul_diagonal, Matrix.mul_diagonal]
  by_cases hi : lam D i = 0
  · simp [dq, hi]
  · have h := congrFun (col_facts D i hi).1 x
    simp only [Matrix.mulVec, dotProduct] at h
    rw [Matrix.mul_apply, h]

theorem Pop_mul_Q : Pop D * Qop D = Qop D := by
  unfold Qop
  rw [← mul_assoc, Pop_mul_Udq]

theorem Q_herm : (Qop D).conjTranspose = Qop D := by
  unfold Qop
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, mul_assoc]
  congr 1; congr 1; congr 1
  funext i
  show star (dq D i) = dq D i
  unfold dq; split_ifs <;> simp

theorem Q_mul_Pop : Qop D * Pop D = Qop D := by
  have := congrArg Matrix.conjTranspose (Pop_mul_Q D)
  rwa [Matrix.conjTranspose_mul, Q_herm, (Pop_herm D).eq] at this

theorem one_sub_Q_psd : (1 - Qop D).PosSemidef := by
  have : 1 - Qop D = Uop D * Matrix.diagonal (fun i => 1 - dq D i) * star (Uop D) := by
    unfold Qop
    rw [← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.sub_mul, ← U_U_star D, Matrix.diagonal_one,
      mul_one]
  rw [this]
  refine conj_psd D _ (fun i => ?_)
  simp only [dq]; split_ifs <;> simp

theorem Pop_sub_Q_psd : (Pop D - Qop D).PosSemidef := by
  have h : Pop D - Qop D = (Pop D).conjTranspose * (1 - Qop D) * Pop D := by
    rw [(Pop_herm D).eq, Matrix.mul_sub, Matrix.sub_mul, mul_one, Pop_mul_Pop, Pop_mul_Q, Q_mul_Pop]
  rw [h]
  exact (one_sub_Q_psd D).conjTranspose_mul_mul_same _

/-- `s = 1 - gap`. -/
noncomputable abbrev sgap : ℝ := sSup (insert 0 D.nonfixedEigenvalues)

theorem sgap_nonneg : 0 ≤ sgap D := le_csSup (S_bdd D) (Set.mem_insert 0 _)

theorem lam_bounds (i : Bits n) (hi : lam D i ≠ 0) : 0 ≤ lam D i ∧ lam D i ≤ sgap D := by
  have hmem := (col_facts D i hi).2
  refine ⟨?_, le_csSup (S_bdd D) (Set.mem_insert_of_mem 0 hmem)⟩
  obtain ⟨v, hv0, _, _, hv⟩ := hmem
  exact (eig_bounds D v hv0 _ hv).1

theorem Apow_psd (r : ℕ) : ((Aop D) ^ (2 * r)).PosSemidef := by
  have h : (Aop D) ^ (2 * r) = ((Aop D) ^ r).conjTranspose * (Aop D) ^ r := by
    rw [Matrix.conjTranspose_pow, (Aop_herm D).eq, ← pow_add]; ring_nf
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _

theorem main_bound (r : ℕ) (hr : 1 ≤ r) :
    (((sgap D ^ (2 * r) : ℝ) : ℂ) • Pop D - (Aop D) ^ (2 * r)).PosSemidef := by
  set c : ℝ := sgap D ^ (2 * r)
  have hc : 0 ≤ c := pow_nonneg (sgap_nonneg D) _
  have hcC : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
  have h2 : ((c : ℂ) • Qop D - (Aop D) ^ (2 * r)) =
      Uop D * Matrix.diagonal (fun i => (((if lam D i = 0 then 0 else c - lam D i ^ (2 * r)) : ℝ) : ℂ))
        * star (Uop D) := by
    have e1 : (c : ℂ) • Qop D =
        Uop D * Matrix.diagonal (fun i => (c : ℂ) * dq D i) * star (Uop D) := by
      unfold Qop
      rw [show (fun i => (c : ℂ) * dq D i) = (c : ℂ) • dq D from rfl, Matrix.diagonal_smul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [e1, Aop_pow_spec, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 1; congr 1; congr 1; funext i
    simp only [dq]
    by_cases hi : lam D i = 0
    · rw [if_pos hi, if_pos hi, hi]
      have : 2 * r ≠ 0 := by omega
      simp [this]
    · rw [if_neg hi, if_neg hi]; push_cast; ring
  have h3 : (c : ℂ) • Pop D - (Aop D) ^ (2 * r) =
      (c : ℂ) • (Pop D - Qop D) + ((c : ℂ) • Qop D - (Aop D) ^ (2 * r)) := by
    rw [smul_sub]; abel
  rw [h3, h2]
  refine ((Pop_sub_Q_psd D).smul hcC).add (conj_psd D _ (fun i => ?_))
  have : (0 : ℝ) ≤ (if lam D i = 0 then 0 else c - lam D i ^ (2 * r)) := by
    split_ifs with hi
    · rfl
    · obtain ⟨h0, h1⟩ := lam_bounds D i hi
      have := pow_le_pow_left₀ h0 h1 (2 * r)
      linarith
  exact_mod_cast this

/-! ### Traces against density matrices -/

theorem trace_mul_nonneg {X ρ : Matrix (Bits n) (Bits n) ℂ} (hX : X.PosSemidef)
    (hρ : ρ.PosSemidef) : 0 ≤ ((X * ρ).trace).re := by
  obtain ⟨V, μ, hspec, hμ⟩ : ∃ (V : Matrix (Bits n) (Bits n) ℂ) (μ : Bits n → ℂ),
      ρ = V * Matrix.diagonal μ * star V ∧ ∀ i, 0 ≤ μ i := by
    refine ⟨(hρ.1.eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ),
      fun i => (hρ.1.eigenvalues i : ℂ), ?_, fun i => ?_⟩
    · conv_lhs => rw [hρ.1.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply]
      rfl
    · show (0 : ℂ) ≤ ((hρ.1.eigenvalues i : ℝ) : ℂ)
      exact_mod_cast hρ.eigenvalues_nonneg i
  have ht : (X * ρ).trace = ((star V * X * V) * Matrix.diagonal μ).trace := by
    rw [hspec, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc]
  have hpsd : (star V * X * V).PosSemidef := by
    have := hX.conjTranspose_mul_mul_same V
    rwa [← Matrix.star_eq_conjTranspose] at this
  have h0 : 0 ≤ (X * ρ).trace := by
    rw [ht, Matrix.trace]
    apply Finset.sum_nonneg
    intro i _
    simp only [Matrix.diag, Matrix.mul_diagonal]
    exact mul_nonneg hpsd.diag_nonneg (hμ i)
  exact (Complex.nonneg_iff.mp h0).1

/-! ### Assembly -/

theorem one_sub_Pi_psd (p : Bits D.serialBits) : (1 - D.serialProjector p).PosSemidef := by
  have : 1 - D.serialProjector p = Matrix.diagonal (fun x => if x ∈ D.level p then 0 else 1) := by
    ext x y
    rw [Matrix.sub_apply, Pi_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; split_ifs <;> simp
    · simp [h]
  rw [this, Matrix.posSemidef_diagonal_iff]
  intro x; split_ifs <;> simp

theorem Pi_conj_psd (p : Bits D.serialBits) {Z : Matrix (Bits n) (Bits n) ℂ} (hZ : Z.PosSemidef) :
    (D.serialProjector p * Z * D.serialProjector p).PosSemidef := by
  have := hZ.conjTranspose_mul_mul_same (D.serialProjector p)
  rwa [Pi_herm] at this

theorem gap_eq : 1 - D.gap = sgap D := by unfold FiniteScheme.gap; ring

theorem lemma34 (p : Bits D.serialBits) (r : ℕ) (hr : 1 ≤ r)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    D.acceptedWeight p ρ ≤ D.acceptance p r ρ ∧
    D.acceptance p r ρ ≤ D.acceptedWeight p ρ +
      (1 - D.acceptedWeight p ρ) * (1 - D.gap) ^ (2 * r) := by
  set S := D.serialProjector p with hS
  set F := D.fixedProjector with hF
  set X := S * Aop D ^ (2 * r) * S with hX
  set c : ℝ := sgap D ^ (2 * r) with hcdef
  have hc : 0 ≤ c := pow_nonneg (sgap_nonneg D) _
  have hW : D.walk ^ (2 * r) = Aop D ^ (2 * r) + F := by
    rw [Aop_pow D (2 * r) (by omega)]; abel
  have hSFS : S * F * S = S * F := by
    rw [mul_assoc, ← Pi_mul_F, ← mul_assoc, Pi_mul_Pi]
  have hE : D.verifyEffect p r = X + S * F := by
    unfold FiniteScheme.verifyEffect
    rw [hW, Matrix.mul_add, Matrix.add_mul, hSFS]
  have haw : D.acceptedWeight p ρ = (((S * F) * ρ).trace).re := rfl
  have hacc : D.acceptance p r ρ = ((X * ρ).trace).re + D.acceptedWeight p ρ := by
    unfold FiniteScheme.acceptance born
    rw [hE, Matrix.add_mul, Matrix.trace_add, Complex.add_re, haw]
  have hT0 : 0 ≤ ((X * ρ).trace).re := trace_mul_nonneg (Pi_conj_psd D p (Apow_psd D r)) hρ
  have hY := trace_mul_nonneg (Pi_conj_psd D p (main_bound D r hr)) hρ
  have hYeq : S * ((c : ℂ) • Pop D - Aop D ^ (2 * r)) * S = (c : ℂ) • (S - S * F) - X := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Pop, Matrix.mul_sub,
      Matrix.sub_mul, Pi_mul_G, Pi_mul_Pi, hSFS]
  rw [hYeq, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.sub_mul, Matrix.trace_sub, smul_eq_mul, Complex.re_ofReal_mul, Complex.sub_re] at hY
  have hSρ : ((S * ρ).trace).re ≤ 1 := by
    have := trace_mul_nonneg (one_sub_Pi_psd D p) hρ
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, htrace] at this
    simp only [Complex.one_re] at this
    linarith
  rw [gap_eq, ← hcdef, hacc, ← haw] at *
  constructor
  · linarith
  · nlinarith

end LA3
end InvariantMoneySecurity.Decomposition

open InvariantMoneySecurity.Decomposition

theorem solution {n : ℕ} (D : FiniteScheme n)
    (p : Bits D.serialBits) (r : ℕ) (hr : 1 ≤ r)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    D.acceptedWeight p ρ ≤ D.acceptance p r ρ ∧
    D.acceptance p r ρ ≤ D.acceptedWeight p ρ +
      (1 - D.acceptedWeight p ρ) * (1 - D.gap) ^ (2 * r) :=
  LA3.lemma34 D p r hr ρ hρ htrace
