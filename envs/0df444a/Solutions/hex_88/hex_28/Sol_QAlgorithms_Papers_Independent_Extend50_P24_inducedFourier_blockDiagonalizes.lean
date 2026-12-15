-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P24.inducedFourier_blockDiagonalizes
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:25:37.688108+00:00
-- url     : https://prove2.me/submissions/34acdd88-7a18-46cc-8ade-8fcccf63b625

import Definitions.hex_39.hex_41.Def_QAlgorithms_Papers_Independent_Extend50_P24

noncomputable section

open scoped Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Extend50.P24

attribute [local instance] Classical.propDecidable

namespace IndFourierAux

lemma rho_conjTranspose {G : Type*} [Group G] [Fintype G] (D : FourierData G)
    (l : Fin D.labels) (h : G) : (D.rho l h)ᴴ = D.rho l h⁻¹ := by
  have hu := D.unitary l h
  rw [Matrix.mem_unitaryGroup_iff'] at hu
  calc (D.rho l h)ᴴ = (D.rho l h)ᴴ * (D.rho l h * D.rho l h⁻¹) := by
        rw [← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    _ = D.rho l h⁻¹ := by
        rw [← Matrix.mul_assoc]
        change star (D.rho l h) * D.rho l h * _ = _
        rw [hu, Matrix.one_mul]

lemma sqrt_conj (x : ℝ) : (starRingEnd ℂ) ((Real.sqrt x : ℝ) : ℂ) = ((Real.sqrt x : ℝ) : ℂ) :=
  Complex.conj_ofReal _

/-- Left regular action matrix. -/
def leftReg {G : Type*} [Group G] (g : G) : Matrix G G ℂ :=
  fun k k' => if k = g * k' then 1 else 0

lemma leftReg_mulVec {G : Type*} [Group G] [Fintype G] (g : G) (w : G → ℂ) :
    (leftReg g).mulVec w = fun k => w (g⁻¹ * k) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, leftReg, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (g⁻¹ * k)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h; apply hb; rw [h]; group
  · simp

lemma fourier_leftReg {G : Type*} [Group G] [Fintype G] (D : FourierData G) (g : G)
    (w : G → ℂ) (z : FourierIndex D) :
    (groupFourier D).mulVec ((leftReg g).mulVec w) z =
      ∑ i : Fin (D.dimension z.1),
        D.rho z.1 g z.2.1 i * (groupFourier D).mulVec w ⟨z.1, (i, z.2.2)⟩ := by
  rw [leftReg_mulVec]
  obtain ⟨l, a, b⟩ := z
  simp only [Matrix.mulVec, dotProduct, groupFourier]
  set c : ℂ := ((Real.sqrt ((D.dimension l : ℝ) / Fintype.card G) : ℝ) : ℂ)
  rw [Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ (fun k => c * D.rho l (g * k) a b * w k)
    (fun k => by simp)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma embed_intertwines {G C : Type*} [Group G] [Fintype G] [Fintype C]
    (H : Subgroup G) [Fintype H] (T : LeftTransversal H C)
    (D : FourierData H) (sigma : Fin D.labels) (u : Fin (D.dimension sigma)) (g : G) :
    inducedEmbedding H T D sigma u * inducedAction H T D sigma g =
      leftReg g * inducedEmbedding H T D sigma u := by
  ext k y
  set c : ℂ := ((Real.sqrt ((D.dimension sigma : ℝ) / Fintype.card H) : ℝ) : ℂ) with hc
  have hcc : (starRingEnd ℂ) c = c := sqrt_conj _
  -- RHS
  have hR : (leftReg g * inducedEmbedding H T D sigma u) k y =
      inducedEmbedding H T D sigma u (g⁻¹ * k) y := by
    rw [Matrix.mul_apply]
    simp only [leftReg, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (g⁻¹ * k)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h; apply hb; rw [h]; group
    · simp
  rw [hR]
  obtain ⟨⟨t, h⟩, rfl⟩ := T.coordinates.surjective k
  set q := T.coordinates.symm (g * T.representative y.1) with hq
  have hgq : g * T.representative y.1 = T.representative q.1 * (q.2 : G) := by
    rw [← T.product, hq]; simp
  -- LHS
  rw [Matrix.mul_apply]
  simp only [inducedEmbedding, inducedAction, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single t]
  swap
  · intro b _ hb; simp [Ne.symm hb]
  swap
  · simp
  simp only [if_true]
  rw [← hq]
  by_cases htq : t = q.1
  · simp only [htq, if_true]
    have hcoord : T.coordinates.symm (g⁻¹ * T.coordinates (q.1, h)) =
        (y.1, q.2⁻¹ * h) := by
      rw [Equiv.symm_apply_eq, T.product, T.product]
      have : T.representative q.1 = g * T.representative y.1 * (q.2 : G)⁻¹ := by
        rw [hgq]; group
      rw [this]; simp; group
    rw [hcoord]
    simp only [if_true, groupFourier, map_mul]
    have key : ∑ a : Fin (D.dimension sigma),
        star (D.rho sigma h a u) * D.rho sigma q.2 a y.2 =
        star ((D.rho sigma q.2⁻¹ * D.rho sigma h) y.2 u) := by
      have hm : (D.rho sigma h)ᴴ * D.rho sigma q.2 =
          (D.rho sigma q.2⁻¹ * D.rho sigma h)ᴴ := by
        rw [← map_mul, rho_conjTranspose, rho_conjTranspose, ← map_mul]; congr 1; group
      have h1 := congrFun (congrFun hm u) y.2
      rw [Matrix.mul_apply] at h1
      simpa [Matrix.conjTranspose_apply] using h1
    simp only [star_mul']
    rw [← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · simp only [if_neg htq, Finset.sum_const_zero]
    have hne : (T.coordinates.symm (g⁻¹ * T.coordinates (t, h))).1 ≠ y.1 := by
      intro hy
      apply htq
      set p := T.coordinates.symm (g⁻¹ * T.coordinates (t, h)) with hp
      have e1 : g⁻¹ * T.coordinates (t, h) = T.representative y.1 * (p.2 : G) := by
        rw [← hy, ← T.product, hp]; simp
      have e2 : T.coordinates (t, h) = T.coordinates (q.1, q.2 * p.2) := by
        rw [T.product q.1, Subgroup.coe_mul, ← mul_assoc, ← hgq, mul_assoc, ← e1]; group
      have := congrArg Prod.fst (T.coordinates.injective e2)
      simpa using this
    rw [if_neg hne]

end IndFourierAux

open IndFourierAux in
theorem solution
    {G C : Type*} [Group G] [Fintype G] [Fintype C]
    (H : Subgroup G) [Fintype H] (T : LeftTransversal H C)
    (DG : FourierData G) (DH : FourierData H)
    (hG : IsUnitaryBetween (groupFourier DG))
    (hH : IsUnitaryBetween (groupFourier DH))
    (sigma : Fin DH.labels) (u : Fin (DH.dimension sigma)) :
    let M := inducedFourier H T DG DH sigma u
    Mᴴ * M = 1 ∧
    ∀ g (v : EuclideanSpace ℂ (C × Fin (DH.dimension sigma))),
      applyMatrix M (QAlgorithms.act (inducedAction H T DH sigma g) v) =
        fourierAction DG g (applyMatrix M v) := by
  intro M
  set E := inducedEmbedding H T DH sigma u with hE
  have hM : M = groupFourier DG * E := rfl
  constructor
  · rw [hM, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (groupFourier DG),
      hG.1, Matrix.one_mul]
    ext x y
    rw [Matrix.mul_apply, ← T.coordinates.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, hE, inducedEmbedding, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single x.1]
    swap
    · intro b _ hb; simp [hb]
    swap
    · simp
    simp only [if_true, star_trivial]
    have h2 := congrFun (congrFun hH.2 ⟨sigma, (x.2, u)⟩) ⟨sigma, (y.2, u)⟩
    rw [Matrix.mul_apply] at h2
    by_cases hxy : x.1 = y.1
    · have : ∑ h : H, star (star (groupFourier DH ⟨sigma, (x.2, u)⟩ h)) *
          star (groupFourier DH ⟨sigma, (y.2, u)⟩ h) =
          ∑ h : H, groupFourier DH ⟨sigma, (x.2, u)⟩ h *
            (groupFourier DH)ᴴ h ⟨sigma, (y.2, u)⟩ := by
        refine Finset.sum_congr rfl fun h _ => ?_
        simp [Matrix.conjTranspose_apply]
      simp only [if_pos hxy]
      rw [this, h2]
      by_cases hx2 : x.2 = y.2
      · have : x = y := Prod.ext hxy hx2
        subst this; simp
      · have hxy' : x ≠ y := fun h => hx2 (by rw [h])
        rw [Matrix.one_apply_ne hxy', Matrix.one_apply_ne]
        intro h
        apply hx2
        have := congrArg (fun z : FourierIndex DH => z) h
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h
        exact h.1
    · have hxy' : x ≠ y := fun h => hxy (by rw [h])
      rw [Matrix.one_apply_ne hxy']
      simp [hxy]
  · intro g v
    have hmv : ∀ w, applyMatrix M w = WithLp.toLp 2 ((groupFourier DG).mulVec (E.mulVec (WithLp.ofLp w))) := by
      intro w; simp [applyMatrix, hM, Matrix.mulVec_mulVec]
    rw [hmv, hmv]
    simp only [QAlgorithms.act, WithLp.ofLp_toLp, hE]
    ext z
    simp only [fourierAction, WithLp.ofLp_toLp]
    have key : (inducedEmbedding H T DH sigma u).mulVec
        ((inducedAction H T DH sigma g).mulVec (WithLp.ofLp v)) =
        (leftReg g).mulVec ((inducedEmbedding H T DH sigma u).mulVec (WithLp.ofLp v)) := by
      rw [Matrix.mulVec_mulVec, embed_intertwines, ← Matrix.mulVec_mulVec]
    rw [key, fourier_leftReg]
