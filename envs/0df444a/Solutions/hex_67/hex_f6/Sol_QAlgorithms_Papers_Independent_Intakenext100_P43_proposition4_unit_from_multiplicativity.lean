-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P43.proposition4_unit_from_multiplicativity
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-19T14:11:05.324169+00:00
-- url     : https://prove2.me/submissions/9305b1b5-180a-44bc-a9f8-67b63bb4fd24

import Definitions.hex_2d.hex_3a.Def_QAlgorithms_Papers_Independent_Intakenext100_P43

open QAlgorithms QAlgorithms.Papers QAlgorithms.Papers.Independent QAlgorithms.Papers.Independent.Intakenext100 QAlgorithms.Papers.Independent.Intakenext100.P43
open CategoryTheory CategoryTheory.Limits

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

universe u v w


variable {C : Type u} [Category.{v} C]

variable [CartesianMonoidalCategory C]

namespace P2MHole01_ae3f9cc4
theorem solution {C : Type u} [inst : Category.{v, u} C] [inst_1 : CartesianMonoidalCategory C]
  (S : CoverTheory) {U B : C} (j : U ⟶ B) (hj : S.covers j) (K : CechData j) (G : C) [inst_2 : GrpObj G]
  (g : K.pairSpace ⟶ G) (hgamma : SatisfiesGamma K G g) :
  cechDiagonal K ≫ g = lift (cechDiagonal K ≫ g) (cechDiagonal K ≫ g) ≫ MonObj.mul := by
  have hd1 : cechDiagonal K ≫ K.first = 𝟙 U := by simp [cechDiagonal]
  have hd2 : cechDiagonal K ≫ K.second = 𝟙 U := by simp [cechDiagonal]
  have hdQ : cechDiagonal K ≫ K.second = cechDiagonal K ≫ K.first := by simp [cechDiagonal]
  let diagQ : U ⟶ K.tripleSpace := K.tripleSquare.lift (cechDiagonal K) (cechDiagonal K) hdQ
  have h_pair01 : diagQ ≫ K.pair01 = cechDiagonal K := by simp [diagQ]
  have h_pair12 : diagQ ≫ K.pair12 = cechDiagonal K := by simp [diagQ]
  have h_skip0 : cechSkip K ≫ K.first = K.pair01 ≫ K.first := by simp [cechSkip]
  have h_skip1 : cechSkip K ≫ K.second = K.pair12 ≫ K.second := by simp [cechSkip]
  have h_sf : (diagQ ≫ cechSkip K) ≫ K.first = (cechDiagonal K) ≫ K.first := by
    rw [Category.assoc, h_skip0, ← Category.assoc, h_pair01]
  have h_ss : (diagQ ≫ cechSkip K) ≫ K.second = (cechDiagonal K) ≫ K.second := by
    rw [Category.assoc, h_skip1, ← Category.assoc, h_pair12]
  have h_skip_diag : diagQ ≫ cechSkip K = cechDiagonal K := K.square.hom_ext h_sf h_ss
  have h_pair01g : diagQ ≫ (K.pair01 ≫ g) = cechDiagonal K ≫ g := by rw [← Category.assoc, h_pair01]
  have h_pair12g : diagQ ≫ (K.pair12 ≫ g) = cechDiagonal K ≫ g := by rw [← Category.assoc, h_pair12]
  have hLHS : diagQ ≫ (lift (K.pair01 ≫ g) (K.pair12 ≫ g) ≫ MonObj.mul) =
      lift (cechDiagonal K ≫ g) (cechDiagonal K ≫ g) ≫ MonObj.mul := by
    calc
      diagQ ≫ (lift (K.pair01 ≫ g) (K.pair12 ≫ g) ≫ MonObj.mul) =
          (diagQ ≫ lift (K.pair01 ≫ g) (K.pair12 ≫ g)) ≫ MonObj.mul := by rw [← Category.assoc]
      _ = (lift (diagQ ≫ (K.pair01 ≫ g)) (diagQ ≫ (K.pair12 ≫ g))) ≫ MonObj.mul := by rw [comp_lift]
      _ = lift (cechDiagonal K ≫ g) (cechDiagonal K ≫ g) ≫ MonObj.mul := by
        rw [h_pair01g, h_pair12g]
  have hRHS : diagQ ≫ (cechSkip K ≫ g) = cechDiagonal K ≫ g := by
    rw [← Category.assoc, h_skip_diag]
  calc
    cechDiagonal K ≫ g = diagQ ≫ (cechSkip K ≫ g) := by rw [← hRHS]
    _ = diagQ ≫ (lift (K.pair01 ≫ g) (K.pair12 ≫ g) ≫ MonObj.mul) := by
      rw [← congrArg (fun (f : K.tripleSpace ⟶ G) => diagQ ≫ f) hgamma]
    _ = lift (cechDiagonal K ≫ g) (cechDiagonal K ≫ g) ≫ MonObj.mul := by rw [hLHS]
end P2MHole01_ae3f9cc4

/-- Step 1: multiplicativity (gamma) evaluated at the triple diagonal gives
idempotence of the diagonal map: `d ≫ g = lift (d ≫ g) (d ≫ g) ≫ MonObj.mul` -/
theorem p2m_step1_mult_at_triple
    (S : CoverTheory (C := C)) {U B : C} (j : U ⟶ B)
    (hj : S.covers j) (K : CechData j) (G : C) [GrpObj G]
    (g : K.pairSpace ⟶ G) (hgamma : SatisfiesGamma K G g) :
    cechDiagonal K ≫ g =
      lift (cechDiagonal K ≫ g) (cechDiagonal K ≫ g) ≫ MonObj.mul := by
  (first | exact P2MHole01_ae3f9cc4.solution S j hj K G g hgamma | (apply P2MHole01_ae3f9cc4.solution <;> assumption))

namespace P2MHole02_9714fdf5
open scoped MonObj

/-- A multiplicative map out of a group object that is idempotent
on the diagonal (`m * m = m`) is the constant-one map. -/
theorem solution {C : Type u} [inst : Category.{v, u} C] [inst_1 : CartesianMonoidalCategory C]
  {G T : C} [inst_2 : GrpObj G] (m : T ⟶ G) (h : lift m m ≫ MonObj.mul = m) : m = toUnit T ≫ MonObj.one := by
  have hm : m * m = m := h
  have goal_one : toUnit T ≫ MonObj.one (X := G) = (1 : T ⟶ G) := by
    simp [Hom.one_def]
  calc
    m = m * 1 := by rw [mul_one]
    _ = m * (m * m⁻¹) := by rw [← mul_inv_cancel m]
    _ = (m * m) * m⁻¹ := by rw [mul_assoc]
    _ = m * m⁻¹ := by rw [hm]
    _ = 1 := by rw [mul_inv_cancel m]
    _ = toUnit T ≫ MonObj.one (X := G) := by rw [goal_one.symm]
end P2MHole02_9714fdf5

-- riskiest
/-- Step 2: in an internal group, an idempotent generalized element
`m` with `m·m = m` is the unit: `m = toUnit T ≫ MonObj.one` -/
theorem p2m_step2_idem_is_unit
    {G T : C} [GrpObj G] (m : T ⟶ G)
    (h : lift m m ≫ MonObj.mul = m) :
    m = toUnit T ≫ MonObj.one := by
  (first | exact P2MHole02_9714fdf5.solution m h | (apply P2MHole02_9714fdf5.solution <;> assumption))

/-- Proposition 4, PDF p. 18: multiplicativity implies the diagonal
unit law. The input is a raw map satisfying gamma, not a transition
data that already includes eta. The five cover axioms are explicit. -/
theorem solution
    (S : CoverTheory (C := C)) {U B : C} (j : U ⟶ B)
    (hj : S.covers j) (K : CechData j) (G : C) [GrpObj G]
    (g : K.pairSpace ⟶ G) (hgamma : SatisfiesGamma K G g) :
    cechDiagonal K ≫ g = toUnit U ≫ MonObj.one (X := G) := by
  exact p2m_step2_idem_is_unit (cechDiagonal K ≫ g)
    (p2m_step1_mult_at_triple S j hj K G g hgamma).symm
