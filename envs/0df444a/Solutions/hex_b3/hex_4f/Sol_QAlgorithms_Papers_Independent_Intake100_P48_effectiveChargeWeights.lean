-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P48.effectiveChargeWeights
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T10:35:12.199318+00:00
-- url     : https://prove2.me/submissions/65d26420-9165-4f20-84e8-50d2271a4625

import Definitions.hex_40.hex_47.Def_QAlgorithms_Papers_Independent_Intake100_P48
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P48

open Filter

open scoped Topology ComplexConjugate

attribute [local instance] Classical.propDecidable

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace Charge
open Matrix Finset Real
open scoped ComplexOrder
variable (f : FusionData A)
set_option maxHeartbeats 1600000
lemma punct (a : A) : punctureProbability f a = f.dim a ^ 2 / totalDimension f.dim ^ 2 := by
  simp [punctureProbability,vacuumCycle,Complex.normSq_apply,sq]
lemma pos : 0 < totalDimension f.dim := by
  apply Real.sqrt_pos.mpr
  exact sum_pos (fun i _ => pow_pos (f.dim_pos i) _) ⟨f.vacuum, mem_univ _⟩

lemma mass : ∑ a, punctureProbability f a = 1 := by
  have hp := pos f
  simp_rw [punct]
  rw [← Finset.sum_div,show ∑ a, f.dim a ^ 2 = totalDimension f.dim ^ 2 from
    (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm,div_self (by positivity)]

lemma pairSum (a b : A) (g : A → ℝ) :
    ∑ i : PairFusionBasis f a b, g i.1 = ∑ c, (f.mult a b c:ℝ) * g c := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  simp

lemma triSum (a b c : A) (g : A → ℝ) :
    ∑ i : TripleFusionBasis f a b c, g i.2.2.1 =
    ∑ x, (f.mult a b x:ℝ) * ∑ y, (f.mult x c y:ℝ) * g y := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_sigma]
  simp only [pairSum f x c]
  simp

lemma pair (a b c : A) : fusionProbability f a b c =
    (f.mult a b c:ℝ) * f.dim c / (f.dim a * f.dim b) := by
  unfold fusionProbability quantumTrace chargeProjector
  simp only [diagonal_apply_eq,one_apply_eq,Complex.one_re,mul_one]
  rw [pairSum f a b (fun i => f.dim i * (if i = c then (1:ℂ) else 0).re),
      pairSum f a b f.dim,f.dim_character]
  simp [apply_ite Complex.re]

lemma triChar (a b c : A) :
    ∑ x, (f.mult a b x:ℝ) * ∑ y, (f.mult x c y:ℝ) * f.dim y =
      f.dim a * f.dim b * f.dim c := by
  simp_rw [f.dim_character,← mul_assoc]
  rw [← sum_mul,f.dim_character]

lemma tri (a b c d : A) : tripleFusionProbability f a b c d =
    (∑ x, (f.mult a b x:ℝ) * (f.mult x c d:ℝ)) * f.dim d /
      (f.dim a * f.dim b * f.dim c) := by
  unfold tripleFusionProbability quantumTrace chargeProjector
  simp only [diagonal_apply_eq,one_apply_eq,Complex.one_re,mul_one]
  rw [triSum f a b c (fun i => f.dim i * (if i = d then (1:ℂ) else 0).re),
      triSum f a b c f.dim,triChar]
  simp [apply_ite Complex.re,Finset.sum_mul,mul_assoc]

lemma norm2 (a b : A) : ∑ c, fusionProbability f a b c = 1 := by
  simp_rw [pair]
  rw [← Finset.sum_div,f.dim_character,div_self (mul_pos (f.dim_pos _) (f.dim_pos _)).ne']

lemma norm3 (a b c : A) : ∑ d, tripleFusionProbability f a b c d = 1 := by
  simp_rw [tri]
  rw [← Finset.sum_div]
  simp only [Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [triChar,← mul_assoc,div_self (mul_pos (mul_pos (f.dim_pos _) (f.dim_pos _)) (f.dim_pos _)).ne']

end Charge

theorem solution (f : FusionData A) :
    0 < totalDimension f.dim ∧
    (∑ a, punctureProbability f a) = 1 ∧
    (∀ a, punctureProbability f a = f.dim a ^ 2 / totalDimension f.dim ^ 2) ∧
    (∀ a b, (∑ c, fusionProbability f a b c) = 1 ∧
      ∀ c, fusionProbability f a b (f.dual c) =
        (vacuumMultiplicityThree f a b c : ℝ) * f.dim c / (f.dim a * f.dim b)) ∧
    (∀ a b c, (∑ d, tripleFusionProbability f a b c d) = 1 ∧
      ∀ d, tripleFusionProbability f a b c (f.dual d) =
        (vacuumMultiplicityFour f a b c d : ℝ) * f.dim d /
          (f.dim a * f.dim b * f.dim c)) ∧
    (∑ a, ∑ b, ∑ c, jointThree f a b c) = 1 ∧
    (∀ a b c, jointThree f a b c =
      (vacuumMultiplicityThree f a b c : ℝ) * f.dim a * f.dim b * f.dim c /
        totalDimension f.dim ^ 4) ∧
    (∑ a, ∑ b, ∑ c, ∑ d, jointFour f a b c d) = 1 ∧
    (∀ a b c d, jointFour f a b c d =
      (vacuumMultiplicityFour f a b c d : ℝ) *
        f.dim a * f.dim b * f.dim c * f.dim d / totalDimension f.dim ^ 6) := by
  have hp := Charge.pos f
  let e : A ≃ A := ⟨f.dual,f.dual,f.dual_involutive,f.dual_involutive⟩
  refine ⟨hp,Charge.mass f,Charge.punct f,fun a b => ⟨Charge.norm2 f a b,?_⟩,
    fun a b c => ⟨Charge.norm3 f a b c,?_⟩,?_,?_,?_,?_⟩
  · intro c
    rw [Charge.pair,f.dim_dual,vacuumMultiplicityThree]
  · intro d
    rw [Charge.tri,f.dim_dual,vacuumMultiplicityFour]
    simp only [Nat.cast_sum,Nat.cast_mul]
  · have h (a b : A) : ∑ c, fusionProbability f a b (f.dual c) = 1 :=
      (e.sum_comp (fusionProbability f a b)).trans (Charge.norm2 f a b)
    simp only [jointThree,← Finset.mul_sum,h,Charge.mass,mul_one]
  · intro a b c
    have ha := f.dim_pos a
    have hb := f.dim_pos b
    rw [jointThree,Charge.punct,Charge.punct,Charge.pair,f.dim_dual,vacuumMultiplicityThree]
    field_simp
  · have h (a b c : A) : ∑ d, tripleFusionProbability f a b c (f.dual d) = 1 :=
      (e.sum_comp (tripleFusionProbability f a b c)).trans (Charge.norm3 f a b c)
    simp only [jointFour,← Finset.mul_sum,h,Charge.mass,mul_one]
  · intro a b c d
    have ha := f.dim_pos a
    have hb := f.dim_pos b
    have hc := f.dim_pos c
    rw [jointFour,Charge.punct,Charge.punct,Charge.punct,Charge.tri,f.dim_dual,vacuumMultiplicityFour]
    simp only [Nat.cast_sum,Nat.cast_mul]
    field_simp

end
