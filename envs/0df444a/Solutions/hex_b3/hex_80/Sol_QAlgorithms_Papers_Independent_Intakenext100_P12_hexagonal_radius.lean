-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P12.hexagonal_radius
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T11:35:19.631856+00:00
-- url     : https://prove2.me/submissions/8dfd8f46-81fd-46bb-86d2-f4428668e0eb

import Definitions.hex_98.hex_19.Def_QAlgorithms_Papers_Independent_Intakenext100_P12
noncomputable section

open scoped BigOperators

open MeasureTheory Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Dependency50.P10 (Phase sigma)

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P12


namespace HexProof
open Real
set_option maxHeartbeats 1400000

variable {n : ℕ}
def det (u v : ℝ × ℝ) := u.1 * v.2 - u.2 * v.1

lemma pair (hn : 0 < n) (x y : ℤ × ℤ) :
    det (hexDualVector n x) (hexVector n y) = ((x.1*y.2 - x.2*y.1 : ℤ):ℝ) := by
  let s := √(2 * n / √3)
  have h : s^2 * √3 = 2*n := by
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  unfold det hexDualVector hexVector
  dsimp
  push_cast
  change s * _ / _ * (s * _ * _ / _) - s * _ * _ / _ / _ * (s * _) = _
  field_simp
  ring_nf
  grind

lemma dual (hn : 0 < n) : {u : ℝ × ℝ | ∀ z : ℤ × ℤ, ∃ k : ℤ, det u (hexVector n z) = k} =
    Set.range (hexDualVector n) := by
  ext u
  constructor
  · intro hu
    obtain ⟨a,ha⟩ := hu (1,0)
    obtain ⟨b,hb⟩ := hu (0,1)
    let v := hexDualVector n (b,-a)
    have e : det v (hexVector n (1,0)) = det u (hexVector n (1,0)) := by
      rw [ha]; unfold v; rw [pair hn]; simp
    have g : det v (hexVector n (0,1)) = det u (hexVector n (0,1)) := by
      rw [hb]; unfold v; rw [pair hn]; simp
    have hs : √(2 * n / √3) ≠ 0 := by positivity
    simp only [det,hexVector,Int.cast_zero,Int.cast_one,zero_div,add_zero,mul_zero,mul_one] at e g
    have he : v.2 = u.2 := mul_right_cancel₀ hs (by linarith only [e])
    rw [he] at g
    refine ⟨(b,-a),Prod.ext ?_ he⟩
    change v.1 = u.1
    apply mul_right_cancel₀ (show √(2 * n / √3) * √3 / 2 ≠ 0 by positivity)
    linarith only [g]
  · rintro ⟨z,rfl⟩ w
    exact ⟨_,pair hn z w⟩

lemma lengthSq (hn : 0 < n) (z : ℤ × ℤ) :
    planeNorm (hexDualVector n z) ^ 2 =
      (2 / (n * √3)) * ((z.1:ℝ)^2 + z.1*z.2 + (z.2:ℝ)^2) := by
  rw [planeNorm,Real.sq_sqrt (by positivity)]
  simp only [hexDualVector,hexVector,div_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2 * (n:ℝ) / √3),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  field_simp
  ring

lemma shortest (hn : 0 < n) (z : ℤ × ℤ) (hz : z ≠ (0,0)) :
    √(2 / (n * √3)) ≤ planeNorm (hexDualVector n z) := by
  have hu : 0 < z.1^2 + z.1*z.2 + z.2^2 := by
    by_contra! h
    apply hz
    have e : z.1^2 + z.2^2 ≤ 0 := by nlinarith [sq_nonneg (z.1 + z.2)]
    exact Prod.ext (show z.1 = 0 by nlinarith [sq_nonneg z.2])
      (show z.2 = 0 by nlinarith [sq_nonneg z.1])
  have hi : (1:ℝ) ≤ (z.1:ℝ)^2 + z.1*z.2 + (z.2:ℝ)^2 := by
    exact_mod_cast (show 1 ≤ z.1^2 + z.1*z.2 + z.2^2 by omega)
  rw [Real.sqrt_le_iff]
  exact ⟨by unfold planeNorm; positivity,by rw [lengthSq hn]; exact le_mul_of_one_le_right (by positivity) hi⟩

lemma basis (hn : 0 < n) : planeNorm (hexDualVector n (1,0)) = √(2 / (n * √3)) := by
  apply (sq_eq_sq₀ (by unfold planeNorm; positivity) (by positivity)).mp
  rw [lengthSq hn,Real.sq_sqrt (by positivity)]
  simp

lemma square (hn : 0 < n) (z : ℤ × ℤ) :
    planeNorm (squareDualVector n z) =
      (√n)⁻¹ * √((z.1:ℝ)^2 + (z.2:ℝ)^2) := by
  apply (sq_eq_sq₀ (by unfold planeNorm; positivity) (by positivity)).mp
  rw [planeNorm,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  simp only [squareDualVector,div_pow,inv_pow]
  field_simp

def point (n : ℕ) (z : ℤ × ℤ) :=
  (√(2*π) * (hexDualVector n z).1, √(2*π) * (hexDualVector n z).2)

lemma diff (n : ℕ) (x y : ℤ × ℤ) :
    planeNorm (point n x - point n y) = √(2*π) * planeNorm (hexDualVector n (x-y)) := by
  apply (sq_eq_sq₀ (by unfold planeNorm; positivity) (by unfold planeNorm; positivity)).mp
  rw [planeNorm,planeNorm,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity : 0 ≤ (hexDualVector n (x-y)).1 ^ 2 + (hexDualVector n (x-y)).2 ^ 2)]
  simp only [point,hexDualVector,hexVector,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  ring

lemma scale (hn : 0 < n) :
    √(2 * π) / 2 * √(2 / (n * √3)) = √(π / (n * √3)) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,div_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

lemma sharp (hn : 0 < n) : IsSharpRadius (Set.range (point n)) (√(π / (n * √3))) := by
  refine ⟨by positivity,?_,?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne
    have h := shortest hn (x-y) (sub_ne_zero.mpr (fun e => ne (congrArg _ e)))
    rw [diff,← scale hn]
    linarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (2*π))]
  · have e : planeNorm (point n (1,0) - point n 0) = 2 * √(π / (n * √3)) := by
      rw [diff,sub_zero,basis hn,← scale hn]
      ring
    refine ⟨_,⟨(1,0),rfl⟩,_,⟨0,rfl⟩,?_,e⟩
    intro h
    rw [h,sub_self] at e
    have he : planeNorm 0 = 0 := by simp [planeNorm]
    rw [he] at e
    exact (show 0 < 2 * √(π / (n * √3)) by positivity).ne e
end HexProof

theorem solution (n : ℕ) (hn : 0 < n) :
    ({u : ℝ × ℝ | ∀ z : ℤ × ℤ, ∃ k : ℤ,
      u.1 * (hexVector n z).2 - u.2 * (hexVector n z).1 = k} =
      Set.range (hexDualVector n)) ∧
    (∀ z : ℤ × ℤ, z ≠ (0, 0) →
      Real.sqrt (2 / (n * Real.sqrt 3)) ≤ planeNorm (hexDualVector n z)) ∧
    planeNorm (hexDualVector n (1, 0)) = Real.sqrt (2 / (n * Real.sqrt 3)) ∧
    (∀ z : ℤ × ℤ, z ≠ (0, 0) → (Real.sqrt n)⁻¹ ≤ planeNorm (squareDualVector n z)) ∧
    planeNorm (squareDualVector n (1, 0)) = (Real.sqrt n)⁻¹ ∧
    IsSharpRadius (Set.range (fun z =>
      (Real.sqrt (2 * Real.pi) * (hexDualVector n z).1,
       Real.sqrt (2 * Real.pi) * (hexDualVector n z).2)))
      (Real.sqrt (Real.pi / (n * Real.sqrt 3))) ∧
    Real.sqrt (2 * Real.pi) / 2 * Real.sqrt (2 / (n * Real.sqrt 3)) =
      Real.sqrt (Real.pi / (n * Real.sqrt 3)) ∧
    Real.sqrt (Real.pi / (n * Real.sqrt 3)) =
      Real.sqrt (2 / Real.sqrt 3) * Real.sqrt (Real.pi / (2 * n)) := by
  refine ⟨HexProof.dual hn,HexProof.shortest hn,HexProof.basis hn,?_,?_,
    HexProof.sharp hn,HexProof.scale hn,?_⟩
  · intro z hz
    rw [HexProof.square hn]
    have h : 0 < z.1^2 + z.2^2 := by
      by_contra! h
      exact hz (Prod.ext (show z.1 = 0 by nlinarith [sq_nonneg z.2])
        (show z.2 = 0 by nlinarith [sq_nonneg z.1]))
    apply le_mul_of_one_le_right (by positivity)
    apply Real.one_le_sqrt.mpr
    exact_mod_cast (show 1 ≤ z.1^2 + z.2^2 by omega)
  · rw [HexProof.square hn]
    simp
  · rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp

end
