-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.bose_acceptance_monotone
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:56.680093+00:00
-- url     : https://prove2.me/submissions/0267c39a-97e4-4af9-9680-a4118d4c8960

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace SymmetryResource
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "M" A => Matrix A A ℂ
private theorem trpos {P X : M A} (hp : P.PosSemidef) (hx : X.PosSemidef) : 0 ≤ (P*X).trace.re := by
  obtain ⟨C,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same C).trace_nonneg).1

private theorem adj_kraus {k : ℕ} (E : Fin k → Matrix B A ℂ) (Q : M B) :
    hsChannelAdjoint (krausApply E) Q = ∑ l,(E l)ᴴ*Q*E l := by
  have unit (l) (a b : B) (i j : A) : (E l*Matrix.single i j (1:ℂ)*(E l)ᴴ) a b = E l a i * star (E l b j) := by
    simp [Matrix.mul_apply,Matrix.single,Matrix.conjTranspose_apply,ite_and,ite_mul,mul_ite]
  ext i j
  simp only [hsChannelAdjoint,Matrix.of_apply,krausApply,Matrix.sum_apply,unit,map_sum,map_mul,
    Complex.conj_conj,Finset.sum_mul,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  change star (E l a i) * star (star (E l b j)) * Q a b = _
  rw [star_star]; ring

theorem adjoint_pair {N : Superop A B} (hn : IsChannel N) (Q : M B) (X : M A) :
    (hsChannelAdjoint N Q*X).trace = (Q*N X).trace := by
  obtain ⟨k,E,_,he⟩ := hn
  have n : N=krausApply E := funext he
  rw [n,adj_kraus]
  simp only [krausApply,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  apply Finset.sum_congr rfl; intro l _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (E l)ᴴ]
  simp only [Matrix.mul_assoc]

theorem acceptance_mono {N : Superop A B} {P : M A} {Q : M B} (hn : BoseChannel P Q N)
    {X : M A} (hx : X.PosSemidef) : effectProb P X ≤ effectProb Q (N X) := by
  have h := trpos hn.2 hx
  simpa [Matrix.sub_mul,trace_sub,adjoint_pair hn.1,effectProb] using h

end SymmetryResource
end

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P47

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Manifold ContDiff

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

variable {G S R P T A B C D R2 S2 : Type*}

variable [Fintype G] [Group G] [DecidableEq G]

variable [Fintype S] [DecidableEq S] [Nonempty S]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype P] [DecidableEq P] [Nonempty P]

variable [Fintype T] [DecidableEq T] [Nonempty T]

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype D] [DecidableEq D] [Nonempty D]

variable [Fintype R2] [DecidableEq R2] [Nonempty R2]

variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2BorelSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2BorelSpace

/-- PDF p.34, Theorem 7.2: the acceptance/symmetry quantity increases. -/
theorem _root_.solution [Nonempty A] [Nonempty B] (U : G →* Matrix.unitaryGroup A ℂ)
    (V : G →* Matrix.unitaryGroup B ℂ) (N : Superop A B)
    (hN : BoseChannel (symmetryControlAverage (fun g => (U g : Mat A)))
      (symmetryControlAverage (fun g => (V g : Mat B))) N) (rho : Mat A) (hrho : IsDensityMatrix rho) :
    effectProb (symmetryControlAverage (fun g => (U g : Mat A))) rho ≤
      effectProb (symmetryControlAverage (fun g => (V g : Mat B))) (N rho) := SymmetryResource.acceptance_mono hN hrho.1

end QAlgorithms.Papers.Independent.Extend50.P47

end
