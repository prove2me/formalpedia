-- Prove2me | solution 1 for DerivativeChainContinuation.sixth_complete_normalized_chain
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:01:52.980519+00:00
-- url     : https://prove2.me/submissions/a86b8953-ba87-4d32-b9c5-7f025b6c6a73

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_9f.hex_ca.Def_DerivativeChainContinuation_FiniteInverseRootCover
import Definitions.hex_a4.hex_cc.Def_DerivativeChainContinuation_Sixth10CentreSeparation
import Definitions.hex_b2.hex_b9.Def_DerivativeChainContinuation_Sixth10GraphCoefficientDefs
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_c9.hex_ad.Def_DerivativeChainContinuation_Sixth10OneData
import Definitions.hex_d8.hex_b2.Def_DerivativeChainContinuation_Sixth10OneValidated
import Definitions.hex_56.hex_8a.Def_DerivativeChainContinuation_Sixth10ThreeData
import Definitions.hex_b0.hex_a2.Def_DerivativeChainContinuation_Sixth10ThreeValidated
import Definitions.hex_31.hex_c6.Def_DerivativeChainContinuation_Sixth10TwoData
import Definitions.hex_49.hex_8a.Def_DerivativeChainContinuation_Sixth10TwoValidated
import Definitions.hex_bc.hex_2b.Def_DerivativeChainContinuation_Sixth11CertifiedGraphs
import Definitions.hex_87.hex_57.Def_DerivativeChainContinuation_Sixth11CompleteInverse
import Definitions.hex_b0.hex_b9.Def_DerivativeChainContinuation_Sixth11GraphCoefficientDefs
import Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
import Definitions.hex_85.hex_45.Def_DerivativeChainContinuation_Sixth11OneData
import Definitions.hex_c3.hex_5d.Def_DerivativeChainContinuation_Sixth12CentreSeparation
import Definitions.hex_c3.hex_64.Def_DerivativeChainContinuation_Sixth12FourData
import Definitions.hex_43.hex_e4.Def_DerivativeChainContinuation_Sixth12FourValidated
import Definitions.hex_c0.hex_b2.Def_DerivativeChainContinuation_Sixth12GraphCoefficientDefs
import Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
import Definitions.hex_60.hex_fe.Def_DerivativeChainContinuation_Sixth12OneData
import Definitions.hex_5a.hex_0f.Def_DerivativeChainContinuation_Sixth12OneValidated
import Definitions.hex_58.hex_a2.Def_DerivativeChainContinuation_Sixth12ThreeData
import Definitions.hex_c7.hex_29.Def_DerivativeChainContinuation_Sixth12ThreeValidated
import Definitions.hex_1c.hex_e7.Def_DerivativeChainContinuation_Sixth12TwoData
import Definitions.hex_85.hex_99.Def_DerivativeChainContinuation_Sixth12TwoValidated
import Definitions.hex_89.hex_b4.Def_DerivativeChainContinuation_Sixth9CentreSeparation
import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
import Definitions.hex_af.hex_36.Def_DerivativeChainContinuation_Sixth9CompleteInverse
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_a1.hex_3a.Def_DerivativeChainContinuation_Sixth9GraphCoefficientDefs
import Definitions.hex_76.hex_32.Def_DerivativeChainContinuation_Sixth9Scalars
import Definitions.hex_a0.hex_85.Def_DerivativeChainContinuation_SixthPhysicalNormalization
import Definitions.hex_12.hex_ac.Def_DerivativeChainContinuation_SixthPowerAssemblyTarget
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_6f.hex_77.Thm_DerivativeChainContinuation_certified_polynomial_graph
import Theorems.hex_b4.hex_f4.Thm_DerivativeChainContinuation_certified_polynomial_signed_bounds
import Theorems.hex_b3.hex_c2.Thm_DerivativeChainContinuation_certified_polynomial_weighted_corrections
import Theorems.hex_d4.hex_91.Thm_DerivativeChainContinuation_inverse_graph_positive_phase_budget
import Theorems.hex_66.hex_de.Thm_DerivativeChainContinuation_normalized_sixth_prefix_nine
import Theorems.hex_5f.hex_10.Thm_DerivativeChainContinuation_sixth10_initial_coefficient_bounds
import Theorems.hex_fd.hex_2f.Thm_DerivativeChainContinuation_sixth10_polynomial_error_budgets
import Theorems.hex_da.hex_4a.Thm_DerivativeChainContinuation_sixth11_branch_correction_bounds
import Theorems.hex_b7.hex_f6.Thm_DerivativeChainContinuation_sixth11_initial_coefficient_bounds
import Theorems.hex_07.hex_ae.Thm_DerivativeChainContinuation_sixth11_inverse_positive_im
import Theorems.hex_81.hex_8d.Thm_DerivativeChainContinuation_sixth11_selected_corrections
import Theorems.hex_28.hex_36.Thm_DerivativeChainContinuation_sixth12_initial_coefficient_bounds
import Theorems.hex_f0.hex_52.Thm_DerivativeChainContinuation_sixth12_polynomial_error_budgets
import Theorems.hex_90.hex_57.Thm_DerivativeChainContinuation_sixth9_initial_coefficient_bounds
import Theorems.hex_ba.hex_d5.Thm_DerivativeChainContinuation_sixth_actual_rows_rescale
import Theorems.hex_33.hex_bd.Thm_DerivativeChainContinuation_sixth_actual_rows_to_physical
import Theorems.hex_da.hex_e1.Thm_DerivativeChainContinuation_sixth_physical_parameter_quadrant
import Theorems.hex_63.hex_e3.Thm_DerivativeChainPrivate_cubic_graph_coordinate_parts
import Theorems.hex_fc.hex_78.Thm_DerivativeChainPrivate_derivative_real_supporting_parent
import Theorems.hex_e2.hex_dd.Thm_DerivativeChainPrivate_normalized_cubic_positive_root_sector

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial
noncomputable def sixth12InverseCentres (i : Fin 4) : ℂ → ℂ :=
  ![sixth12OneP,sixth12TwoP,sixth12ThreeP,sixth12FourP] i
noncomputable def sixth12InverseEquation (t : ℂ) : Polynomial ℂ :=
  C (sixth12G0 t)+C (sixth12G1 t)*X+C (sixth12G2 t)*X^2+C (sixth12G3 t)*X^3+C 15*X^4

theorem sixth12_inverse_equation_eval (t w : ℂ) :
    (sixth12InverseEquation t).eval w=sixth12G t w := by
  simp [sixth12InverseEquation,sixth12G,sixth12G4]

theorem sixth12_inverse_equation_nonzero (t : ℂ) : sixth12InverseEquation t≠0 := by
  intro h
  have hh:=congrArg (fun p : Polynomial ℂ => p.coeff 4) h
  norm_num [sixth12InverseEquation,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow] at hh

theorem sixth12_inverse_equation_degree (t : ℂ) : (sixth12InverseEquation t).natDegree≤4 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · apply (natDegree_add_le _ _).trans
        apply max_le
        · simp
        · have hh : (C (sixth12G1 t)*X).natDegree≤1 := by
            simpa using natDegree_C_mul_X_pow_le (sixth12G1 t) 1
          exact hh.trans (by omega)
      · exact (natDegree_C_mul_X_pow_le (sixth12G2 t) 2).trans (by omega)
    · exact (natDegree_C_mul_X_pow_le (sixth12G3 t) 3).trans (by omega)
  · exact natDegree_C_mul_X_pow_le 15 4

theorem sixth12_inverse_cover (W : Fin 4 → ℂ → ℂ)
    (hnear : ∀ i t,‖t‖≤2 → ‖W i t-sixth12InverseCentres i t‖≤1/100000000)
    (hroot : ∀ i t,‖t‖≤2 → sixth12G t (W i t)=0)
    (t v : ℂ) (ht : ‖t‖≤19/16) (hv : sixth12G t v=0) : ∃ i,v=W i t := by
  have ht2 : ‖t‖≤2 := by linarith
  have h10 : W 1 t≠W 0 t := certified_roots_distinct
    (sixth12TwoP t) (sixth12OneP t) (W 1 t) (W 0 t) (1/100000000) (1/10)
    (by norm_num) (sixth12_centres_separated_10 t ht) (hnear 1 t ht2) (hnear 0 t ht2)
  have h20 : W 2 t≠W 0 t := certified_roots_distinct
    (sixth12ThreeP t) (sixth12OneP t) (W 2 t) (W 0 t) (1/100000000) (1/10)
    (by norm_num) (sixth12_centres_separated_20 t ht) (hnear 2 t ht2) (hnear 0 t ht2)
  have h21 : W 2 t≠W 1 t := certified_roots_distinct
    (sixth12ThreeP t) (sixth12TwoP t) (W 2 t) (W 1 t) (1/100000000) (1/10)
    (by norm_num) (sixth12_centres_separated_21 t ht) (hnear 2 t ht2) (hnear 1 t ht2)
  have h30 : W 3 t≠W 0 t := certified_roots_distinct
    (sixth12FourP t) (sixth12OneP t) (W 3 t) (W 0 t) (1/100000000) (1/10)
    (by norm_num) (sixth12_centres_separated_30 t ht) (hnear 3 t ht2) (hnear 0 t ht2)
  have h31 : W 3 t≠W 1 t := certified_roots_distinct
    (sixth12FourP t) (sixth12TwoP t) (W 3 t) (W 1 t) (1/100000000) (1/10)
    (by norm_num) (sixth12_centres_separated_31 t ht) (hnear 3 t ht2) (hnear 1 t ht2)
  have h32 : W 3 t≠W 2 t := certified_roots_distinct
    (sixth12FourP t) (sixth12ThreeP t) (W 3 t) (W 2 t) (1/100000000) (1/10)
    (by norm_num) (sixth12_centres_separated_32 t ht) (hnear 3 t ht2) (hnear 2 t ht2)
  have hinj : Function.Injective (fun i => W i t) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  apply finite_polynomial_roots_cover 4 (sixth12InverseEquation t)
    (sixth12_inverse_equation_nonzero t) (sixth12_inverse_equation_degree t) (fun i => W i t) hinj
  · intro i
    rw [sixth12_inverse_equation_eval]
    exact hroot i t ht2
  · rw [sixth12_inverse_equation_eval]
    exact hv

theorem sixth12_complete_validated_inverse :
    ∃ W : Fin 4 → ℂ → ℂ,
      (∀ i t,‖t‖≤2 → ‖W i t-sixth12InverseCentres i t‖≤1/100000000 ∧ sixth12G t (W i t)=0) ∧
      (∀ i,DifferentiableOn ℂ (W i) (Metric.ball 0 2)) ∧
      (∀ i (x : ℝ),|x|≤2 → (W i (x:ℂ)).im=0) ∧
      (∀ t v : ℂ,‖t‖≤19/16 → sixth12G t v=0 → ∃ i,v=W i t) := by
  obtain ⟨W0,h0,d0,r0⟩:=sixth12One_validated_inverse
  obtain ⟨W1,h1,d1,r1⟩:=sixth12Two_validated_inverse
  obtain ⟨W2,h2,d2,r2⟩:=sixth12Three_validated_inverse
  obtain ⟨W3,h3,d3,r3⟩:=sixth12Four_validated_inverse
  let W : Fin 4 → ℂ → ℂ := ![W0,W1,W2,W3]
  have hb : ∀ i t,‖t‖≤2 → ‖W i t-sixth12InverseCentres i t‖≤1/100000000 ∧ sixth12G t (W i t)=0 := by
    intro i t ht
    fin_cases i
    · exact h0 t ht
    · exact h1 t ht
    · exact h2 t ht
    · exact h3 t ht
  refine ⟨W,hb,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact d0
    · exact d1
    · exact d2
    · exact d3
  · intro i x hx
    fin_cases i
    · exact r0 x hx
    · exact r1 x hx
    · exact r2 x hx
    · exact r3 x hx
  · intro t v ht hv
    exact sixth12_inverse_cover W (fun i u hu => (hb i u hu).1)
      (fun i u hu => (hb i u hu).2) t v ht hv
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

theorem certified_polynomial_graph_at (n : ℕ) (c : Fin (n+2) → ℝ) (W : ℂ → ℂ)
    (hgraph : ∀ t,W t=(certifiedGraphAlpha W:ℂ)-(certifiedGraphSlope W:ℂ)*t+
      t^2*(realPowerPolynomial (fun i : Fin n => c i.succ.succ) t+
        certifiedGraphTail W (realPowerPolynomial c) t))
    (Γ z : ℂ) (hz : z≠0) (hvalue : W (z⁻¹^2)=Γ/z^3) :
    Γ/z=(certifiedGraphAlpha W:ℂ)*z^2-(certifiedGraphSlope W:ℂ)+
      certifiedPolynomialRemainder c W z/z := by
  have hh := hgraph (z⁻¹^2)
  rw [hvalue] at hh
  unfold certifiedPolynomialRemainder
  field_simp at hh ⊢
  linear_combination hh

end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
theorem sixth12_centres_are_polynomials (i : Fin 4) (t : ℂ) :
    realPowerPolynomial (sixth12InverseCoefficients i) t=sixth12InverseCentres i t := by
  fin_cases i <;> rfl
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

noncomputable def sixth12InverseBranches : Fin 4 → ℂ → ℂ :=
  Classical.choose sixth12_complete_validated_inverse
noncomputable def sixth12Alpha (i : Fin 4) : ℝ := certifiedGraphAlpha (sixth12InverseBranches i)
noncomputable def sixth12Slope (i : Fin 4) : ℝ := certifiedGraphSlope (sixth12InverseBranches i)
noncomputable def sixth12Remainder (i : Fin 4) (z : ℂ) : ℂ :=
  certifiedPolynomialRemainder (sixth12InverseCoefficients i) (sixth12InverseBranches i) z

 theorem sixth12_branch_certificate (i : Fin 4) :
    (∀ t,sixth12InverseBranches i t=(sixth12Alpha i:ℂ)-(sixth12Slope i:ℂ)*t+
      t^2*(realPowerPolynomial (fun k : Fin 23 => sixth12InverseCoefficients i k.succ.succ) t+
        certifiedGraphTail (sixth12InverseBranches i) (realPowerPolynomial (sixth12InverseCoefficients i)) t)) ∧
    |sixth12Alpha i-sixth12InverseCoefficients i 0|≤1/100000000 ∧
    |sixth12Slope i+sixth12InverseCoefficients i 1|≤1/100000000 ∧
    DifferentiableOn ℂ (certifiedGraphTail (sixth12InverseBranches i)
      (realPowerPolynomial (sixth12InverseCoefficients i))) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail (sixth12InverseBranches i)
      (realPowerPolynomial (sixth12InverseCoefficients i)) t‖≤1/100000000) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail (sixth12InverseBranches i)
      (realPowerPolynomial (sixth12InverseCoefficients i)) (x:ℂ)).im=0) := by
  have hf:=Classical.choose_spec sixth12_complete_validated_inverse
  apply certified_polynomial_graph 23 (sixth12InverseCoefficients i) (sixth12InverseBranches i)
    (1/100000000) (hf.2.1 i)
  · intro t ht
    rw [sixth12_centres_are_polynomials]
    exact (hf.1 i t ht.le).1
  · intro x hx
    exact hf.2.2.1 i x hx.le

theorem sixth12_branch_scalar_bounds (i : Fin 4) :
    sixth12AlphaLower i<sixth12Alpha i ∧ sixth12Alpha i<sixth12AlphaUpper i ∧
    sixth12SlopeLower i<sixth12Slope i ∧ sixth12Slope i<sixth12SlopeUpper i := by
  obtain ⟨ha,hA,hb,hB⟩:=sixth12_initial_coefficient_bounds i
  have hα:=abs_le.mp (sixth12_branch_certificate i).2.1
  have hb':=abs_le.mp (sixth12_branch_certificate i).2.2.1
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sixth12_branch_graph (i : Fin 4) (Γ z : ℂ) (hz : z≠0)
    (hv : sixth12InverseBranches i (z⁻¹^2)=Γ/z^3) :
    Γ/z=(sixth12Alpha i:ℂ)*z^2-(sixth12Slope i:ℂ)+sixth12Remainder i z/z :=
  certified_polynomial_graph_at 23 (sixth12InverseCoefficients i) (sixth12InverseBranches i)
    (sixth12_branch_certificate i).1 Γ z hz hv

theorem sixth12_branch_cover (t v : ℂ) (ht : ‖t‖≤19/16) (hv : sixth12G t v=0) :
    ∃ i,v=sixth12InverseBranches i t :=
  (Classical.choose_spec sixth12_complete_validated_inverse).2.2.2 t v ht hv
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth12_absolute_correction_budgets (i : Fin 4) :
    |sixth12InverseCoefficients i 2|+sixth12PolynomialDelta i+28*(1/100000000)≤
      sixth12CorrectionBudget i*(17/20) := by
  fin_cases i
  · change |(4689490982652147677452400840466933665/340282366920938463463374607431768211456:ℝ)|+(1/1000)+28*(1/100000000)≤(9/500)*(17/20)
    norm_num
  · change |(23143740000837719199902086450847937083/340282366920938463463374607431768211456:ℝ)|+(3/125)+28*(1/100000000)≤(109/1000)*(17/20)
    norm_num
  · change |(30403668033530232953147050235022327145/170141183460469231731687303715884105728:ℝ)|+(12/125)+28*(1/100000000)≤(13/40)*(17/20)
    norm_num
  · change |(-88640567050550332783648587761359525039/340282366920938463463374607431768211456:ℝ)|+(59/500)+28*(1/100000000)≤(447/1000)*(17/20)
    norm_num

theorem sixth12_selected_positive_correction :
    0<sixth12InverseCoefficients 0 2-sixth12PolynomialDelta 0-28*(1/100000000) := by
  change (0:ℝ)<(4689490982652147677452400840466933665/340282366920938463463374607431768211456)-(1/1000)-28*(1/100000000)
  norm_num

theorem sixth12_selected_weighted_A :
    (∑ k : Fin 23,|sixth12InverseCoefficients 0 k.succ.succ| *((17/20:ℝ)⁻¹)^(k.val+1))+28*(1/100000000)/(17/20)≤(23/1000) := by
  change (∑ k : Fin 23,|sixth12OnePCoeffs k.succ.succ| *((17/20:ℝ)⁻¹)^(k.val+1))+28*(1/100000000)/(17/20)≤(23/1000)
  have hs : (∑ k : Fin 23,|sixth12OnePCoeffs k.succ.succ| *((17/20:ℝ)⁻¹)^(k.val+1))≤(1/50) := by
    let weights : Fin 23 → ℝ := ![(2281797660937/140737488355328),(62986678491/281474976710656),(442042675/70368744177664),(62462013/281474976710656),(2479491/281474976710656),(52827/140737488355328),(2361/140737488355328),(219/281474976710656),(11/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 23) : |sixth12OnePCoeffs k.succ.succ| *((17/20:ℝ)⁻¹)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth12OnePCoeffs]
    calc
      _≤∑ k : Fin 23,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(1/50) := by norm_num [weights,Fin.sum_univ_succ]
  linarith

theorem sixth12_selected_weighted_C :
    (∑ k : Fin 23,|sixth12InverseCoefficients 0 k.succ.succ| *(k.val+2:ℝ)*((17/20:ℝ)⁻¹)^(k.val+1))+56*(1/100000000)/(17/20)≤(1/25) := by
  change (∑ k : Fin 23,|sixth12OnePCoeffs k.succ.succ| *(k.val+2:ℝ)*((17/20:ℝ)⁻¹)^(k.val+1))+56*(1/100000000)/(17/20)≤(1/25)
  have hs : (∑ k : Fin 23,|sixth12OnePCoeffs k.succ.succ| *(k.val+2:ℝ)*((17/20:ℝ)⁻¹)^(k.val+1))≤(39/1000) := by
    let weights : Fin 23 → ℝ := ![(9127190643747/281474976710656),(188960035471/281474976710656),(7072682797/281474976710656),(156155031/140737488355328),(7438473/140737488355328),(369787/140737488355328),(37775/281474976710656),(983/140737488355328),(13/35184372088832),(3/140737488355328),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 23) : |sixth12OnePCoeffs k.succ.succ| *(k.val+2:ℝ)*((17/20:ℝ)⁻¹)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth12OnePCoeffs]
    calc
      _≤∑ k : Fin 23,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(39/1000) := by norm_num [weights,Fin.sum_univ_succ]
  linarith

theorem sixth12_positive_leading_margin (i : Fin 4) (hi : i.val<3) :
    0<sixth12InverseCoefficients i 2-sixth12PolynomialDelta i-28*(1/100000000) := by
  fin_cases i
  · change (0:ℝ)<(4689490982652147677452400840466933665/340282366920938463463374607431768211456)-(1/1000)-28*(1/100000000)
    norm_num
  · change (0:ℝ)<(23143740000837719199902086450847937083/340282366920938463463374607431768211456)-(3/125)-28*(1/100000000)
    norm_num
  · change (0:ℝ)<(30403668033530232953147050235022327145/170141183460469231731687303715884105728)-(12/125)-28*(1/100000000)
    norm_num
  · norm_num at hi
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem real_power_polynomial_pad25 (c : Fin 25 → ℝ) (t : ℂ) :
    realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then c ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial c t := by
  calc
    _=(∑ i : Fin (25+7),((if h : i.val<25 then c ⟨i.val,h⟩ else 0):ℂ)*t^i.val) := by
      unfold realPowerPolynomial
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val<25 <;> simp [hi]
    _=realPowerPolynomial c t := padded_real_power_sum 25 7 c t

theorem sixth9_centres_are_polynomials (i : Fin 3) (t : ℂ) :
    realPowerPolynomial (sixth9InverseCoefficients i) t=sixth9InverseCentres i t := by
  fin_cases i
  · rfl
  · change realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then sixth9FastTwoPCoeffs ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial sixth9FastTwoPCoeffs t
    exact real_power_polynomial_pad25 sixth9FastTwoPCoeffs t
  · change realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then sixth9FastThreePCoeffs ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial sixth9FastThreePCoeffs t
    exact real_power_polynomial_pad25 sixth9FastThreePCoeffs t

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

 theorem sixth9_branch_certificate (i : Fin 3) :
    (∀ t,sixth9InverseBranches i t=(sixth9Alpha i:ℂ)-(sixth9Slope i:ℂ)*t+
      t^2*(realPowerPolynomial (fun k : Fin 30 => sixth9InverseCoefficients i k.succ.succ) t+
        certifiedGraphTail (sixth9InverseBranches i) (realPowerPolynomial (sixth9InverseCoefficients i)) t)) ∧
    |sixth9Alpha i-sixth9InverseCoefficients i 0|≤1/100000000 ∧
    |sixth9Slope i+sixth9InverseCoefficients i 1|≤1/100000000 ∧
    DifferentiableOn ℂ (certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i))) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i)) t‖≤1/100000000) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i)) (x:ℂ)).im=0) := by
  have hf:=Classical.choose_spec sixth9_complete_validated_inverse
  apply certified_polynomial_graph 30 (sixth9InverseCoefficients i) (sixth9InverseBranches i)
    (1/100000000) (hf.2.1 i)
  · intro t ht
    rw [sixth9_centres_are_polynomials]
    exact (hf.1 i t ht.le).1
  · intro x hx
    exact hf.2.2.1 i x hx.le

theorem sixth9_branch_scalar_bounds (i : Fin 3) :
    sixth9AlphaLower i<sixth9Alpha i ∧ sixth9Alpha i<sixth9AlphaUpper i ∧
    sixth9SlopeLower i<sixth9Slope i ∧ sixth9Slope i<sixth9SlopeUpper i := by
  obtain ⟨ha,hA,hb,hB⟩:=sixth9_initial_coefficient_bounds i
  have hα:=abs_le.mp (sixth9_branch_certificate i).2.1
  have hb':=abs_le.mp (sixth9_branch_certificate i).2.2.1
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

 theorem scalar_inverse_intervals_absolute (γ D U K A B : ℝ) (hU : 0<U)
    (hN : |γ|+D≤K*U)
    (h : (γ-D)/U≤A ∧ A≤(γ+D)/U ∧ -(γ+D)/U≤B ∧ B≤-(γ-D)/U) :
    |A|≤K ∧ |B|≤K := by
  have hγlo:=neg_le_abs γ
  have hγhi:=le_abs_self γ
  have hAlo : -K≤(γ-D)/U := by apply (le_div_iff₀ hU).mpr; linarith
  have hAhi : (γ+D)/U≤K := by apply (div_le_iff₀ hU).mpr; linarith
  have hBlo : -K≤ -(γ+D)/U := by apply (le_div_iff₀ hU).mpr; linarith
  have hBhi : -(γ-D)/U≤K := by apply (div_le_iff₀ hU).mpr; linarith
  exact ⟨abs_le.mpr ⟨hAlo.trans h.1,h.2.1.trans hAhi⟩,
    abs_le.mpr ⟨hBlo.trans h.2.2.1,h.2.2.2.trans hBhi⟩⟩

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
theorem sixth12_inverse_norm (z : ℂ) (hx : 0<z.re) (hX : 17/20≤z.re^2) : ‖z⁻¹‖^2≤20/17 := by
  rw [norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_apply]
  apply (inv_le_comm₀ (by nlinarith [sq_nonneg z.im]) (by norm_num)).mpr
  norm_num
  nlinarith [sq_nonneg z.im]

theorem sixth12_branch_correction_bounds (i : Fin 4) (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 17/20≤z.re^2) :
    |(sixth12Remainder i z).re/z.re|≤ sixth12CorrectionBudget i ∧
      |(sixth12Remainder i z).im/z.im|≤ sixth12CorrectionBudget i := by
  have hc:=sixth12_branch_certificate i
  have hh:=certified_polynomial_signed_bounds 22 (sixth12InverseCoefficients i)
    (sixth12InverseBranches i) (1/100000000) (sixth12PolynomialDelta i)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 (sixth12_polynomial_error_budgets i)
    z hx hy (by linarith [sixth12_inverse_norm z hx hX])
  have hK : 0≤ sixth12CorrectionBudget i := by fin_cases i <;> norm_num [sixth12CorrectionBudget]
  have hU : 17/20≤z.re^2+z.im^2 := by nlinarith [sq_nonneg z.im]
  have hN:=sixth12_absolute_correction_budgets i
  have hKU:=mul_le_mul_of_nonneg_left hU hK
  apply scalar_inverse_intervals_absolute (sixth12InverseCoefficients i 2)
    (sixth12PolynomialDelta i+28*(1/100000000)) (z.re^2+z.im^2) (sixth12CorrectionBudget i)
    ((sixth12Remainder i z).re/z.re) ((sixth12Remainder i z).im/z.im)
    (by linarith) (by linarith) hh

theorem sixth12_selected_corrections (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 17/20≤z.re^2) :
    0<(sixth12Remainder 0 z).re/z.re ∧ (sixth12Remainder 0 z).im/z.im<0 ∧
      0≤(3*((sixth12Remainder 0 z).re/z.re)-(sixth12Remainder 0 z).im/z.im)/2 ∧
      (sixth12Remainder 0 z).re/z.re≤23/1000 := by
  have hc:=sixth12_branch_certificate 0
  obtain ⟨hAlo,_,_,hBhi⟩:=certified_polynomial_signed_bounds 22 (sixth12InverseCoefficients 0)
    (sixth12InverseBranches 0) (1/100000000) (sixth12PolynomialDelta 0)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 (sixth12_polynomial_error_budgets 0)
    z hx hy (by linarith [sixth12_inverse_norm z hx hX])
  have hpos:=sixth12_selected_positive_correction
  have hUp : 0<z.re^2+z.im^2 := by positivity
  have hnum : 0<sixth12InverseCoefficients 0 2-(sixth12PolynomialDelta 0+28*(1/100000000)) := by linarith
  have hA : 0<(sixth12Remainder 0 z).re/z.re := lt_of_lt_of_le (div_pos hnum hUp) hAlo
  have hB : (sixth12Remainder 0 z).im/z.im<0 := lt_of_le_of_lt hBhi (div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hUp)
  have hweighted:=(certified_polynomial_weighted_corrections 23 (sixth12InverseCoefficients 0)
    (sixth12InverseBranches 0) (1/100000000) (17/20) (by norm_num) (by norm_num)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 z hx hy hX).1
  exact ⟨hA,hB,by linarith,hweighted.trans sixth12_selected_weighted_A⟩

theorem sixth12_selected_C_bound (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 17/20≤z.re^2) :
    (3*((sixth12Remainder 0 z).re/z.re)-(sixth12Remainder 0 z).im/z.im)/2≤1/25 := by
  have hc:=sixth12_branch_certificate 0
  exact (certified_polynomial_weighted_corrections 23 (sixth12InverseCoefficients 0)
    (sixth12InverseBranches 0) (1/100000000) (17/20) (by norm_num) (by norm_num)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 z hx hy hX).2.trans sixth12_selected_weighted_C

theorem sixth12_branch_real_lower (i : Fin 4) (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 17/20≤z.re^2) :
    sixth12RealLowerBudget i≤ (sixth12Remainder i z).re/z.re := by
  by_cases hi : i.val<3
  · have hL : sixth12RealLowerBudget i=0 := by
      fin_cases i <;> simp_all [sixth12RealLowerBudget,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
    rw [hL]
    have hc:=sixth12_branch_certificate i
    have hh:=certified_polynomial_signed_bounds 22 (sixth12InverseCoefficients i)
      (sixth12InverseBranches i) (1/100000000) (sixth12PolynomialDelta i)
      hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 (sixth12_polynomial_error_budgets i)
      z hx hy (by linarith [sixth12_inverse_norm z hx hX])
    have hp:=sixth12_positive_leading_margin i hi
    have hn : 0<sixth12InverseCoefficients i 2-(sixth12PolynomialDelta i+28*(1/100000000)) := by linarith
    exact (lt_of_lt_of_le (div_pos hn (by positivity)) hh.1).le
  · have hi3 : i=(3:Fin 4) := by apply Fin.ext; omega
    subst i
    have he : sixth12RealLowerBudget 3= -sixth12CorrectionBudget 3 := by
      norm_num [sixth12RealLowerBudget,sixth12CorrectionBudget,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
    rw [he]
    exact (abs_le.mp (sixth12_branch_correction_bounds 3 z hx hy hX).1).1

end DerivativeChainContinuation

end

section
open Polynomial DerivativeChainPrivate
set_option autoImplicit false



set_option autoImplicit false

namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial







end DerivativeChainPrivate



set_option autoImplicit false
open scoped BigOperators

namespace DerivativeChainPrivate







end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology
open scoped BigOperators
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
open scoped BigOperators
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

theorem power_root_inherited_derivative (q : Polynomial ℂ) (h k : ℕ)
    (z : ℂ) (hz : q.eval z = 0) (hk : k < h) :
    (Polynomial.derivative^[k] (q ^ h)).eval z = 0 := by
  obtain ⟨p, hp⟩ := Polynomial.pow_sub_dvd_iterate_derivative_pow q h k
  rw [hp, Polynomial.eval_mul, Polynomial.eval_pow, hz,
    zero_pow (show h - k ≠ 0 by omega), zero_mul]



end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

theorem iterated_derivative_real_parent (p : Polynomial ℂ) (k : ℕ)
    (hk : k < p.natDegree) (w : ℂ)
    (hw : (Polynomial.derivative^[k] p).eval w = 0) :
    ∃ z : ℂ, p.eval z = 0 ∧ w.re ≤ z.re := by
  induction k generalizing p w with
  | zero => exact ⟨w, hw, le_rfl⟩
  | succ k ih =>
    have hkd : k < p.derivative.natDegree := by rw [Polynomial.natDegree_derivative]; omega
    rw [Function.iterate_succ_apply] at hw
    obtain ⟨u, hu, hwu⟩ := ih p.derivative hkd w hw
    obtain ⟨z, hz, huz⟩ := derivative_real_supporting_parent p (by omega) u hu
    exact ⟨z, hz, hwu.trans huz⟩

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

theorem inverse_graph_southeast_impossible
    (α₀ α₁ b₀ b₁ A₀ A₁ B₀ B₁ K R I x y r v : ℝ)
    (hα₁ : 0 < α₁) (hα : α₁ < α₀)
    (hx : 0 < x) (hv : 0 < v) (hxr : x ≤ r) (hvy : v ≤ y)
    (hR : 0 ≤ R) (hI : 0 ≤ I)
    (hC₀ : (3 * A₀ - B₀) / 2 ≤ K) (hC₁ : 0 ≤ (3 * A₁ - B₁) / 2)
    (hgap : K < b₀ - b₁)
    (hR₀ : R / x = α₀ * (x ^ 2 - 3 * y ^ 2) - b₀ + A₀)
    (hI₀ : I / y = α₀ * (3 * x ^ 2 - y ^ 2) - b₀ + B₀)
    (hR₁ : R / r = α₁ * (r ^ 2 - 3 * v ^ 2) - b₁ + A₁)
    (hI₁ : I / v = α₁ * (3 * r ^ 2 - v ^ 2) - b₁ + B₁) : False := by
  have hreal := div_le_div_of_nonneg_left hR hx hxr
  have himag := div_le_div_of_nonneg_left hI hv hvy
  rw [hR₀, hR₁] at hreal
  rw [hI₀, hI₁] at himag
  have hsq : v ^ 2 ≤ y ^ 2 := by nlinarith only [hv, hvy]
  have hterm₀ := mul_nonneg (sub_pos.mpr hα).le (sq_nonneg y)
  have hterm₁ := mul_nonneg hα₁.le (sub_nonneg.mpr hsq)
  nlinarith only [hreal, himag, hterm₀, hterm₁, hC₀, hC₁, hgap]

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
open Filter Topology
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open DerivativeChainPrivate
theorem sixth12_positive_phase_of_inverse (Γ z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 17/20≤z.re^2)
    (hroot : sixth12G (z⁻¹^2) (Γ/z^3)=0) : 0<(Γ/z).im := by
  have hz : z≠0 := by intro he; simp [he] at hx
  have ht : ‖z⁻¹^2‖≤19/16 := by rw [norm_pow]; linarith [sixth12_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth12_branch_cover (z⁻¹^2) (Γ/z^3) ht hroot
  have hg:=sixth12_branch_graph i Γ z hz hi.symm
  have hc:=sixth12_branch_correction_bounds i z hx hy hX
  have hα:=(sixth12_branch_scalar_bounds i).1
  have hαpos : 0<sixth12AlphaLower i := by fin_cases i <;> norm_num [sixth12AlphaLower]
  have hgap0 : sixth12CorrectionBudget i<sixth12AlphaLower i*(17/20) := by
    fin_cases i <;> norm_num [sixth12CorrectionBudget,sixth12AlphaLower]
  apply inverse_graph_positive_phase_budget Γ z (sixth12Remainder i z)
    (sixth12Alpha i) (sixth12Slope i) (sixth12CorrectionBudget i) (17/20) hx hy
    (by nlinarith [sq_nonneg z.im]) (by linarith) (by nlinarith) (abs_le.mp hc.1).2 (abs_le.mp hc.2).1 hg

theorem sixth12_inverse_conjugate (t w : ℂ) (h : sixth12G t w=0) :
    sixth12G (starRingEnd ℂ t) (starRingEnd ℂ w)=0 := by
  simpa only [sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4,map_add,map_sub,map_mul,map_pow,
    map_neg,map_ofNat,map_zero] using congrArg (starRingEnd ℂ) h

theorem sixth12_inverse_positive_im (Γ z : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hx : 0<z.re) (hX : 17/20≤z.re^2)
    (hroot : sixth12G (z⁻¹^2) (Γ/z^3)=0) : 0<z.im := by
  have hz : z≠0 := by intro he; simp [he] at hx
  have hy : 0≤z.im := by
    by_contra hn
    have hneg : z.im<0 := lt_of_not_ge hn
    have hc:=sixth12_inverse_conjugate (z⁻¹^2) (Γ/z^3) hroot
    have hroot' : sixth12G ((starRingEnd ℂ z)⁻¹^2)
        ((starRingEnd ℂ Γ)/(starRingEnd ℂ z)^3)=0 := by simpa only [map_pow,map_inv₀,map_div₀] using hc
    have hp:=sixth12_positive_phase_of_inverse (starRingEnd ℂ Γ) (starRingEnd ℂ z)
      (by simpa using hx) (by simpa using neg_pos.mpr hneg) (by simpa using hX) hroot'
    have hrat : 0≤(Γ/z).im := by
      rw [Complex.div_im,←sub_div]
      exact div_nonneg (by nlinarith [mul_nonneg hI.le hx.le,mul_nonpos_of_nonneg_of_nonpos hR hneg.le])
        (Complex.normSq_nonneg z)
    have he : (starRingEnd ℂ Γ)/(starRingEnd ℂ z)=starRingEnd ℂ (Γ/z) := by simp
    rw [he,Complex.conj_im] at hp
    linarith
  by_contra hn
  have hzero : z.im=0 := le_antisymm (le_of_not_gt hn) hy
  have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hzero]
  have ht : ‖z⁻¹^2‖≤19/16 := by rw [norm_pow]; linarith [sixth12_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth12_branch_cover (z⁻¹^2) (Γ/z^3) ht hroot
  have hu : |z.re⁻¹^2|≤2 := by
    have ht2 : ‖z⁻¹^2‖≤2 := by linarith
    rw [he] at ht2
    simpa only [←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs] using ht2
  have hr:=(Classical.choose_spec sixth12_complete_validated_inverse).2.2.1 i (z.re⁻¹^2) hu
  change (sixth12InverseBranches i ((z.re⁻¹^2:ℝ):ℂ)).im=0 at hr
  have hW : (sixth12InverseBranches i (z⁻¹^2)).im=0 := by
    rw [he]
    simpa only [←Complex.ofReal_inv,←Complex.ofReal_pow] using hr
  have hΓ : Γ=sixth12InverseBranches i (z⁻¹^2)*z^3 := by rw [←hi]; field_simp
  have hΓI : Γ.im=0 := by
    rw [hΓ,Complex.mul_im,hW,zero_mul,add_zero,he]
    simp [←Complex.ofReal_pow]
  linarith
end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
theorem sixth11_centres_are_polynomials (i : Fin 3) (t : ℂ) :
    realPowerPolynomial (sixth11InverseCoefficients i) t=sixth11InverseCentres i t := by
  fin_cases i <;> rfl
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

 theorem sixth11_branch_certificate (i : Fin 3) :
    (∀ t,sixth11InverseBranches i t=(sixth11Alpha i:ℂ)-(sixth11Slope i:ℂ)*t+
      t^2*(realPowerPolynomial (fun k : Fin 23 => sixth11InverseCoefficients i k.succ.succ) t+
        certifiedGraphTail (sixth11InverseBranches i) (realPowerPolynomial (sixth11InverseCoefficients i)) t)) ∧
    |sixth11Alpha i-sixth11InverseCoefficients i 0|≤1/100000000 ∧
    |sixth11Slope i+sixth11InverseCoefficients i 1|≤1/100000000 ∧
    DifferentiableOn ℂ (certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i))) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i)) t‖≤1/100000000) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i)) (x:ℂ)).im=0) := by
  have hf:=Classical.choose_spec sixth11_complete_validated_inverse
  apply certified_polynomial_graph 23 (sixth11InverseCoefficients i) (sixth11InverseBranches i)
    (1/100000000) (hf.2.1 i)
  · intro t ht
    rw [sixth11_centres_are_polynomials]
    exact (hf.1 i t ht.le).1
  · intro x hx
    exact hf.2.2.1 i x hx.le

theorem sixth11_branch_scalar_bounds (i : Fin 3) :
    sixth11AlphaLower i<sixth11Alpha i ∧ sixth11Alpha i<sixth11AlphaUpper i ∧
    sixth11SlopeLower i<sixth11Slope i ∧ sixth11Slope i<sixth11SlopeUpper i := by
  obtain ⟨ha,hA,hb,hB⟩:=sixth11_initial_coefficient_bounds i
  have hα:=abs_le.mp (sixth11_branch_certificate i).2.1
  have hb':=abs_le.mp (sixth11_branch_certificate i).2.2.1
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sixth11_branch_graph (i : Fin 3) (Γ z : ℂ) (hz : z≠0)
    (hv : sixth11InverseBranches i (z⁻¹^2)=Γ/z^3) :
    Γ/z=(sixth11Alpha i:ℂ)*z^2-(sixth11Slope i:ℂ)+sixth11Remainder i z/z :=
  certified_polynomial_graph_at 23 (sixth11InverseCoefficients i) (sixth11InverseBranches i)
    (sixth11_branch_certificate i).1 Γ z hz hv

theorem sixth11_branch_cover (t v : ℂ) (ht : ‖t‖≤5/4) (hv : sixth11G t v=0) :
    ∃ i,v=sixth11InverseBranches i t :=
  (Classical.choose_spec sixth11_complete_validated_inverse).2.2.2 t v ht hv
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial

noncomputable def sixth10InverseCentres (i : Fin 3) : ℂ → ℂ :=
  ![sixth10OneP,sixth10TwoP,sixth10ThreeP] i
noncomputable def sixth10InverseEquation (t : ℂ) : Polynomial ℂ :=
  C (sixth10G0 t)+C (sixth10G1 t)*X+C (sixth10G2 t)*X^2-C 60*X^3

theorem sixth10_inverse_equation_eval (t w : ℂ) :
    (sixth10InverseEquation t).eval w=sixth10G t w := by
  simp [sixth10InverseEquation,sixth10G]

theorem sixth10_inverse_equation_nonzero (t : ℂ) : sixth10InverseEquation t≠0 := by
  intro h
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff 3) h
  norm_num [sixth10InverseEquation,coeff_add,coeff_sub,coeff_C_mul_X,coeff_C_mul_X_pow] at hh

theorem sixth10_inverse_equation_degree (t : ℂ) : (sixth10InverseEquation t).natDegree≤3 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · have hh : (C (sixth10G1 t)*X).natDegree≤1 := by
          simpa using natDegree_C_mul_X_pow_le (sixth10G1 t) 1
        exact hh.trans (by omega)
    · exact (natDegree_C_mul_X_pow_le (sixth10G2 t) 2).trans (by omega)
  · exact natDegree_C_mul_X_pow_le 60 3

theorem sixth10_inverse_cover (W : Fin 3 → ℂ → ℂ)
    (hnear : ∀ i t,‖t‖≤2 → ‖W i t-sixth10InverseCentres i t‖≤1/100000000)
    (hroot : ∀ i t,‖t‖≤2 → sixth10G t (W i t)=0)
    (t v : ℂ) (ht : ‖t‖≤3/2) (hv : sixth10G t v=0) : ∃ i,v=W i t := by
  have ht2 : ‖t‖≤2 := by linarith
  have h10 : W 1 t≠W 0 t := certified_roots_distinct
    (sixth10TwoP t) (sixth10OneP t) (W 1 t) (W 0 t) (1/100000000) (1/2)
    (by norm_num) (sixth10_centres_separated_two t ht) (hnear 1 t ht2) (hnear 0 t ht2)
  have h20 : W 2 t≠W 0 t := certified_roots_distinct
    (sixth10ThreeP t) (sixth10OneP t) (W 2 t) (W 0 t) (1/100000000) (1/2)
    (by norm_num) (sixth10_centres_separated_three t ht) (hnear 2 t ht2) (hnear 0 t ht2)
  have h21 : W 2 t≠W 1 t := certified_roots_distinct
    (sixth10ThreeP t) (sixth10TwoP t) (W 2 t) (W 1 t) (1/100000000) (1/2)
    (by norm_num) (sixth10_centres_separated_fast t ht) (hnear 2 t ht2) (hnear 1 t ht2)
  have hinj : Function.Injective (fun i => W i t) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  apply finite_polynomial_roots_cover 3 (sixth10InverseEquation t)
    (sixth10_inverse_equation_nonzero t) (sixth10_inverse_equation_degree t) (fun i => W i t) hinj
  · intro i
    rw [sixth10_inverse_equation_eval]
    exact hroot i t ht2
  · rw [sixth10_inverse_equation_eval]
    exact hv

theorem sixth10_complete_validated_inverse :
    ∃ W : Fin 3 → ℂ → ℂ,
      (∀ i t,‖t‖≤2 → ‖W i t-sixth10InverseCentres i t‖≤1/100000000 ∧ sixth10G t (W i t)=0) ∧
      (∀ i,DifferentiableOn ℂ (W i) (Metric.ball 0 2)) ∧
      (∀ i (x : ℝ),|x|≤2 → (W i (x:ℂ)).im=0) ∧
      (∀ t v : ℂ,‖t‖≤3/2 → sixth10G t v=0 → ∃ i,v=W i t) := by
  obtain ⟨W0,h0,d0,r0⟩ := sixth10One_validated_inverse
  obtain ⟨W1,h1,d1,r1⟩ := sixth10Two_validated_inverse
  obtain ⟨W2,h2,d2,r2⟩ := sixth10Three_validated_inverse
  let W : Fin 3 → ℂ → ℂ := ![W0,W1,W2]
  have hb : ∀ i t,‖t‖≤2 → ‖W i t-sixth10InverseCentres i t‖≤1/100000000 ∧ sixth10G t (W i t)=0 := by
    intro i t ht
    fin_cases i
    · exact h0 t ht
    · exact h1 t ht
    · exact h2 t ht
  refine ⟨W,hb,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact d0
    · exact d1
    · exact d2
  · intro i x hx
    fin_cases i
    · exact r0 x hx
    · exact r1 x hx
    · exact r2 x hx
  · intro t v ht hv
    exact sixth10_inverse_cover W (fun i u hu => (hb i u hu).1)
      (fun i u hu => (hb i u hu).2) t v ht hv
end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
theorem sixth10_centres_are_polynomials (i : Fin 3) (t : ℂ) :
    realPowerPolynomial (sixth10InverseCoefficients i) t=sixth10InverseCentres i t := by
  fin_cases i <;> rfl
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

noncomputable def sixth10InverseBranches : Fin 3 → ℂ → ℂ :=
  Classical.choose sixth10_complete_validated_inverse
noncomputable def sixth10Alpha (i : Fin 3) : ℝ := certifiedGraphAlpha (sixth10InverseBranches i)
noncomputable def sixth10Slope (i : Fin 3) : ℝ := certifiedGraphSlope (sixth10InverseBranches i)
noncomputable def sixth10Remainder (i : Fin 3) (z : ℂ) : ℂ :=
  certifiedPolynomialRemainder (sixth10InverseCoefficients i) (sixth10InverseBranches i) z

 theorem sixth10_branch_certificate (i : Fin 3) :
    (∀ t,sixth10InverseBranches i t=(sixth10Alpha i:ℂ)-(sixth10Slope i:ℂ)*t+
      t^2*(realPowerPolynomial (fun k : Fin 31 => sixth10InverseCoefficients i k.succ.succ) t+
        certifiedGraphTail (sixth10InverseBranches i) (realPowerPolynomial (sixth10InverseCoefficients i)) t)) ∧
    |sixth10Alpha i-sixth10InverseCoefficients i 0|≤1/100000000 ∧
    |sixth10Slope i+sixth10InverseCoefficients i 1|≤1/100000000 ∧
    DifferentiableOn ℂ (certifiedGraphTail (sixth10InverseBranches i)
      (realPowerPolynomial (sixth10InverseCoefficients i))) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail (sixth10InverseBranches i)
      (realPowerPolynomial (sixth10InverseCoefficients i)) t‖≤1/100000000) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail (sixth10InverseBranches i)
      (realPowerPolynomial (sixth10InverseCoefficients i)) (x:ℂ)).im=0) := by
  have hf:=Classical.choose_spec sixth10_complete_validated_inverse
  apply certified_polynomial_graph 31 (sixth10InverseCoefficients i) (sixth10InverseBranches i)
    (1/100000000) (hf.2.1 i)
  · intro t ht
    rw [sixth10_centres_are_polynomials]
    exact (hf.1 i t ht.le).1
  · intro x hx
    exact hf.2.2.1 i x hx.le

theorem sixth10_branch_scalar_bounds (i : Fin 3) :
    sixth10AlphaLower i<sixth10Alpha i ∧ sixth10Alpha i<sixth10AlphaUpper i ∧
    sixth10SlopeLower i<sixth10Slope i ∧ sixth10Slope i<sixth10SlopeUpper i := by
  obtain ⟨ha,hA,hb,hB⟩:=sixth10_initial_coefficient_bounds i
  have hα:=abs_le.mp (sixth10_branch_certificate i).2.1
  have hb':=abs_le.mp (sixth10_branch_certificate i).2.2.1
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sixth10_branch_graph (i : Fin 3) (Γ z : ℂ) (hz : z≠0)
    (hv : sixth10InverseBranches i (z⁻¹^2)=Γ/z^3) :
    Γ/z=(sixth10Alpha i:ℂ)*z^2-(sixth10Slope i:ℂ)+sixth10Remainder i z/z :=
  certified_polynomial_graph_at 31 (sixth10InverseCoefficients i) (sixth10InverseBranches i)
    (sixth10_branch_certificate i).1 Γ z hz hv

theorem sixth10_branch_cover (t v : ℂ) (ht : ‖t‖≤3/2) (hv : sixth10G t v=0) :
    ∃ i,v=sixth10InverseBranches i t :=
  (Classical.choose_spec sixth10_complete_validated_inverse).2.2.2 t v ht hv
end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation

theorem sixth_unit_octic_scalar_bounds :
    2886/1000<sixthUnitOcticAlpha ∧ sixthUnitOcticAlpha<2887/1000 ∧
    1933/1000<sixthUnitOcticSlope ∧ sixthUnitOcticSlope<1934/1000 := by
  have hs:=Real.sq_sqrt (by norm_num : (0:ℝ)≤429)
  have hp:=Real.sqrt_nonneg 429
  dsimp [sixthUnitOcticAlpha,sixthUnitOcticSlope]
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

theorem sixth9_selected_scalar_gaps :
    0<sixth9Alpha 0 ∧ sixth9Alpha 0<sixthUnitOcticAlpha ∧
    73/250<sixthUnitOcticSlope-sixth9Slope 0 ∧
    11/100<sixth9Slope 0-(7/10)*sixth9Alpha 0 := by
  have hi:=sixth_unit_octic_scalar_bounds
  have ho:=sixth9_branch_scalar_bounds 0
  norm_num [sixth9AlphaLower,sixth9AlphaUpper,sixth9SlopeLower,sixth9SlopeUpper] at ho
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation

theorem sixth10_selected_scalar_gaps :
    0<sixth10Alpha 0 ∧ sixth10Alpha 0<sixth9Alpha 0 ∧
    39/200<sixth9Slope 0-sixth10Slope 0 ∧
    17/250<sixth10Slope 0-(4/5)*sixth10Alpha 0 := by
  have hin:=sixth9_branch_scalar_bounds 0
  have hout:=sixth10_branch_scalar_bounds 0
  norm_num [sixth9AlphaLower,sixth9AlphaUpper,sixth9SlopeLower,sixth9SlopeUpper] at hin
  norm_num [sixth10AlphaLower,sixth10AlphaUpper,sixth10SlopeLower,sixth10SlopeUpper] at hout
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sixth10_fast_scalar_gaps (i : Fin 3) (hi : i≠0) :
    0≤ sixth10Alpha i ∧ sixth9Alpha 0<sixth10Alpha i ∧
    3*sixth9Alpha 0<8*sixth10Alpha i/3 ∧
    sixth10Slope i-sixth9Slope 0+11/100+sixth10CorrectionBudget i<
      (sixth10Alpha i-sixth9Alpha 0)*(7/10) ∧
    2*sixth10Slope i/3-sixth9Slope 0+4*sixth10CorrectionBudget i/3<
      (8*sixth10Alpha i/3-3*sixth9Alpha 0)*(7/10) := by
  have hin:=sixth9_branch_scalar_bounds 0
  norm_num [sixth9AlphaLower,sixth9AlphaUpper,sixth9SlopeLower,sixth9SlopeUpper] at hin
  fin_cases i
  · exact (hi rfl).elim
  · have hout:=sixth10_branch_scalar_bounds (1:Fin 3)
    change (1063/250:ℝ)<sixth10Alpha 1 ∧ sixth10Alpha 1<(4253/1000) ∧
      (2581/1000:ℝ)<sixth10Slope 1 ∧ sixth10Slope 1<(1291/500) at hout
    change 0≤ sixth10Alpha 1 ∧ sixth9Alpha 0<sixth10Alpha 1 ∧
      3*sixth9Alpha 0<8*sixth10Alpha 1/3 ∧
      sixth10Slope 1-sixth9Slope 0+11/100+(63/250)<
        (sixth10Alpha 1-sixth9Alpha 0)*(7/10) ∧
      2*sixth10Slope 1/3-sixth9Slope 0+4*(63/250)/3<
        (8*sixth10Alpha 1/3-3*sixth9Alpha 0)*(7/10)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · have hout:=sixth10_branch_scalar_bounds (2:Fin 3)
    change (35381/1000:ℝ)<sixth10Alpha 2 ∧ sixth10Alpha 2<(17691/500) ∧
      (2763/250:ℝ)<sixth10Slope 2 ∧ sixth10Slope 2<(11053/1000) at hout
    change 0≤ sixth10Alpha 2 ∧ sixth9Alpha 0<sixth10Alpha 2 ∧
      3*sixth9Alpha 0<8*sixth10Alpha 2/3 ∧
      sixth10Slope 2-sixth9Slope 0+11/100+(153/250)<
        (sixth10Alpha 2-sixth9Alpha 0)*(7/10) ∧
      2*sixth10Slope 2/3-sixth9Slope 0+4*(153/250)/3<
        (8*sixth10Alpha 2/3-3*sixth9Alpha 0)*(7/10)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation

theorem sixth11_selected_scalar_gaps :
    0<sixth11Alpha 0 ∧ sixth11Alpha 0<sixth10Alpha 0 ∧
    61/500<sixth10Slope 0-sixth11Slope 0 ∧
    81/2000<sixth11Slope 0-(17/20)*sixth11Alpha 0 := by
  have hin:=sixth10_branch_scalar_bounds 0
  have hout:=sixth11_branch_scalar_bounds 0
  norm_num [sixth10AlphaLower,sixth10AlphaUpper,sixth10SlopeLower,sixth10SlopeUpper] at hin
  norm_num [sixth11AlphaLower,sixth11AlphaUpper,sixth11SlopeLower,sixth11SlopeUpper] at hout
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sixth11_fast_scalar_gaps (i : Fin 3) (hi : i≠0) :
    0≤ sixth11Alpha i ∧ sixth10Alpha 0<sixth11Alpha i ∧
    3*sixth10Alpha 0<8*sixth11Alpha i/3 ∧
    sixth11Slope i-sixth10Slope 0+17/250+sixth11CorrectionBudget i<
      (sixth11Alpha i-sixth10Alpha 0)*(4/5) ∧
    2*sixth11Slope i/3-sixth10Slope 0+4*sixth11CorrectionBudget i/3<
      (8*sixth11Alpha i/3-3*sixth10Alpha 0)*(4/5) := by
  have hin:=sixth10_branch_scalar_bounds 0
  norm_num [sixth10AlphaLower,sixth10AlphaUpper,sixth10SlopeLower,sixth10SlopeUpper] at hin
  fin_cases i
  · exact (hi rfl).elim
  · have hout:=sixth11_branch_scalar_bounds (1:Fin 3)
    change (1349/500:ℝ)<sixth11Alpha 1 ∧ sixth11Alpha 1<(2699/1000) ∧
      (389/200:ℝ)<sixth11Slope 1 ∧ sixth11Slope 1<(973/500) at hout
    change 0≤ sixth11Alpha 1 ∧ sixth10Alpha 0<sixth11Alpha 1 ∧
      3*sixth10Alpha 0<8*sixth11Alpha 1/3 ∧
      sixth11Slope 1-sixth10Slope 0+17/250+(181/1000)<
        (sixth11Alpha 1-sixth10Alpha 0)*(4/5) ∧
      2*sixth11Slope 1/3-sixth10Slope 0+4*(181/1000)/3<
        (8*sixth11Alpha 1/3-3*sixth10Alpha 0)*(4/5)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · have hout:=sixth11_branch_scalar_bounds (2:Fin 3)
    change (12489/1000:ℝ)<sixth11Alpha 2 ∧ sixth11Alpha 2<(1249/100) ∧
      (5481/1000:ℝ)<sixth11Slope 2 ∧ sixth11Slope 2<(2741/500) at hout
    change 0≤ sixth11Alpha 2 ∧ sixth10Alpha 0<sixth11Alpha 2 ∧
      3*sixth10Alpha 0<8*sixth11Alpha 2/3 ∧
      sixth11Slope 2-sixth10Slope 0+17/250+(323/1000)<
        (sixth11Alpha 2-sixth10Alpha 0)*(4/5) ∧
      2*sixth11Slope 2/3-sixth10Slope 0+4*(323/1000)/3<
        (8*sixth11Alpha 2/3-3*sixth10Alpha 0)*(4/5)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation

theorem sixth12_selected_scalar_gaps :
    1<sixth12Alpha 0 ∧ sixth12Alpha 0<sixth11Alpha 0 ∧
    77/1000<sixth11Slope 0-sixth12Slope 0 ∧
    23/1000<sixth12Slope 0-(17/20)*sixth12Alpha 0 ∧
    1/25<sixth12Slope 0-1 := by
  have hin:=sixth11_branch_scalar_bounds 0
  have hout:=sixth12_branch_scalar_bounds 0
  norm_num [sixth11AlphaLower,sixth11AlphaUpper,sixth11SlopeLower,sixth11SlopeUpper] at hin
  norm_num [sixth12AlphaLower,sixth12AlphaUpper,sixth12SlopeLower,sixth12SlopeUpper] at hout
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem sixth12_fast_scalar_gaps (i : Fin 4) (hi : i≠0) :
    0≤ sixth12Alpha i ∧ sixth11Alpha 0<sixth12Alpha i ∧
    3*sixth11Alpha 0<8*sixth12Alpha i/3 ∧
    sixth12Slope i-sixth11Slope 0+81/2000-sixth12RealLowerBudget i<
      (sixth12Alpha i-sixth11Alpha 0)*(17/20) ∧
    2*sixth12Slope i/3-sixth11Slope 0+4*sixth12CorrectionBudget i/3<
      (8*sixth12Alpha i/3-3*sixth11Alpha 0)*(17/20) := by
  have hin:=sixth11_branch_scalar_bounds 0
  norm_num [sixth11AlphaLower,sixth11AlphaUpper,sixth11SlopeLower,sixth11SlopeUpper] at hin
  fin_cases i
  · exact (hi rfl).elim
  · have hout:=sixth12_branch_scalar_bounds (1:Fin 4)
    change (1853/1000:ℝ)<sixth12Alpha 1 ∧ sixth12Alpha 1<(927/500) ∧
      (1529/1000:ℝ)<sixth12Slope 1 ∧ sixth12Slope 1<(153/100) at hout
    change 0≤ sixth12Alpha 1 ∧ sixth11Alpha 0<sixth12Alpha 1 ∧
      3*sixth11Alpha 0<8*sixth12Alpha 1/3 ∧
      sixth12Slope 1-sixth11Slope 0+81/2000-(0)<
        (sixth12Alpha 1-sixth11Alpha 0)*(17/20) ∧
      2*sixth12Slope 1/3-sixth11Slope 0+4*(109/1000)/3<
        (8*sixth12Alpha 1/3-3*sixth11Alpha 0)*(17/20)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · have hout:=sixth12_branch_scalar_bounds (2:Fin 4)
    change (5793/1000:ℝ)<sixth12Alpha 2 ∧ sixth12Alpha 2<(2897/500) ∧
      (169/50:ℝ)<sixth12Slope 2 ∧ sixth12Slope 2<(3381/1000) at hout
    change 0≤ sixth12Alpha 2 ∧ sixth11Alpha 0<sixth12Alpha 2 ∧
      3*sixth11Alpha 0<8*sixth12Alpha 2/3 ∧
      sixth12Slope 2-sixth11Slope 0+81/2000-(0)<
        (sixth12Alpha 2-sixth11Alpha 0)*(17/20) ∧
      2*sixth12Slope 2/3-sixth11Slope 0+4*(13/40)/3<
        (8*sixth12Alpha 2/3-3*sixth11Alpha 0)*(17/20)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · have hout:=sixth12_branch_scalar_bounds (3:Fin 4)
    change (25809/250:ℝ)<sixth12Alpha 3 ∧ sixth12Alpha 3<(103237/1000) ∧
      (22011/1000:ℝ)<sixth12Slope 3 ∧ sixth12Slope 3<(5503/250) at hout
    change 0≤ sixth12Alpha 3 ∧ sixth11Alpha 0<sixth12Alpha 3 ∧
      3*sixth11Alpha 0<8*sixth12Alpha 3/3 ∧
      sixth12Slope 3-sixth11Slope 0+81/2000-(-447/1000)<
        (sixth12Alpha 3-sixth11Alpha 0)*(17/20) ∧
      2*sixth12Slope 3/3-sixth11Slope 0+4*(447/1000)/3<
        (8*sixth12Alpha 3/3-3*sixth11Alpha 0)*(17/20)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DerivativeChainContinuation
open Polynomial
 theorem sixth_unit_source_expansion (β : ℂ) :
    ((X^3-X-C β)^6 : Polynomial ℂ)=
      C (1)*X^18 +
      C (-6)*X^16 +
      C (-6*β)*X^15 +
      C (15)*X^14 +
      C (30*β)*X^13 +
      C (15*β^2 - 20)*X^12 +
      C (-60*β)*X^11 +
      C (15 - 60*β^2)*X^10 +
      C (-20*β^3 + 60*β)*X^9 +
      C (90*β^2 - 6)*X^8 +
      C (60*β^3 - 30*β)*X^7 +
      C (15*β^4 - 60*β^2 + 1)*X^6 +
      C (-60*β^3 + 6*β)*X^5 +
      C (-30*β^4 + 15*β^2)*X^4 +
      C (-6*β^5 + 20*β^3)*X^3 +
      C (15*β^4)*X^2 +
      C (6*β^5)*X^1 +
      C (β^6)*X^0 := by
  apply Polynomial.funext
  intro z
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_ofNat]
  ring

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DerivativeChainContinuation
open Polynomial

theorem sixth_unit_row12_inverse_identity (Γ z : ℂ) (hz : z≠0) :
    (derivative^[6] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=
      720*z^12*sixth12G (z⁻¹^2) (Γ/z^3) := by
  rw [sixth_unit_source_expansion]
  simp only [iterate_map_add,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    eval_add,eval_mul,eval_C,eval_pow,eval_X]
  norm_num [Nat.descFactorial,sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4]
  field_simp [hz]
  <;> ring

theorem sixth_unit_row12_leading_coefficient (Γ : ℂ) :
    (derivative^[6] ((X^3-X-C Γ)^6 : Polynomial ℂ)).coeff 12=13366080 := by
  rw [sixth_unit_source_expansion]
  simp only [iterate_map_add,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    coeff_add,coeff_C_mul]
  norm_num [Nat.descFactorial,coeff_X_pow,coeff_X,coeff_one]

theorem sixth_unit_row12_actual_parent (Γ w : ℂ)
    (hcritical : (derivative^[7] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval w=0) :
    ∃ z : ℂ,(derivative^[6] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0 ∧ w.re≤z.re := by
  let p : Polynomial ℂ:=derivative^[6] ((X^3-X-C Γ)^6)
  have hc : p.coeff 12≠0 := by
    change (derivative^[6] ((X^3-X-C Γ)^6 : Polynomial ℂ)).coeff 12≠0
    rw [sixth_unit_row12_leading_coefficient]
    norm_num
  have hd : 0<p.natDegree := lt_of_lt_of_le (by norm_num : (0:ℕ)<12) (le_natDegree_of_ne_zero hc)
  apply DerivativeChainPrivate.derivative_real_supporting_parent p hd w
  simpa only [p,Function.iterate_succ_apply'] using hcritical

theorem sixth_unit_row12_inverse_of_actual (Γ z : ℂ) (hz : z≠0)
    (hroot : (derivative^[6] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0) :
    sixth12G (z⁻¹^2) (Γ/z^3)=0 := by
  rw [sixth_unit_row12_inverse_identity Γ z hz] at hroot
  have hn : (720:ℂ)*z^12≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  exact (mul_eq_zero.mp hroot).resolve_left hn
end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainPrivate

theorem fast_graph_northeast_impossible
    (α₀ α₁ b₀ b₁ A₁ B₀ B₁ Xmin K R I x y r v : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hxr : x ≤ r) (hyv : y ≤ v)
    (hR : 0 ≤ R) (hI : 0 ≤ I) (hX : Xmin ≤ x^2)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα : 3*α₀ < 8*α₁/3)
    (hB₀ : B₀ ≤ 0) (hcorrection : -K ≤ B₁-A₁/3)
    (hgap : 2*b₁/3-b₀+K < (8*α₁/3-3*α₀)*Xmin)
    (hI₀ : I/y = α₀*(3*x^2-y^2)-b₀+B₀)
    (hR₁ : R/r = α₁*(r^2-3*v^2)-b₁+A₁)
    (hI₁ : I/v = α₁*(3*r^2-v^2)-b₁+B₁) : False := by
  have hr : 0 < r := lt_of_lt_of_le hx hxr
  have hv : 0 < v := lt_of_lt_of_le hy hyv
  have hcmp := div_le_div_of_nonneg_left hI hy hyv
  rw [hI₀,hI₁] at hcmp
  have hrr : x^2 ≤ r^2 := by nlinarith only [hx,hxr]
  have hmul := mul_le_mul_of_nonneg_left hrr hα₁
  have hyterm := mul_nonneg hα₀ (sq_nonneg y)
  have hreal : 0 ≤ α₁*(r^2-3*v^2)-b₁+A₁ := by rw [← hR₁]; positivity
  have hxmin := mul_le_mul_of_nonneg_left hX (show 0 ≤ 8*α₁/3-3*α₀ by linarith)
  nlinarith only [hcmp,hmul,hyterm,hreal,hxmin,hgap,hB₀,hcorrection]

end DerivativeChainPrivate

namespace DerivativeChainPrivate

end DerivativeChainPrivate

namespace DerivativeChainPrivate

end DerivativeChainPrivate

namespace DerivativeChainPrivate

theorem inverse_graph_large_slope_southeast_impossible
    (R x y r v α₀ α₁ b₀ b₁ A₀ A₁ W K₀ K₁ : ℝ)
    (hR : 0 ≤ R) (hx : 0 < x) (hv : 0 ≤ v) (hxr : x ≤ r) (hvy : v ≤ y)
    (hW : W ≤ x^2-3*y^2) (hα₁ : 0 ≤ α₁) (hα : α₀ < α₁)
    (hA₀ : A₀ ≤ K₀) (hA₁ : K₁ ≤ A₁)
    (hgap : b₁-b₀+K₀-K₁ < (α₁-α₀)*W)
    (hR₀ : R/x = α₀*(x^2-3*y^2)-b₀+A₀)
    (hR₁ : R/r = α₁*(r^2-3*v^2)-b₁+A₁) : False := by
  have hreal := div_le_div_of_nonneg_left hR hx hxr
  rw [hR₀,hR₁] at hreal
  have hsqx : x^2 ≤ r^2 := by nlinarith only [hx,hxr]
  have hsqy : v^2 ≤ y^2 := by nlinarith only [hv,hvy]
  have hdiff : 0 ≤ (r^2-3*v^2)-(x^2-3*y^2) := by linarith only [hsqx,hsqy]
  have hmul := mul_nonneg hα₁ hdiff
  have hprod := mul_le_mul_of_nonneg_left hW (sub_nonneg.mpr hα.le)
  nlinarith only [hreal,hmul,hprod,hgap,hA₀,hA₁]

end DerivativeChainPrivate

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate

theorem selected_sixth_unit_duodecic_step (Γ w E : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hwx : 0<w.re) (hwy : 0<w.im) (hwX : 17/20≤w.re^2)
    (hwroot : (derivative^[7] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval w=0)
    (hwinv : Γ/w=((sixth11Alpha 0):ℂ)*w^2-((sixth11Slope 0):ℂ)+E/w)
    (hwA : E.re/w.re≤81/2000) (hwB : E.im/w.im≤0)
    (hwC : (3*(E.re/w.re)-E.im/w.im)/2≤77/1000)
    (hwW : 17/20≤w.re^2-3*w.im^2) :
    ∃ z : ℂ,(derivative^[6] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0 ∧
      w.re≤z.re ∧ w.im≤z.im ∧ 0<z.im ∧ 17/20<z.re^2 ∧
      Γ/z=(sixth12Alpha 0:ℂ)*z^2-(sixth12Slope 0:ℂ)+sixth12Remainder 0 z/z ∧
      0<(sixth12Remainder 0 z).re/z.re ∧ (sixth12Remainder 0 z).re/z.re≤23/1000 ∧
      (sixth12Remainder 0 z).im/z.im<0 ∧
      0≤(3*((sixth12Remainder 0 z).re/z.re)-(sixth12Remainder 0 z).im/z.im)/2 ∧
      (3*((sixth12Remainder 0 z).re/z.re)-(sixth12Remainder 0 z).im/z.im)/2≤1/25 ∧
      17/20≤z.re^2-3*z.im^2 := by
  have hw : w≠0 := by intro he; simp [he] at hwx
  obtain ⟨hr0,hi0,_⟩:=cubic_graph_coordinate_parts Γ w E (sixth11Alpha 0) (sixth11Slope 0) hw hwinv
  have hR0 : Γ.re/w.re=(sixth11Alpha 0)*(w.re^2-3*w.im^2)-(sixth11Slope 0)+E.re/w.re := by
    rw [hr0]; field_simp
  have hI0 : Γ.im/w.im=(sixth11Alpha 0)*(3*w.re^2-w.im^2)-(sixth11Slope 0)+E.im/w.im := by
    rw [hi0]; field_simp
  obtain ⟨z,hzroot,hxz⟩:=sixth_unit_row12_actual_parent Γ w hwroot
  have hx : 0<z.re := lt_of_lt_of_le hwx hxz
  have hX : 17/20≤z.re^2 := by nlinarith only [hwX,hwx,hxz]
  have hz : z≠0 := by intro he; simp [he] at hx
  have hG:=sixth_unit_row12_inverse_of_actual Γ z hz hzroot
  have hy:=sixth12_inverse_positive_im Γ z hR hI hx hX hG
  have ht : ‖z⁻¹^2‖≤19/16 := by rw [norm_pow]; linarith [sixth12_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth12_branch_cover (z⁻¹^2) (Γ/z^3) ht hG
  have hgraph:=sixth12_branch_graph i Γ z hz hi.symm
  obtain ⟨hr1,hi1,_⟩:=cubic_graph_coordinate_parts Γ z (sixth12Remainder i z) (sixth12Alpha i) (sixth12Slope i) hz hgraph
  have hR1 : Γ.re/z.re=sixth12Alpha i*(z.re^2-3*z.im^2)-sixth12Slope i+(sixth12Remainder i z).re/z.re := by
    rw [hr1]; field_simp
  have hI1 : Γ.im/z.im=sixth12Alpha i*(3*z.re^2-z.im^2)-sixth12Slope i+(sixth12Remainder i z).im/z.im := by
    rw [hi1]; field_simp
  have hselected : i=0 := by
    by_contra hne
    obtain ⟨hα,hαdiff,h3gap,hSE,hNE⟩:=sixth12_fast_scalar_gaps i hne
    obtain ⟨hA,hB⟩:=sixth12_branch_correction_bounds i z hx hy hX
    have hAlo:=sixth12_branch_real_lower i z hx hy hX
    have hα0 : 0≤ (sixth11Alpha 0) := sixth11_selected_scalar_gaps.1.le
    by_cases hvy : z.im≤w.im
    · apply inverse_graph_large_slope_southeast_impossible Γ.re w.re w.im z.re z.im
        (sixth11Alpha 0) (sixth12Alpha i) (sixth11Slope 0) (sixth12Slope i)
        (E.re/w.re) ((sixth12Remainder i z).re/z.re) (17/20) (81/2000) (sixth12RealLowerBudget i)
        hR hwx hy.le hxz hvy hwW hα hαdiff hwA hAlo
        (by linarith) hR0 hR1
    · apply fast_graph_northeast_impossible (sixth11Alpha 0) (sixth12Alpha i) (sixth11Slope 0) (sixth12Slope i)
        ((sixth12Remainder i z).re/z.re) (E.im/w.im) ((sixth12Remainder i z).im/z.im)
        (17/20) (4*sixth12CorrectionBudget i/3) Γ.re Γ.im w.re w.im z.re z.im
        hwx hwy hxz (le_of_not_ge hvy) hR hI.le hwX hα0 hα h3gap hwB
        (by linarith [(abs_le.mp hA).2,(abs_le.mp hB).1]) hNE hI0 hR1 hI1
  subst i
  obtain ⟨hApos,hBneg,hCpos,hAhi⟩:=sixth12_selected_corrections z hx hy hX
  obtain ⟨hαgt1,hαdiff,hgap,hloc,hsourcegap⟩:=sixth12_selected_scalar_gaps
  have hαpos : 0<sixth12Alpha 0 := by linarith
  have hiy : w.im≤z.im := by
    by_contra hn
    exact inverse_graph_southeast_impossible (sixth11Alpha 0) (sixth12Alpha 0) (sixth11Slope 0) (sixth12Slope 0)
      (E.re/w.re) ((sixth12Remainder 0 z).re/z.re) (E.im/w.im) ((sixth12Remainder 0 z).im/z.im)
      (77/1000) Γ.re Γ.im w.re w.im z.re z.im hαpos hαdiff hwx hy hxz (le_of_not_ge hn)
      hR hI.le hwC hCpos hgap hR0 hI0 hR1 hI1
  have hnonneg : 0≤ sixth12Alpha 0*(z.re^2-3*z.im^2)-sixth12Slope 0+(sixth12Remainder 0 z).re/z.re := by
    rw [←hR1]
    exact div_nonneg hR hx.le
  have hW : 17/20<z.re^2-3*z.im^2 := by
    by_contra hn
    have hm:=mul_le_mul_of_nonneg_left (le_of_not_gt hn) hαpos.le
    linarith
  have hlocX : 17/20<z.re^2 := by nlinarith [sq_nonneg z.im]
  exact ⟨z,hzroot,hxz,hiy,hy,hlocX,hgraph,hApos,hAhi,hBneg,hCpos,
    sixth12_selected_C_bound z hx hy hlocX.le,hW.le⟩
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth11_selected_weighted_C :
    (∑ k : Fin 23,|sixth11InverseCoefficients 0 k.succ.succ| *(k.val+2:ℝ)*((17/20:ℝ)⁻¹)^(k.val+1))+56*(1/100000000)/(17/20)≤(77/1000) := by
  change (∑ k : Fin 23,|sixth11OnePCoeffs k.succ.succ| *(k.val+2:ℝ)*((17/20:ℝ)⁻¹)^(k.val+1))+56*(1/100000000)/(17/20)≤(77/1000)
  have hs : (∑ k : Fin 23,|sixth11OnePCoeffs k.succ.succ| *(k.val+2:ℝ)*((17/20:ℝ)⁻¹)^(k.val+1))≤(19/250) := by
    let weights : Fin 23 → ℝ := ![(18730949821895/281474976710656),(1252815027123/281474976710656),(930921279/70368744177664),(1153844733/70368744177664),(108377643/281474976710656),(23731681/281474976710656),(275551/70368744177664),(16193/35184372088832),(4837/140737488355328),(43/17592186044416),(5/17592186044416),(1/70368744177664),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 23) : |sixth11OnePCoeffs k.succ.succ| *(k.val+2:ℝ)*((17/20:ℝ)⁻¹)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth11OnePCoeffs]
    calc
      _≤∑ k : Fin 23,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(19/250) := by norm_num [weights,Fin.sum_univ_succ]
  linarith
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
theorem sixth11_inverse_norm (z : ℂ) (hx : 0<z.re) (hX : 4/5≤z.re^2) : ‖z⁻¹‖^2≤5/4 := by
  rw [norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_apply]
  apply (inv_le_comm₀ (by nlinarith [sq_nonneg z.im]) (by norm_num)).mpr
  norm_num
  nlinarith [sq_nonneg z.im]

theorem sixth11_selected_C_bound (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 17/20≤z.re^2) :
    (3*((sixth11Remainder 0 z).re/z.re)-(sixth11Remainder 0 z).im/z.im)/2≤77/1000 := by
  have hc:=sixth11_branch_certificate 0
  exact (certified_polynomial_weighted_corrections 23 (sixth11InverseCoefficients 0)
    (sixth11InverseBranches 0) (1/100000000) (17/20) (by norm_num) (by norm_num)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 z hx hy hX).2.trans sixth11_selected_weighted_C
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DerivativeChainContinuation
open Polynomial

theorem sixth_unit_row11_inverse_identity (Γ z : ℂ) (hz : z≠0) :
    (derivative^[7] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=
      30240*z^11*sixth11G (z⁻¹^2) (Γ/z^3) := by
  rw [sixth_unit_source_expansion]
  simp only [iterate_map_add,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    eval_add,eval_mul,eval_C,eval_pow,eval_X]
  norm_num [Nat.descFactorial,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3]
  field_simp [hz]
  <;> ring

theorem sixth_unit_row11_leading_coefficient (Γ : ℂ) :
    (derivative^[7] ((X^3-X-C Γ)^6 : Polynomial ℂ)).coeff 11=160392960 := by
  rw [sixth_unit_source_expansion]
  simp only [iterate_map_add,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    coeff_add,coeff_C_mul]
  norm_num [Nat.descFactorial,coeff_X_pow,coeff_X,coeff_one]

theorem sixth_unit_row11_actual_parent (Γ w : ℂ)
    (hcritical : (derivative^[8] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval w=0) :
    ∃ z : ℂ,(derivative^[7] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0 ∧ w.re≤z.re := by
  let p : Polynomial ℂ:=derivative^[7] ((X^3-X-C Γ)^6)
  have hc : p.coeff 11≠0 := by
    change (derivative^[7] ((X^3-X-C Γ)^6 : Polynomial ℂ)).coeff 11≠0
    rw [sixth_unit_row11_leading_coefficient]
    norm_num
  have hd : 0<p.natDegree := lt_of_lt_of_le (by norm_num : (0:ℕ)<11) (le_natDegree_of_ne_zero hc)
  apply DerivativeChainPrivate.derivative_real_supporting_parent p hd w
  simpa only [p,Function.iterate_succ_apply'] using hcritical

theorem sixth_unit_row11_inverse_of_actual (Γ z : ℂ) (hz : z≠0)
    (hroot : (derivative^[7] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0) :
    sixth11G (z⁻¹^2) (Γ/z^3)=0 := by
  rw [sixth_unit_row11_inverse_identity Γ z hz] at hroot
  have hn : (30240:ℂ)*z^11≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  exact (mul_eq_zero.mp hroot).resolve_left hn
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate

theorem selected_sixth_unit_undecic_step (Γ w E : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hwx : 0<w.re) (hwy : 0<w.im) (hwX : 4/5≤w.re^2)
    (hwroot : (derivative^[8] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval w=0)
    (hwinv : Γ/w=((sixth10Alpha 0):ℂ)*w^2-((sixth10Slope 0):ℂ)+E/w)
    (hwA : E.re/w.re≤17/250) (hwB : E.im/w.im≤0)
    (hwC : (3*(E.re/w.re)-E.im/w.im)/2≤61/500)
    (hwW : 4/5≤w.re^2-3*w.im^2) :
    ∃ z : ℂ,(derivative^[7] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0 ∧
      w.re≤z.re ∧ w.im≤z.im ∧ 0<z.im ∧ 17/20<z.re^2 ∧
      Γ/z=(sixth11Alpha 0:ℂ)*z^2-(sixth11Slope 0:ℂ)+sixth11Remainder 0 z/z ∧
      0<(sixth11Remainder 0 z).re/z.re ∧ (sixth11Remainder 0 z).re/z.re≤81/2000 ∧
      (sixth11Remainder 0 z).im/z.im<0 ∧
      0≤(3*((sixth11Remainder 0 z).re/z.re)-(sixth11Remainder 0 z).im/z.im)/2 ∧
      (3*((sixth11Remainder 0 z).re/z.re)-(sixth11Remainder 0 z).im/z.im)/2≤77/1000 ∧
      17/20≤z.re^2-3*z.im^2 := by
  have hw : w≠0 := by intro he; simp [he] at hwx
  obtain ⟨hr0,hi0,_⟩:=cubic_graph_coordinate_parts Γ w E (sixth10Alpha 0) (sixth10Slope 0) hw hwinv
  have hR0 : Γ.re/w.re=(sixth10Alpha 0)*(w.re^2-3*w.im^2)-(sixth10Slope 0)+E.re/w.re := by
    rw [hr0]; field_simp
  have hI0 : Γ.im/w.im=(sixth10Alpha 0)*(3*w.re^2-w.im^2)-(sixth10Slope 0)+E.im/w.im := by
    rw [hi0]; field_simp
  obtain ⟨z,hzroot,hxz⟩:=sixth_unit_row11_actual_parent Γ w hwroot
  have hx : 0<z.re := lt_of_lt_of_le hwx hxz
  have hX : 4/5≤z.re^2 := by nlinarith only [hwX,hwx,hxz]
  have hz : z≠0 := by intro he; simp [he] at hx
  have hG:=sixth_unit_row11_inverse_of_actual Γ z hz hzroot
  have hy:=sixth11_inverse_positive_im Γ z hR hI hx hX hG
  have ht : ‖z⁻¹^2‖≤5/4 := by rw [norm_pow]; linarith [sixth11_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth11_branch_cover (z⁻¹^2) (Γ/z^3) ht hG
  have hgraph:=sixth11_branch_graph i Γ z hz hi.symm
  obtain ⟨hr1,hi1,_⟩:=cubic_graph_coordinate_parts Γ z (sixth11Remainder i z) (sixth11Alpha i) (sixth11Slope i) hz hgraph
  have hR1 : Γ.re/z.re=sixth11Alpha i*(z.re^2-3*z.im^2)-sixth11Slope i+(sixth11Remainder i z).re/z.re := by
    rw [hr1]; field_simp
  have hI1 : Γ.im/z.im=sixth11Alpha i*(3*z.re^2-z.im^2)-sixth11Slope i+(sixth11Remainder i z).im/z.im := by
    rw [hi1]; field_simp
  have hselected : i=0 := by
    by_contra hne
    obtain ⟨hα,hαdiff,h3gap,hSE,hNE⟩:=sixth11_fast_scalar_gaps i hne
    obtain ⟨hA,hB⟩:=sixth11_branch_correction_bounds i z hx hy hX
    have hα0 : 0≤ (sixth10Alpha 0) := sixth10_selected_scalar_gaps.1.le
    by_cases hvy : z.im≤w.im
    · apply inverse_graph_large_slope_southeast_impossible Γ.re w.re w.im z.re z.im
        (sixth10Alpha 0) (sixth11Alpha i) (sixth10Slope 0) (sixth11Slope i)
        (E.re/w.re) ((sixth11Remainder i z).re/z.re) (4/5) (17/250) (-sixth11CorrectionBudget i)
        hR hwx hy.le hxz hvy hwW hα hαdiff hwA (abs_le.mp hA).1
        (by linarith) hR0 hR1
    · apply fast_graph_northeast_impossible (sixth10Alpha 0) (sixth11Alpha i) (sixth10Slope 0) (sixth11Slope i)
        ((sixth11Remainder i z).re/z.re) (E.im/w.im) ((sixth11Remainder i z).im/z.im)
        (4/5) (4*sixth11CorrectionBudget i/3) Γ.re Γ.im w.re w.im z.re z.im
        hwx hwy hxz (le_of_not_ge hvy) hR hI.le hwX hα0 hα h3gap hwB
        (by linarith [(abs_le.mp hA).2,(abs_le.mp hB).1]) hNE hI0 hR1 hI1
  subst i
  obtain ⟨hApos,hBneg,hCpos,hAhi⟩:=sixth11_selected_corrections z hx hy hX
  obtain ⟨hαpos,hαdiff,hgap,hloc⟩:=sixth11_selected_scalar_gaps
  have hiy : w.im≤z.im := by
    by_contra hn
    exact inverse_graph_southeast_impossible (sixth10Alpha 0) (sixth11Alpha 0) (sixth10Slope 0) (sixth11Slope 0)
      (E.re/w.re) ((sixth11Remainder 0 z).re/z.re) (E.im/w.im) ((sixth11Remainder 0 z).im/z.im)
      (61/500) Γ.re Γ.im w.re w.im z.re z.im hαpos hαdiff hwx hy hxz (le_of_not_ge hn)
      hR hI.le hwC hCpos hgap hR0 hI0 hR1 hI1
  have hnonneg : 0≤ sixth11Alpha 0*(z.re^2-3*z.im^2)-sixth11Slope 0+(sixth11Remainder 0 z).re/z.re := by
    rw [←hR1]
    exact div_nonneg hR hx.le
  have hW : 17/20<z.re^2-3*z.im^2 := by
    by_contra hn
    have hm:=mul_le_mul_of_nonneg_left (le_of_not_gt hn) hαpos.le
    linarith
  have hlocX : 17/20<z.re^2 := by nlinarith [sq_nonneg z.im]
  exact ⟨z,hzroot,hxz,hiy,hy,hlocX,hgraph,hApos,hAhi,hBneg,hCpos,
    sixth11_selected_C_bound z hx hy hlocX.le,hW.le⟩
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth10_absolute_correction_budgets (i : Fin 3) :
    |sixth10InverseCoefficients i 2|+sixth10PolynomialDelta i+28*(1/100000000)≤
      sixth10CorrectionBudget i*(7/10) := by
  fin_cases i
  · change |(14700762419561096159360240730975429331/340282366920938463463374607431768211456:ℝ)|+(17/1000)+28*(1/100000000)≤(87/1000)*(7/10)
    norm_num
  · change |(9437730988390105281216527012887300929/85070591730234615865843651857942052864:ℝ)|+(13/200)+28*(1/100000000)≤(63/250)*(7/10)
    norm_num
  · change |(117689497087347714447460954933359472681/340282366920938463463374607431768211456:ℝ)|+(41/500)+28*(1/100000000)≤(153/250)*(7/10)
    norm_num

theorem sixth10_selected_positive_correction :
    0<sixth10InverseCoefficients 0 2-sixth10PolynomialDelta 0-28*(1/100000000) := by
  change (0:ℝ)<(14700762419561096159360240730975429331/340282366920938463463374607431768211456)-(17/1000)-28*(1/100000000)
  norm_num

theorem sixth10_selected_weighted_A :
    (∑ k : Fin 31,|sixth10InverseCoefficients 0 k.succ.succ| *((7/10:ℝ)⁻¹)^(k.val+1))+28*(1/100000000)/(7/10)≤(17/250) := by
  change (∑ k : Fin 31,|sixth10OnePCoeffs k.succ.succ| *((7/10:ℝ)⁻¹)^(k.val+1))+28*(1/100000000)/(7/10)≤(17/250)
  have hs : (∑ k : Fin 31,|sixth10OnePCoeffs k.succ.succ| *((7/10:ℝ)⁻¹)^(k.val+1))≤(679/10000) := by
    let weights : Fin 31 → ℝ := ![(17371693804585/281474976710656),(646784711107/140737488355328),(234315278119/281474976710656),(32496274811/281474976710656),(7273959/549755813888),(267154341/281474976710656),(12357413/281474976710656),(2236671/70368744177664),(1923989/281474976710656),(260575/281474976710656),(4033/70368744177664),(2953/281474976710656),(1241/281474976710656),(247/281474976710656),(31/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 31) : |sixth10OnePCoeffs k.succ.succ| *((7/10:ℝ)⁻¹)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth10OnePCoeffs]
    calc
      _≤∑ k : Fin 31,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(679/10000) := by norm_num [weights,Fin.sum_univ_succ]
  linarith

theorem sixth10_selected_weighted_C :
    (∑ k : Fin 31,|sixth10InverseCoefficients 0 k.succ.succ| *(k.val+2:ℝ)*((4/5:ℝ)⁻¹)^(k.val+1))+56*(1/100000000)/(4/5)≤(61/500) := by
  change (∑ k : Fin 31,|sixth10OnePCoeffs k.succ.succ| *(k.val+2:ℝ)*((4/5:ℝ)⁻¹)^(k.val+1))+56*(1/100000000)/(4/5)≤(61/500)
  have hs : (∑ k : Fin 31,|sixth10OnePCoeffs k.succ.succ| *(k.val+2:ℝ)*((4/5:ℝ)⁻¹)^(k.val+1))≤(1219/10000) := by
    let weights : Fin 31 → ℝ := ![(30400464158023/281474976710656),(371395908331/35184372088832),(627891721833/281474976710656),(95243598415/281474976710656),(11461258959/281474976710656),(839283323/281474976710656),(9705411/70368744177664),(27667443/281474976710656),(5784621/281474976710656),(188515/70368744177664),(44559/281474976710656),(3865/140737488355328),(1531/140737488355328),(143/70368744177664),(65/281474976710656),(1/140737488355328),(1/140737488355328),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 31) : |sixth10OnePCoeffs k.succ.succ| *(k.val+2:ℝ)*((4/5:ℝ)⁻¹)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth10OnePCoeffs]
    calc
      _≤∑ k : Fin 31,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(1219/10000) := by norm_num [weights,Fin.sum_univ_succ]
  linarith
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
theorem sixth10_inverse_norm (z : ℂ) (hx : 0<z.re) (hX : 7/10≤z.re^2) : ‖z⁻¹‖^2≤10/7 := by
  rw [norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_apply]
  apply (inv_le_comm₀ (by nlinarith [sq_nonneg z.im]) (by norm_num)).mpr
  norm_num
  nlinarith [sq_nonneg z.im]

theorem sixth10_branch_correction_bounds (i : Fin 3) (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 7/10≤z.re^2) :
    |(sixth10Remainder i z).re/z.re|≤ sixth10CorrectionBudget i ∧
      |(sixth10Remainder i z).im/z.im|≤ sixth10CorrectionBudget i := by
  have hc:=sixth10_branch_certificate i
  have hh:=certified_polynomial_signed_bounds 30 (sixth10InverseCoefficients i)
    (sixth10InverseBranches i) (1/100000000) (sixth10PolynomialDelta i)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 (sixth10_polynomial_error_budgets i)
    z hx hy (by linarith [sixth10_inverse_norm z hx hX])
  have hK : 0≤ sixth10CorrectionBudget i := by fin_cases i <;> norm_num [sixth10CorrectionBudget]
  have hU : 7/10≤z.re^2+z.im^2 := by nlinarith [sq_nonneg z.im]
  have hN:=sixth10_absolute_correction_budgets i
  have hKU:=mul_le_mul_of_nonneg_left hU hK
  apply scalar_inverse_intervals_absolute (sixth10InverseCoefficients i 2)
    (sixth10PolynomialDelta i+28*(1/100000000)) (z.re^2+z.im^2) (sixth10CorrectionBudget i)
    ((sixth10Remainder i z).re/z.re) ((sixth10Remainder i z).im/z.im)
    (by linarith) (by linarith) hh

theorem sixth10_selected_corrections (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 7/10≤z.re^2) :
    0<(sixth10Remainder 0 z).re/z.re ∧ (sixth10Remainder 0 z).im/z.im<0 ∧
      0≤(3*((sixth10Remainder 0 z).re/z.re)-(sixth10Remainder 0 z).im/z.im)/2 ∧
      (sixth10Remainder 0 z).re/z.re≤17/250 := by
  have hc:=sixth10_branch_certificate 0
  obtain ⟨hAlo,_,_,hBhi⟩:=certified_polynomial_signed_bounds 30 (sixth10InverseCoefficients 0)
    (sixth10InverseBranches 0) (1/100000000) (sixth10PolynomialDelta 0)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 (sixth10_polynomial_error_budgets 0)
    z hx hy (by linarith [sixth10_inverse_norm z hx hX])
  have hpos:=sixth10_selected_positive_correction
  have hUp : 0<z.re^2+z.im^2 := by positivity
  have hnum : 0<sixth10InverseCoefficients 0 2-(sixth10PolynomialDelta 0+28*(1/100000000)) := by linarith
  have hA : 0<(sixth10Remainder 0 z).re/z.re := lt_of_lt_of_le (div_pos hnum hUp) hAlo
  have hB : (sixth10Remainder 0 z).im/z.im<0 := lt_of_le_of_lt hBhi (div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hUp)
  have hweighted:=(certified_polynomial_weighted_corrections 31 (sixth10InverseCoefficients 0)
    (sixth10InverseBranches 0) (1/100000000) (7/10) (by norm_num) (by norm_num)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 z hx hy hX).1
  exact ⟨hA,hB,by linarith,hweighted.trans sixth10_selected_weighted_A⟩

theorem sixth10_selected_C_bound (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 4/5≤z.re^2) :
    (3*((sixth10Remainder 0 z).re/z.re)-(sixth10Remainder 0 z).im/z.im)/2≤61/500 := by
  have hc:=sixth10_branch_certificate 0
  exact (certified_polynomial_weighted_corrections 31 (sixth10InverseCoefficients 0)
    (sixth10InverseBranches 0) (1/100000000) (4/5) (by norm_num) (by norm_num)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 z hx hy hX).2.trans sixth10_selected_weighted_C
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open DerivativeChainPrivate
theorem sixth10_positive_phase_of_inverse (Γ z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 7/10≤z.re^2)
    (hroot : sixth10G (z⁻¹^2) (Γ/z^3)=0) : 0<(Γ/z).im := by
  have hz : z≠0 := by intro he; simp [he] at hx
  have ht : ‖z⁻¹^2‖≤3/2 := by rw [norm_pow]; linarith [sixth10_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth10_branch_cover (z⁻¹^2) (Γ/z^3) ht hroot
  have hg:=sixth10_branch_graph i Γ z hz hi.symm
  have hc:=sixth10_branch_correction_bounds i z hx hy hX
  have hα:=(sixth10_branch_scalar_bounds i).1
  have hαpos : 0<sixth10AlphaLower i := by fin_cases i <;> norm_num [sixth10AlphaLower]
  have hgap0 : sixth10CorrectionBudget i<sixth10AlphaLower i*(7/10) := by
    fin_cases i <;> norm_num [sixth10CorrectionBudget,sixth10AlphaLower]
  apply inverse_graph_positive_phase_budget Γ z (sixth10Remainder i z)
    (sixth10Alpha i) (sixth10Slope i) (sixth10CorrectionBudget i) (7/10) hx hy
    (by nlinarith [sq_nonneg z.im]) (by linarith) (by nlinarith) (abs_le.mp hc.1).2 (abs_le.mp hc.2).1 hg

theorem sixth10_inverse_conjugate (t w : ℂ) (h : sixth10G t w=0) :
    sixth10G (starRingEnd ℂ t) (starRingEnd ℂ w)=0 := by
  simpa only [sixth10G,sixth10G0,sixth10G1,sixth10G2,map_add,map_sub,map_mul,map_pow,
    map_neg,map_ofNat,map_zero] using congrArg (starRingEnd ℂ) h

theorem sixth10_inverse_positive_im (Γ z : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hx : 0<z.re) (hX : 7/10≤z.re^2)
    (hroot : sixth10G (z⁻¹^2) (Γ/z^3)=0) : 0<z.im := by
  have hz : z≠0 := by intro he; simp [he] at hx
  have hy : 0≤z.im := by
    by_contra hn
    have hneg : z.im<0 := lt_of_not_ge hn
    have hc:=sixth10_inverse_conjugate (z⁻¹^2) (Γ/z^3) hroot
    have hroot' : sixth10G ((starRingEnd ℂ z)⁻¹^2)
        ((starRingEnd ℂ Γ)/(starRingEnd ℂ z)^3)=0 := by simpa only [map_pow,map_inv₀,map_div₀] using hc
    have hp:=sixth10_positive_phase_of_inverse (starRingEnd ℂ Γ) (starRingEnd ℂ z)
      (by simpa using hx) (by simpa using neg_pos.mpr hneg) (by simpa using hX) hroot'
    have hrat : 0≤(Γ/z).im := by
      rw [Complex.div_im,←sub_div]
      exact div_nonneg (by nlinarith [mul_nonneg hI.le hx.le,mul_nonpos_of_nonneg_of_nonpos hR hneg.le])
        (Complex.normSq_nonneg z)
    have he : (starRingEnd ℂ Γ)/(starRingEnd ℂ z)=starRingEnd ℂ (Γ/z) := by simp
    rw [he,Complex.conj_im] at hp
    linarith
  by_contra hn
  have hzero : z.im=0 := le_antisymm (le_of_not_gt hn) hy
  have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hzero]
  have ht : ‖z⁻¹^2‖≤3/2 := by rw [norm_pow]; linarith [sixth10_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth10_branch_cover (z⁻¹^2) (Γ/z^3) ht hroot
  have hu : |z.re⁻¹^2|≤2 := by
    have ht2 : ‖z⁻¹^2‖≤2 := by linarith
    rw [he] at ht2
    simpa only [←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs] using ht2
  have hr:=(Classical.choose_spec sixth10_complete_validated_inverse).2.2.1 i (z.re⁻¹^2) hu
  change (sixth10InverseBranches i ((z.re⁻¹^2:ℝ):ℂ)).im=0 at hr
  have hW : (sixth10InverseBranches i (z⁻¹^2)).im=0 := by
    rw [he]
    simpa only [←Complex.ofReal_inv,←Complex.ofReal_pow] using hr
  have hΓ : Γ=sixth10InverseBranches i (z⁻¹^2)*z^3 := by rw [←hi]; field_simp
  have hΓI : Γ.im=0 := by
    rw [hΓ,Complex.mul_im,hW,zero_mul,add_zero,he]
    simp [←Complex.ofReal_pow]
  linarith
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DerivativeChainContinuation
open Polynomial

theorem sixth_unit_row10_inverse_identity (Γ z : ℂ) (hz : z≠0) :
    (derivative^[8] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=
      120960*z^10*sixth10G (z⁻¹^2) (Γ/z^3) := by
  rw [sixth_unit_source_expansion]
  simp only [iterate_map_add,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    eval_add,eval_mul,eval_C,eval_pow,eval_X]
  norm_num [Nat.descFactorial,sixth10G,sixth10G0,sixth10G1,sixth10G2]
  field_simp [hz]
  <;> ring

theorem sixth_unit_row10_leading_coefficient (Γ : ℂ) :
    (derivative^[8] ((X^3-X-C Γ)^6 : Polynomial ℂ)).coeff 10=1764322560 := by
  rw [sixth_unit_source_expansion]
  simp only [iterate_map_add,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    coeff_add,coeff_C_mul]
  norm_num [Nat.descFactorial,coeff_X_pow,coeff_X,coeff_one]

theorem sixth_unit_row10_actual_parent (Γ w : ℂ)
    (hcritical : (derivative^[9] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval w=0) :
    ∃ z : ℂ,(derivative^[8] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0 ∧ w.re≤z.re := by
  let p : Polynomial ℂ:=derivative^[8] ((X^3-X-C Γ)^6)
  have hc : p.coeff 10≠0 := by
    change (derivative^[8] ((X^3-X-C Γ)^6 : Polynomial ℂ)).coeff 10≠0
    rw [sixth_unit_row10_leading_coefficient]
    norm_num
  have hd : 0<p.natDegree := lt_of_lt_of_le (by norm_num : (0:ℕ)<10) (le_natDegree_of_ne_zero hc)
  apply DerivativeChainPrivate.derivative_real_supporting_parent p hd w
  simpa only [p,Function.iterate_succ_apply'] using hcritical

theorem sixth_unit_row10_inverse_of_actual (Γ z : ℂ) (hz : z≠0)
    (hroot : (derivative^[8] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0) :
    sixth10G (z⁻¹^2) (Γ/z^3)=0 := by
  rw [sixth_unit_row10_inverse_identity Γ z hz] at hroot
  have hn : (120960:ℂ)*z^10≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  exact (mul_eq_zero.mp hroot).resolve_left hn
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate

theorem selected_sixth_unit_decic_step (Γ w E : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hwx : 0<w.re) (hwy : 0<w.im) (hwX : 7/10≤w.re^2)
    (hwroot : (derivative^[9] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval w=0)
    (hwinv : Γ/w=((sixth9Alpha 0):ℂ)*w^2-((sixth9Slope 0):ℂ)+E/w)
    (hwA : E.re/w.re≤11/100) (hwB : E.im/w.im≤0)
    (hwC : (3*(E.re/w.re)-E.im/w.im)/2≤39/200)
    (hwW : 7/10≤w.re^2-3*w.im^2) :
    ∃ z : ℂ,(derivative^[8] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0 ∧
      w.re≤z.re ∧ w.im≤z.im ∧ 0<z.im ∧ 4/5<z.re^2 ∧
      Γ/z=(sixth10Alpha 0:ℂ)*z^2-(sixth10Slope 0:ℂ)+sixth10Remainder 0 z/z ∧
      0<(sixth10Remainder 0 z).re/z.re ∧ (sixth10Remainder 0 z).re/z.re≤17/250 ∧
      (sixth10Remainder 0 z).im/z.im<0 ∧
      0≤(3*((sixth10Remainder 0 z).re/z.re)-(sixth10Remainder 0 z).im/z.im)/2 ∧
      (3*((sixth10Remainder 0 z).re/z.re)-(sixth10Remainder 0 z).im/z.im)/2≤61/500 ∧
      4/5≤z.re^2-3*z.im^2 := by
  have hw : w≠0 := by intro he; simp [he] at hwx
  obtain ⟨hr0,hi0,_⟩:=cubic_graph_coordinate_parts Γ w E (sixth9Alpha 0) (sixth9Slope 0) hw hwinv
  have hR0 : Γ.re/w.re=(sixth9Alpha 0)*(w.re^2-3*w.im^2)-(sixth9Slope 0)+E.re/w.re := by
    rw [hr0]; field_simp
  have hI0 : Γ.im/w.im=(sixth9Alpha 0)*(3*w.re^2-w.im^2)-(sixth9Slope 0)+E.im/w.im := by
    rw [hi0]; field_simp
  obtain ⟨z,hzroot,hxz⟩:=sixth_unit_row10_actual_parent Γ w hwroot
  have hx : 0<z.re := lt_of_lt_of_le hwx hxz
  have hX : 7/10≤z.re^2 := by nlinarith only [hwX,hwx,hxz]
  have hz : z≠0 := by intro he; simp [he] at hx
  have hG:=sixth_unit_row10_inverse_of_actual Γ z hz hzroot
  have hy:=sixth10_inverse_positive_im Γ z hR hI hx hX hG
  have ht : ‖z⁻¹^2‖≤3/2 := by rw [norm_pow]; linarith [sixth10_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth10_branch_cover (z⁻¹^2) (Γ/z^3) ht hG
  have hgraph:=sixth10_branch_graph i Γ z hz hi.symm
  obtain ⟨hr1,hi1,_⟩:=cubic_graph_coordinate_parts Γ z (sixth10Remainder i z) (sixth10Alpha i) (sixth10Slope i) hz hgraph
  have hR1 : Γ.re/z.re=sixth10Alpha i*(z.re^2-3*z.im^2)-sixth10Slope i+(sixth10Remainder i z).re/z.re := by
    rw [hr1]; field_simp
  have hI1 : Γ.im/z.im=sixth10Alpha i*(3*z.re^2-z.im^2)-sixth10Slope i+(sixth10Remainder i z).im/z.im := by
    rw [hi1]; field_simp
  have hselected : i=0 := by
    by_contra hne
    obtain ⟨hα,hαdiff,h3gap,hSE,hNE⟩:=sixth10_fast_scalar_gaps i hne
    obtain ⟨hA,hB⟩:=sixth10_branch_correction_bounds i z hx hy hX
    have hα0 : 0≤ (sixth9Alpha 0) := sixth9_selected_scalar_gaps.1.le
    by_cases hvy : z.im≤w.im
    · apply inverse_graph_large_slope_southeast_impossible Γ.re w.re w.im z.re z.im
        (sixth9Alpha 0) (sixth10Alpha i) (sixth9Slope 0) (sixth10Slope i)
        (E.re/w.re) ((sixth10Remainder i z).re/z.re) (7/10) (11/100) (-sixth10CorrectionBudget i)
        hR hwx hy.le hxz hvy hwW hα hαdiff hwA (abs_le.mp hA).1
        (by linarith) hR0 hR1
    · apply fast_graph_northeast_impossible (sixth9Alpha 0) (sixth10Alpha i) (sixth9Slope 0) (sixth10Slope i)
        ((sixth10Remainder i z).re/z.re) (E.im/w.im) ((sixth10Remainder i z).im/z.im)
        (7/10) (4*sixth10CorrectionBudget i/3) Γ.re Γ.im w.re w.im z.re z.im
        hwx hwy hxz (le_of_not_ge hvy) hR hI.le hwX hα0 hα h3gap hwB
        (by linarith [(abs_le.mp hA).2,(abs_le.mp hB).1]) hNE hI0 hR1 hI1
  subst i
  obtain ⟨hApos,hBneg,hCpos,hAhi⟩:=sixth10_selected_corrections z hx hy hX
  obtain ⟨hαpos,hαdiff,hgap,hloc⟩:=sixth10_selected_scalar_gaps
  have hiy : w.im≤z.im := by
    by_contra hn
    exact inverse_graph_southeast_impossible (sixth9Alpha 0) (sixth10Alpha 0) (sixth9Slope 0) (sixth10Slope 0)
      (E.re/w.re) ((sixth10Remainder 0 z).re/z.re) (E.im/w.im) ((sixth10Remainder 0 z).im/z.im)
      (39/200) Γ.re Γ.im w.re w.im z.re z.im hαpos hαdiff hwx hy hxz (le_of_not_ge hn)
      hR hI.le hwC hCpos hgap hR0 hI0 hR1 hI1
  have hnonneg : 0≤ sixth10Alpha 0*(z.re^2-3*z.im^2)-sixth10Slope 0+(sixth10Remainder 0 z).re/z.re := by
    rw [←hR1]
    exact div_nonneg hR hx.le
  have hW : 4/5<z.re^2-3*z.im^2 := by
    by_contra hn
    have hm:=mul_le_mul_of_nonneg_left (le_of_not_gt hn) hαpos.le
    linarith
  have hlocX : 4/5<z.re^2 := by nlinarith [sq_nonneg z.im]
  exact ⟨z,hzroot,hxz,hiy,hy,hlocX,hgraph,hApos,hAhi,hBneg,hCpos,
    sixth10_selected_C_bound z hx hy hlocX.le,hW.le⟩
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate

theorem sixth_prefix_radius_positive : 0<sixthPrefixRadius := by
  unfold sixthPrefixRadius
  positivity

theorem sixth_physical_scale_positive : 0<sixthPhysicalScale := by
  unfold sixthPhysicalScale
  exact one_div_pos.mpr sixth_prefix_radius_positive

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial

theorem normalized_sixth_extend_prefix_nine (β : ℂ) (hR : 0≤β.re) (hI : 0<β.im) (f : Fin 9 → ℂ)
    (hfroot : ∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (f i)=0)
    (hf0 : f 0=0) (hfr : Monotone (fun i => (f i).re)) (hfi : Monotone (fun i => (f i).im))
    (hphys :
      let v:=(sixthPhysicalScale:ℂ)*f 8
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 7/10<v.re^2 ∧
      Γ/v=(sixth9Alpha 0:ℂ)*v^2-(sixth9Slope 0:ℂ)+sixth9Remainder 0 v/v ∧
      0<(sixth9Remainder 0 v).re/v.re ∧ (sixth9Remainder 0 v).re/v.re≤11/100 ∧
      (sixth9Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth9Remainder 0 v).re/v.re)-(sixth9Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth9Remainder 0 v).re/v.re)-(sixth9Remainder 0 v).im/v.im)/2≤39/200 ∧
      7/10≤v.re^2-3*v.im^2) :
    ∃ g : Fin 10 → ℂ,
      (∀ i : Fin 9,g i.castSucc=f i) ∧
      (∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0) ∧
      g 0=0 ∧ Monotone (fun i => (g i).re) ∧ Monotone (fun i => (g i).im) ∧
      let v:=(sixthPhysicalScale:ℂ)*g 9
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 4/5<v.re^2 ∧
      Γ/v=(sixth10Alpha 0:ℂ)*v^2-(sixth10Slope 0:ℂ)+sixth10Remainder 0 v/v ∧
      0<(sixth10Remainder 0 v).re/v.re ∧ (sixth10Remainder 0 v).re/v.re≤17/250 ∧
      (sixth10Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth10Remainder 0 v).re/v.re)-(sixth10Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth10Remainder 0 v).re/v.re)-(sixth10Remainder 0 v).im/v.im)/2≤61/500 ∧
      4/5≤v.re^2-3*v.im^2 := by
  let c:=sixthPhysicalScale
  let r:=sixthPrefixRadius
  let Γ:=sixthPhysicalParameter β
  let v₉:=(c:ℂ)*f 8
  obtain ⟨h₉i,h₉X,h₉graph,h₉Apos,h₉A,h₉B,h₉Cpos,h₉C,h₉W⟩:=hphys
  have hfn : 0≤(f 8).re := by
    have hh:=hfr (show (0:Fin 9)≤8 by decide)
    simpa only [hf0,Complex.zero_re] using hh
  have hcv : 0<c := sixth_physical_scale_positive
  have hvnonneg : 0≤v₉.re := by
    simp only [v₉,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg hcv.le hfn
  have h₉x : 0<v₉.re := by nlinarith
  have hactual : (derivative^[9] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (f 8)=0 := hfroot 8
  have h₉root : (derivative^[9] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval v₉=0 :=
    (sixth_actual_rows_to_physical β (f 8) 9).mp hactual
  obtain ⟨hΓR,hΓI⟩:=sixth_physical_parameter_quadrant β hR hI
  obtain ⟨v₁₀,h₁₀root,h₉₁₀r,h₉₁₀i,h₁₀i,h₁₀X,h₁₀graph,h₁₀Apos,h₁₀A,h₁₀B,h₁₀Cpos,h₁₀C,h₁₀W⟩:=
    selected_sixth_unit_decic_step Γ v₉ (sixth9Remainder 0 v₉) hΓR hΓI h₉x h₉i h₉X.le h₉root
      h₉graph h₉A h₉B.le h₉C h₉W
  have hr : 0<r := sixth_prefix_radius_positive
  have hrc : r*c=1 := by dsimp [r,c,sixthPhysicalScale]; field_simp [sixth_prefix_radius_positive.ne']
  have hcr : (c:ℂ)*(r:ℂ)=1 := by exact_mod_cast (by nlinarith [hrc] : c*r=1)
  let w₁₀:=(r:ℂ)*v₁₀
  have hw₁₀root : (derivative^[8] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval w₁₀=0 :=
    (sixth_actual_rows_rescale β v₁₀ 8).mpr h₁₀root
  have h₉₁₀r' : (f 8).re≤w₁₀.re := by
    have hvre : v₉.re=c*(f 8).re := by simp [v₉,Complex.mul_re]
    calc
      _=r*(c*(f 8).re) := by rw [←mul_assoc,hrc,one_mul]
      _≤r*v₁₀.re := mul_le_mul_of_nonneg_left (by simpa only [hvre] using h₉₁₀r) hr.le
      _=w₁₀.re := by simp [w₁₀,Complex.mul_re]
  have h₉₁₀i' : (f 8).im≤w₁₀.im := by
    have hvim : v₉.im=c*(f 8).im := by simp [v₉,Complex.mul_im]
    calc
      _=r*(c*(f 8).im) := by rw [←mul_assoc,hrc,one_mul]
      _≤r*v₁₀.im := mul_le_mul_of_nonneg_left (by simpa only [hvim] using h₉₁₀i) hr.le
      _=w₁₀.im := by simp [w₁₀,Complex.mul_im]
  let g : Fin 10 → ℂ:=Fin.snoc f w₁₀
  have hgend : (sixthPhysicalScale:ℂ)*g 9=v₁₀ := by
    change (c:ℂ)*w₁₀=v₁₀
    dsimp only [w₁₀]
    rw [←mul_assoc,hcr,one_mul]
  have hgroot (i : Fin 10) :
      (derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (derivative^[8] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval w₁₀=0
      exact hw₁₀root
    · simpa only [g,Fin.snoc_castSucc,Fin.val_castSucc] using hfroot j
  have hgr : Monotone (fun i => (g i).re) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · change (f 0).re≤(f 1).re; exact hfr (by decide)
    · change (f 1).re≤(f 2).re; exact hfr (by decide)
    · change (f 2).re≤(f 3).re; exact hfr (by decide)
    · change (f 3).re≤(f 4).re; exact hfr (by decide)
    · change (f 4).re≤(f 5).re; exact hfr (by decide)
    · change (f 5).re≤(f 6).re; exact hfr (by decide)
    · change (f 6).re≤(f 7).re; exact hfr (by decide)
    · change (f 7).re≤(f 8).re; exact hfr (by decide)
    · change (f 8).re≤w₁₀.re; exact h₉₁₀r'
  have hgi : Monotone (fun i => (g i).im) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · change (f 0).im≤(f 1).im; exact hfi (by decide)
    · change (f 1).im≤(f 2).im; exact hfi (by decide)
    · change (f 2).im≤(f 3).im; exact hfi (by decide)
    · change (f 3).im≤(f 4).im; exact hfi (by decide)
    · change (f 4).im≤(f 5).im; exact hfi (by decide)
    · change (f 5).im≤(f 6).im; exact hfi (by decide)
    · change (f 6).im≤(f 7).im; exact hfi (by decide)
    · change (f 7).im≤(f 8).im; exact hfi (by decide)
    · change (f 8).im≤w₁₀.im; exact h₉₁₀i'
  refine ⟨g,(fun i => by simp [g]),hgroot,?_,hgr,hgi,?_⟩
  · simpa [g] using hf0
  · dsimp only
    rw [hgend]
    exact ⟨h₁₀i,h₁₀X,h₁₀graph,h₁₀Apos,h₁₀A,h₁₀B,h₁₀Cpos,h₁₀C,h₁₀W⟩

theorem normalized_sixth_prefix_ten (β : ℂ) (hR : 0≤β.re) (hI : 0<β.im) :
    ∃ g : Fin 10 → ℂ,
      (∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0) ∧
      g 0=0 ∧ Monotone (fun i => (g i).re) ∧ Monotone (fun i => (g i).im) ∧
      let v:=(sixthPhysicalScale:ℂ)*g 9
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 4/5<v.re^2 ∧
      Γ/v=(sixth10Alpha 0:ℂ)*v^2-(sixth10Slope 0:ℂ)+sixth10Remainder 0 v/v ∧
      0<(sixth10Remainder 0 v).re/v.re ∧ (sixth10Remainder 0 v).re/v.re≤17/250 ∧
      (sixth10Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth10Remainder 0 v).re/v.re)-(sixth10Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth10Remainder 0 v).re/v.re)-(sixth10Remainder 0 v).im/v.im)/2≤61/500 ∧
      4/5≤v.re^2-3*v.im^2 := by
  obtain ⟨f,hroot,hzero,hr,hi,hphys⟩:=normalized_sixth_prefix_nine β hR hI
  obtain ⟨g,hext,hroots,hg0,hgr,hgi,hout⟩:=
    normalized_sixth_extend_prefix_nine β hR hI f hroot hzero hr hi hphys
  exact ⟨g,hroots,hg0,hgr,hgi,hout⟩

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial

theorem normalized_sixth_extend_prefix_ten (β : ℂ) (hR : 0≤β.re) (hI : 0<β.im) (f : Fin 10 → ℂ)
    (hfroot : ∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (f i)=0)
    (hf0 : f 0=0) (hfr : Monotone (fun i => (f i).re)) (hfi : Monotone (fun i => (f i).im))
    (hphys :
      let v:=(sixthPhysicalScale:ℂ)*f 9
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 4/5<v.re^2 ∧
      Γ/v=(sixth10Alpha 0:ℂ)*v^2-(sixth10Slope 0:ℂ)+sixth10Remainder 0 v/v ∧
      0<(sixth10Remainder 0 v).re/v.re ∧ (sixth10Remainder 0 v).re/v.re≤17/250 ∧
      (sixth10Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth10Remainder 0 v).re/v.re)-(sixth10Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth10Remainder 0 v).re/v.re)-(sixth10Remainder 0 v).im/v.im)/2≤61/500 ∧
      4/5≤v.re^2-3*v.im^2) :
    ∃ g : Fin 11 → ℂ,
      (∀ i : Fin 10,g i.castSucc=f i) ∧
      (∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0) ∧
      g 0=0 ∧ Monotone (fun i => (g i).re) ∧ Monotone (fun i => (g i).im) ∧
      let v:=(sixthPhysicalScale:ℂ)*g 10
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 17/20<v.re^2 ∧
      Γ/v=(sixth11Alpha 0:ℂ)*v^2-(sixth11Slope 0:ℂ)+sixth11Remainder 0 v/v ∧
      0<(sixth11Remainder 0 v).re/v.re ∧ (sixth11Remainder 0 v).re/v.re≤81/2000 ∧
      (sixth11Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth11Remainder 0 v).re/v.re)-(sixth11Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth11Remainder 0 v).re/v.re)-(sixth11Remainder 0 v).im/v.im)/2≤77/1000 ∧
      17/20≤v.re^2-3*v.im^2 := by
  let c:=sixthPhysicalScale
  let r:=sixthPrefixRadius
  let Γ:=sixthPhysicalParameter β
  let v₁₀:=(c:ℂ)*f 9
  obtain ⟨h₁₀i,h₁₀X,h₁₀graph,h₁₀Apos,h₁₀A,h₁₀B,h₁₀Cpos,h₁₀C,h₁₀W⟩:=hphys
  have hfn : 0≤(f 9).re := by
    have hh:=hfr (show (0:Fin 10)≤9 by decide)
    simpa only [hf0,Complex.zero_re] using hh
  have hcv : 0<c := sixth_physical_scale_positive
  have hvnonneg : 0≤v₁₀.re := by
    simp only [v₁₀,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg hcv.le hfn
  have h₁₀x : 0<v₁₀.re := by nlinarith
  have hactual : (derivative^[8] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (f 9)=0 := hfroot 9
  have h₁₀root : (derivative^[8] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval v₁₀=0 :=
    (sixth_actual_rows_to_physical β (f 9) 8).mp hactual
  obtain ⟨hΓR,hΓI⟩:=sixth_physical_parameter_quadrant β hR hI
  obtain ⟨v₁₁,h₁₁root,h₁₀₁₁r,h₁₀₁₁i,h₁₁i,h₁₁X,h₁₁graph,h₁₁Apos,h₁₁A,h₁₁B,h₁₁Cpos,h₁₁C,h₁₁W⟩:=
    selected_sixth_unit_undecic_step Γ v₁₀ (sixth10Remainder 0 v₁₀) hΓR hΓI h₁₀x h₁₀i h₁₀X.le h₁₀root
      h₁₀graph h₁₀A h₁₀B.le h₁₀C h₁₀W
  have hr : 0<r := sixth_prefix_radius_positive
  have hrc : r*c=1 := by dsimp [r,c,sixthPhysicalScale]; field_simp [sixth_prefix_radius_positive.ne']
  have hcr : (c:ℂ)*(r:ℂ)=1 := by exact_mod_cast (by nlinarith [hrc] : c*r=1)
  let w₁₁:=(r:ℂ)*v₁₁
  have hw₁₁root : (derivative^[7] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval w₁₁=0 :=
    (sixth_actual_rows_rescale β v₁₁ 7).mpr h₁₁root
  have h₁₀₁₁r' : (f 9).re≤w₁₁.re := by
    have hvre : v₁₀.re=c*(f 9).re := by simp [v₁₀,Complex.mul_re]
    calc
      _=r*(c*(f 9).re) := by rw [←mul_assoc,hrc,one_mul]
      _≤r*v₁₁.re := mul_le_mul_of_nonneg_left (by simpa only [hvre] using h₁₀₁₁r) hr.le
      _=w₁₁.re := by simp [w₁₁,Complex.mul_re]
  have h₁₀₁₁i' : (f 9).im≤w₁₁.im := by
    have hvim : v₁₀.im=c*(f 9).im := by simp [v₁₀,Complex.mul_im]
    calc
      _=r*(c*(f 9).im) := by rw [←mul_assoc,hrc,one_mul]
      _≤r*v₁₁.im := mul_le_mul_of_nonneg_left (by simpa only [hvim] using h₁₀₁₁i) hr.le
      _=w₁₁.im := by simp [w₁₁,Complex.mul_im]
  let g : Fin 11 → ℂ:=Fin.snoc f w₁₁
  have hgend : (sixthPhysicalScale:ℂ)*g 10=v₁₁ := by
    change (c:ℂ)*w₁₁=v₁₁
    dsimp only [w₁₁]
    rw [←mul_assoc,hcr,one_mul]
  have hgroot (i : Fin 11) :
      (derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (derivative^[7] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval w₁₁=0
      exact hw₁₁root
    · simpa only [g,Fin.snoc_castSucc,Fin.val_castSucc] using hfroot j
  have hgr : Monotone (fun i => (g i).re) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · change (f 0).re≤(f 1).re; exact hfr (by decide)
    · change (f 1).re≤(f 2).re; exact hfr (by decide)
    · change (f 2).re≤(f 3).re; exact hfr (by decide)
    · change (f 3).re≤(f 4).re; exact hfr (by decide)
    · change (f 4).re≤(f 5).re; exact hfr (by decide)
    · change (f 5).re≤(f 6).re; exact hfr (by decide)
    · change (f 6).re≤(f 7).re; exact hfr (by decide)
    · change (f 7).re≤(f 8).re; exact hfr (by decide)
    · change (f 8).re≤(f 9).re; exact hfr (by decide)
    · change (f 9).re≤w₁₁.re; exact h₁₀₁₁r'
  have hgi : Monotone (fun i => (g i).im) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · change (f 0).im≤(f 1).im; exact hfi (by decide)
    · change (f 1).im≤(f 2).im; exact hfi (by decide)
    · change (f 2).im≤(f 3).im; exact hfi (by decide)
    · change (f 3).im≤(f 4).im; exact hfi (by decide)
    · change (f 4).im≤(f 5).im; exact hfi (by decide)
    · change (f 5).im≤(f 6).im; exact hfi (by decide)
    · change (f 6).im≤(f 7).im; exact hfi (by decide)
    · change (f 7).im≤(f 8).im; exact hfi (by decide)
    · change (f 8).im≤(f 9).im; exact hfi (by decide)
    · change (f 9).im≤w₁₁.im; exact h₁₀₁₁i'
  refine ⟨g,(fun i => by simp [g]),hgroot,?_,hgr,hgi,?_⟩
  · simpa [g] using hf0
  · dsimp only
    rw [hgend]
    exact ⟨h₁₁i,h₁₁X,h₁₁graph,h₁₁Apos,h₁₁A,h₁₁B,h₁₁Cpos,h₁₁C,h₁₁W⟩

theorem normalized_sixth_prefix_eleven (β : ℂ) (hR : 0≤β.re) (hI : 0<β.im) :
    ∃ g : Fin 11 → ℂ,
      (∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0) ∧
      g 0=0 ∧ Monotone (fun i => (g i).re) ∧ Monotone (fun i => (g i).im) ∧
      let v:=(sixthPhysicalScale:ℂ)*g 10
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 17/20<v.re^2 ∧
      Γ/v=(sixth11Alpha 0:ℂ)*v^2-(sixth11Slope 0:ℂ)+sixth11Remainder 0 v/v ∧
      0<(sixth11Remainder 0 v).re/v.re ∧ (sixth11Remainder 0 v).re/v.re≤81/2000 ∧
      (sixth11Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth11Remainder 0 v).re/v.re)-(sixth11Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth11Remainder 0 v).re/v.re)-(sixth11Remainder 0 v).im/v.im)/2≤77/1000 ∧
      17/20≤v.re^2-3*v.im^2 := by
  obtain ⟨f,hroot,hzero,hr,hi,hphys⟩:=normalized_sixth_prefix_ten β hR hI
  obtain ⟨g,hext,hroots,hg0,hgr,hgi,hout⟩:=
    normalized_sixth_extend_prefix_ten β hR hI f hroot hzero hr hi hphys
  exact ⟨g,hroots,hg0,hgr,hgi,hout⟩

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial

theorem normalized_sixth_extend_prefix_eleven (β : ℂ) (hR : 0≤β.re) (hI : 0<β.im) (f : Fin 11 → ℂ)
    (hfroot : ∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (f i)=0)
    (hf0 : f 0=0) (hfr : Monotone (fun i => (f i).re)) (hfi : Monotone (fun i => (f i).im))
    (hphys :
      let v:=(sixthPhysicalScale:ℂ)*f 10
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 17/20<v.re^2 ∧
      Γ/v=(sixth11Alpha 0:ℂ)*v^2-(sixth11Slope 0:ℂ)+sixth11Remainder 0 v/v ∧
      0<(sixth11Remainder 0 v).re/v.re ∧ (sixth11Remainder 0 v).re/v.re≤81/2000 ∧
      (sixth11Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth11Remainder 0 v).re/v.re)-(sixth11Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth11Remainder 0 v).re/v.re)-(sixth11Remainder 0 v).im/v.im)/2≤77/1000 ∧
      17/20≤v.re^2-3*v.im^2) :
    ∃ g : Fin 12 → ℂ,
      (∀ i : Fin 11,g i.castSucc=f i) ∧
      (∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0) ∧
      g 0=0 ∧ Monotone (fun i => (g i).re) ∧ Monotone (fun i => (g i).im) ∧
      let v:=(sixthPhysicalScale:ℂ)*g 11
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 17/20<v.re^2 ∧
      Γ/v=(sixth12Alpha 0:ℂ)*v^2-(sixth12Slope 0:ℂ)+sixth12Remainder 0 v/v ∧
      0<(sixth12Remainder 0 v).re/v.re ∧ (sixth12Remainder 0 v).re/v.re≤23/1000 ∧
      (sixth12Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth12Remainder 0 v).re/v.re)-(sixth12Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth12Remainder 0 v).re/v.re)-(sixth12Remainder 0 v).im/v.im)/2≤1/25 ∧
      17/20≤v.re^2-3*v.im^2 := by
  let c:=sixthPhysicalScale
  let r:=sixthPrefixRadius
  let Γ:=sixthPhysicalParameter β
  let v₁₁:=(c:ℂ)*f 10
  obtain ⟨h₁₁i,h₁₁X,h₁₁graph,h₁₁Apos,h₁₁A,h₁₁B,h₁₁Cpos,h₁₁C,h₁₁W⟩:=hphys
  have hfn : 0≤(f 10).re := by
    have hh:=hfr (show (0:Fin 11)≤10 by decide)
    simpa only [hf0,Complex.zero_re] using hh
  have hcv : 0<c := sixth_physical_scale_positive
  have hvnonneg : 0≤v₁₁.re := by
    simp only [v₁₁,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg hcv.le hfn
  have h₁₁x : 0<v₁₁.re := by nlinarith
  have hactual : (derivative^[7] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (f 10)=0 := hfroot 10
  have h₁₁root : (derivative^[7] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval v₁₁=0 :=
    (sixth_actual_rows_to_physical β (f 10) 7).mp hactual
  obtain ⟨hΓR,hΓI⟩:=sixth_physical_parameter_quadrant β hR hI
  obtain ⟨v₁₂,h₁₂root,h₁₁₁₂r,h₁₁₁₂i,h₁₂i,h₁₂X,h₁₂graph,h₁₂Apos,h₁₂A,h₁₂B,h₁₂Cpos,h₁₂C,h₁₂W⟩:=
    selected_sixth_unit_duodecic_step Γ v₁₁ (sixth11Remainder 0 v₁₁) hΓR hΓI h₁₁x h₁₁i h₁₁X.le h₁₁root
      h₁₁graph h₁₁A h₁₁B.le h₁₁C h₁₁W
  have hr : 0<r := sixth_prefix_radius_positive
  have hrc : r*c=1 := by dsimp [r,c,sixthPhysicalScale]; field_simp [sixth_prefix_radius_positive.ne']
  have hcr : (c:ℂ)*(r:ℂ)=1 := by exact_mod_cast (by nlinarith [hrc] : c*r=1)
  let w₁₂:=(r:ℂ)*v₁₂
  have hw₁₂root : (derivative^[6] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval w₁₂=0 :=
    (sixth_actual_rows_rescale β v₁₂ 6).mpr h₁₂root
  have h₁₁₁₂r' : (f 10).re≤w₁₂.re := by
    have hvre : v₁₁.re=c*(f 10).re := by simp [v₁₁,Complex.mul_re]
    calc
      _=r*(c*(f 10).re) := by rw [←mul_assoc,hrc,one_mul]
      _≤r*v₁₂.re := mul_le_mul_of_nonneg_left (by simpa only [hvre] using h₁₁₁₂r) hr.le
      _=w₁₂.re := by simp [w₁₂,Complex.mul_re]
  have h₁₁₁₂i' : (f 10).im≤w₁₂.im := by
    have hvim : v₁₁.im=c*(f 10).im := by simp [v₁₁,Complex.mul_im]
    calc
      _=r*(c*(f 10).im) := by rw [←mul_assoc,hrc,one_mul]
      _≤r*v₁₂.im := mul_le_mul_of_nonneg_left (by simpa only [hvim] using h₁₁₁₂i) hr.le
      _=w₁₂.im := by simp [w₁₂,Complex.mul_im]
  let g : Fin 12 → ℂ:=Fin.snoc f w₁₂
  have hgend : (sixthPhysicalScale:ℂ)*g 11=v₁₂ := by
    change (c:ℂ)*w₁₂=v₁₂
    dsimp only [w₁₂]
    rw [←mul_assoc,hcr,one_mul]
  have hgroot (i : Fin 12) :
      (derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (derivative^[6] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval w₁₂=0
      exact hw₁₂root
    · simpa only [g,Fin.snoc_castSucc,Fin.val_castSucc] using hfroot j
  have hgr : Monotone (fun i => (g i).re) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · change (f 0).re≤(f 1).re; exact hfr (by decide)
    · change (f 1).re≤(f 2).re; exact hfr (by decide)
    · change (f 2).re≤(f 3).re; exact hfr (by decide)
    · change (f 3).re≤(f 4).re; exact hfr (by decide)
    · change (f 4).re≤(f 5).re; exact hfr (by decide)
    · change (f 5).re≤(f 6).re; exact hfr (by decide)
    · change (f 6).re≤(f 7).re; exact hfr (by decide)
    · change (f 7).re≤(f 8).re; exact hfr (by decide)
    · change (f 8).re≤(f 9).re; exact hfr (by decide)
    · change (f 9).re≤(f 10).re; exact hfr (by decide)
    · change (f 10).re≤w₁₂.re; exact h₁₁₁₂r'
  have hgi : Monotone (fun i => (g i).im) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · change (f 0).im≤(f 1).im; exact hfi (by decide)
    · change (f 1).im≤(f 2).im; exact hfi (by decide)
    · change (f 2).im≤(f 3).im; exact hfi (by decide)
    · change (f 3).im≤(f 4).im; exact hfi (by decide)
    · change (f 4).im≤(f 5).im; exact hfi (by decide)
    · change (f 5).im≤(f 6).im; exact hfi (by decide)
    · change (f 6).im≤(f 7).im; exact hfi (by decide)
    · change (f 7).im≤(f 8).im; exact hfi (by decide)
    · change (f 8).im≤(f 9).im; exact hfi (by decide)
    · change (f 9).im≤(f 10).im; exact hfi (by decide)
    · change (f 10).im≤w₁₂.im; exact h₁₁₁₂i'
  refine ⟨g,(fun i => by simp [g]),hgroot,?_,hgr,hgi,?_⟩
  · simpa [g] using hf0
  · dsimp only
    rw [hgend]
    exact ⟨h₁₂i,h₁₂X,h₁₂graph,h₁₂Apos,h₁₂A,h₁₂B,h₁₂Cpos,h₁₂C,h₁₂W⟩

theorem normalized_sixth_prefix_twelve (β : ℂ) (hR : 0≤β.re) (hI : 0<β.im) :
    ∃ g : Fin 12 → ℂ,
      (∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0) ∧
      g 0=0 ∧ Monotone (fun i => (g i).re) ∧ Monotone (fun i => (g i).im) ∧
      let v:=(sixthPhysicalScale:ℂ)*g 11
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 17/20<v.re^2 ∧
      Γ/v=(sixth12Alpha 0:ℂ)*v^2-(sixth12Slope 0:ℂ)+sixth12Remainder 0 v/v ∧
      0<(sixth12Remainder 0 v).re/v.re ∧ (sixth12Remainder 0 v).re/v.re≤23/1000 ∧
      (sixth12Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth12Remainder 0 v).re/v.re)-(sixth12Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth12Remainder 0 v).re/v.re)-(sixth12Remainder 0 v).im/v.im)/2≤1/25 ∧
      17/20≤v.re^2-3*v.im^2 := by
  obtain ⟨f,hroot,hzero,hr,hi,hphys⟩:=normalized_sixth_prefix_eleven β hR hI
  obtain ⟨g,hext,hroots,hg0,hgr,hgi,hout⟩:=
    normalized_sixth_extend_prefix_eleven β hR hI f hroot hzero hr hi hphys
  exact ⟨g,hroots,hg0,hgr,hgi,hout⟩

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate

theorem selected_sixth_unit_source_step (Γ w : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hx : 0<w.re) (hy : 0<w.im) (hX : 17/20≤w.re^2)
    (hroot : (derivative^[6] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval w=0)
    (hgraph : Γ/w=(sixth12Alpha 0:ℂ)*w^2-(sixth12Slope 0:ℂ)+sixth12Remainder 0 w/w) :
    ∃ ρ : ℂ,(X^3-X-C Γ : Polynomial ℂ).eval ρ=0 ∧ w.re≤ρ.re ∧ w.im≤ρ.im := by
  let q : Polynomial ℂ:=X^3-X-C Γ
  let p : Polynomial ℂ:=q^6
  have hpdeg : p.natDegree=18 := by dsimp only [p,q]; compute_degree <;> norm_num
  obtain ⟨ρ,hpρ,hr⟩:=iterated_derivative_real_parent p 6 (by rw [hpdeg]; norm_num) w hroot
  have hqρ : q.eval ρ=0 := (pow_eq_zero_iff (by norm_num : (6:ℕ)≠0)).mp (by simpa only [p,eval_pow] using hpρ)
  have hsrc : ρ^3-ρ=Γ := by
    have hh:=hqρ
    simp only [q,eval_sub,eval_pow,eval_X,eval_C] at hh
    linear_combination hh
  have hρx : 0<ρ.re := lt_of_lt_of_le hx hr
  have hsector:=normalized_cubic_positive_root_sector Γ ρ hR hI.le hsrc hρx
  have hρy : 0<ρ.im := by
    by_contra hn
    have hzero : ρ.im=0 := le_antisymm (le_of_not_gt hn) hsector.2.1
    have he : ρ=(ρ.re:ℂ) := by apply Complex.ext <;> simp [hzero]
    have hh:=congrArg Complex.im hsrc
    have hpow : (ρ^3).im=0 := by rw [he,←Complex.ofReal_pow]; rfl
    simp only [Complex.sub_im,hpow,hzero,sub_zero] at hh
    linarith
  have hρnz : ρ≠0 := by intro he; simp [he] at hρx
  have hwnz : w≠0 := by intro he; simp [he] at hx
  have hρgraph : Γ/ρ=(1:ℂ)*ρ^2-(1:ℂ)+(0:ℂ)/ρ := by
    rw [←hsrc]
    field_simp [hρnz]
    <;> ring
  obtain ⟨hr0,hi0,_⟩:=cubic_graph_coordinate_parts Γ w (sixth12Remainder 0 w)
    (sixth12Alpha 0) (sixth12Slope 0) hwnz hgraph
  obtain ⟨hr1,hi1,_⟩:=cubic_graph_coordinate_parts Γ ρ 0 1 1 hρnz hρgraph
  have hR0 : Γ.re/w.re=sixth12Alpha 0*(w.re^2-3*w.im^2)-sixth12Slope 0+(sixth12Remainder 0 w).re/w.re := by rw [hr0]; field_simp
  have hI0 : Γ.im/w.im=sixth12Alpha 0*(3*w.re^2-w.im^2)-sixth12Slope 0+(sixth12Remainder 0 w).im/w.im := by rw [hi0]; field_simp
  have hR1 : Γ.re/ρ.re=1*(ρ.re^2-3*ρ.im^2)-1+0 := by rw [hr1]; norm_num; field_simp
  have hI1 : Γ.im/ρ.im=1*(3*ρ.re^2-ρ.im^2)-1+0 := by rw [hi1]; norm_num; field_simp
  have hiy : w.im≤ρ.im := by
    by_contra hn
    exact inverse_graph_southeast_impossible (sixth12Alpha 0) 1 (sixth12Slope 0) 1
      ((sixth12Remainder 0 w).re/w.re) 0 ((sixth12Remainder 0 w).im/w.im) 0
      (1/25) Γ.re Γ.im w.re w.im ρ.re ρ.im (by norm_num) sixth12_selected_scalar_gaps.1
      hx hρy hr (le_of_not_ge hn) hR hI.le (sixth12_selected_C_bound w hx hy hX) (by norm_num)
      sixth12_selected_scalar_gaps.2.2.2.2 hR0 hI0 hR1 hI1
  exact ⟨ρ,hqρ,hr,hiy⟩
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate

theorem sixth_complete_normalized_chain : SixthCompleteNormalizedChain := by
  intro β hR hI
  obtain ⟨f,hfroot,hf0,hfr,hfi,hphys⟩:=normalized_sixth_prefix_twelve β hR hI
  let c:=sixthPhysicalScale
  let r:=sixthPrefixRadius
  let Γ:=sixthPhysicalParameter β
  let v:=(c:ℂ)*f 11
  obtain ⟨hvi,hvX,hvgraph,hvApos,hvA,hvB,hvCpos,hvC,hvW⟩:=hphys
  have hc : 0<c := sixth_physical_scale_positive
  have hr : 0<r := sixth_prefix_radius_positive
  have hrc : r*c=1 := by dsimp [r,c,sixthPhysicalScale]; field_simp [sixth_prefix_radius_positive.ne']
  have hfn : 0≤(f 11).re := by
    have hh:=hfr (show (0:Fin 12)≤11 by decide)
    simpa only [hf0,Complex.zero_re] using hh
  have hvnonneg : 0≤v.re := by
    simp only [v,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg hc.le hfn
  have hvx : 0<v.re := by nlinarith
  have hactual : (derivative^[6] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (f 11)=0 := hfroot 11
  have hvroot : (derivative^[6] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval v=0 :=
    (sixth_actual_rows_to_physical β (f 11) 6).mp hactual
  obtain ⟨hΓR,hΓI⟩:=sixth_physical_parameter_quadrant β hR hI
  obtain ⟨ρ,hρ,hrorder,hiorder⟩:=selected_sixth_unit_source_step Γ v hΓR hΓI hvx hvi hvX.le hvroot hvgraph
  let σ:=(r:ℂ)*ρ
  have hσr : (f 11).re≤σ.re := by
    have he : v.re=c*(f 11).re := by simp [v,Complex.mul_re]
    calc
      _=r*(c*(f 11).re) := by rw [←mul_assoc,hrc,one_mul]
      _≤r*ρ.re := mul_le_mul_of_nonneg_left (by simpa only [he] using hrorder) hr.le
      _=σ.re := by simp [σ,Complex.mul_re]
  have hσi : (f 11).im≤σ.im := by
    have he : v.im=c*(f 11).im := by simp [v,Complex.mul_im]
    calc
      _=r*(c*(f 11).im) := by rw [←mul_assoc,hrc,one_mul]
      _≤r*ρ.im := mul_le_mul_of_nonneg_left (by simpa only [he] using hiorder) hr.le
      _=σ.im := by simp [σ,Complex.mul_im]
  have hσroot (k : ℕ) (hk : k<6) :
      (derivative^[k] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval σ=0 :=
    (sixth_actual_rows_rescale β ρ k).mpr (power_root_inherited_derivative (X^3-X-C Γ) 6 k ρ hρ hk)
  let z : Fin 18 → ℂ:=fun i => if h : i.val<12 then f ⟨i.val,h⟩ else σ
  have hzroot (i : Fin 18) :
      (derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (z i)=0 := by
    by_cases hi : i.val<12
    · simp only [z,dif_pos hi]
      exact hfroot ⟨i.val,hi⟩
    · simp only [z,dif_neg hi]
      exact hσroot _ (by omega)
  have hzr : Monotone (fun i => (z i).re) := by
    intro i j hij
    have hij' : i.val≤j.val := hij
    by_cases hi : i.val<12
    · by_cases hj : j.val<12
      · simp only [z,dif_pos hi,dif_pos hj]
        exact hfr hij'
      · simp only [z,dif_pos hi,dif_neg hj]
        exact (hfr (show (⟨i.val,hi⟩:Fin 12)≤11 by change i.val≤11; omega)).trans hσr
    · have hj : ¬j.val<12 := by omega
      simp only [z,dif_neg hi,dif_neg hj]
      exact le_rfl
  have hzi : Monotone (fun i => (z i).im) := by
    intro i j hij
    have hij' : i.val≤j.val := hij
    by_cases hi : i.val<12
    · by_cases hj : j.val<12
      · simp only [z,dif_pos hi,dif_pos hj]
        exact hfi hij'
      · simp only [z,dif_pos hi,dif_neg hj]
        exact (hfi (show (⟨i.val,hi⟩:Fin 12)≤11 by change i.val≤11; omega)).trans hσi
    · have hj : ¬j.val<12 := by omega
      simp only [z,dif_neg hi,dif_neg hj]
      exact le_rfl
  refine ⟨z,hzroot,?_,?_,hzr,hzi⟩
  · change f 0=0
    exact hf0
  · intro i hi
    have hi' : ¬i.val<12 := by omega
    have h17 : ¬(17:Fin 18).val<12 := by decide
    simp only [z,dif_neg hi',dif_neg h17]
end DerivativeChainContinuation

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem solution : SixthCompleteNormalizedChain :=
  DerivativeChainContinuation.sixth_complete_normalized_chain 
