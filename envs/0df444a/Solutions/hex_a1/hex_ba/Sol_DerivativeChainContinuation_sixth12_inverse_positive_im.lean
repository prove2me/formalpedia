-- Prove2me | solution 1 for DerivativeChainContinuation.sixth12_inverse_positive_im
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T05:48:41.421617+00:00
-- url     : https://prove2.me/submissions/cf016324-d095-4a2a-8a5b-ad5e7960917c

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_9f.hex_ca.Def_DerivativeChainContinuation_FiniteInverseRootCover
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
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_6f.hex_77.Thm_DerivativeChainContinuation_certified_polynomial_graph
import Theorems.hex_b4.hex_f4.Thm_DerivativeChainContinuation_certified_polynomial_signed_bounds
import Theorems.hex_d4.hex_91.Thm_DerivativeChainContinuation_inverse_graph_positive_phase_budget
import Theorems.hex_28.hex_36.Thm_DerivativeChainContinuation_sixth12_initial_coefficient_bounds
import Theorems.hex_f0.hex_52.Thm_DerivativeChainContinuation_sixth12_polynomial_error_budgets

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

end DerivativeChainContinuation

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

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem solution (Γ z : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hx : 0<z.re) (hX : 17/20≤z.re^2)
    (hroot : sixth12G (z⁻¹^2) (Γ/z^3)=0) : 0<z.im :=
  DerivativeChainContinuation.sixth12_inverse_positive_im Γ z hR hI hx hX hroot
