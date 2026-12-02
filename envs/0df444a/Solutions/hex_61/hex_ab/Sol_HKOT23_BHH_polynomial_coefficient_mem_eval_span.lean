-- Prove2me | solution 1 for HKOT23.BHH.polynomial_coefficient_mem_eval_span
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:32.200722+00:00
-- url     : https://prove2.me/submissions/3667d257-d34d-4e5f-a810-36071c262500

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I σ : Type*} [Fintype I]
    (p : I → MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (fun i => MvPolynomial.coeff d (p i)) ∈
      Submodule.span ℂ (Set.range (fun x : σ → ℂ => fun i => MvPolynomial.eval x (p i))) := by
  classical
  let W := Submodule.span ℂ (Set.range (fun x : σ → ℂ => fun i => MvPolynomial.eval x (p i)))
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro φ hφ
  have hlinear (v : I → ℂ) : φ v=∑ i,v i*φ (Pi.single i 1) := by
    conv_lhs => rw [← (Pi.basisFun ℂ I).sum_repr v]
    simp only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul]
  let q : MvPolynomial σ ℂ := ∑ i,MvPolynomial.C (φ (Pi.single i 1))*p i
  have hq : q=0 := by
    apply MvPolynomial.funext
    intro x
    have he := (Submodule.mem_dualAnnihilator φ).mp hφ
      (fun i => MvPolynomial.eval x (p i)) (Submodule.subset_span ⟨x,rfl⟩)
    rw [hlinear] at he
    simpa only [q,map_sum,map_mul,MvPolynomial.eval_C,map_zero,mul_comm] using he
  have hc := congrArg (MvPolynomial.coeff d) hq
  simp only [q,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_zero] at hc
  rw [hlinear]
  simpa only [mul_comm] using hc
