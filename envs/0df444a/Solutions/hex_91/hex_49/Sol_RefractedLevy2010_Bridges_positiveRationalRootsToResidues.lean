-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveRationalRootsToResidues
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:42:49.353692+00:00
-- url     : https://prove2.me/submissions/e550b384-ca11-45dd-9b01-3c08f01de571

import Mathlib
import Theorems.hex_0f.hex_ed.Thm_RefractedLevy2010_Bridges_positiveResidueNodalPolynomial
import Theorems.hex_5d.hex_ba.Thm_RefractedLevy2010_Bridges_rationalScaleResidues

open Set Filter Polynomial Finset
open scoped BigOperators Polynomial Topology
noncomputable section

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b θ : ι → ℝ) (hθ : Function.Injective θ) (i₀ : ι) (ha₀ : a i₀ = 0)
    (c q : ℝ) (hc : c ≠ 0) (ψ : ℝ → ℝ)
    (hForm : ∀ t, (∀ j,t ≠ a j) → ψ t-q = t*(c-∑ j,b j/(t-a j)))
    (hRoot : ∀ i, (∀ j,θ i ≠ a j) ∧ ψ (θ i)=q ∧ DifferentiableAt ℝ ψ (θ i))
    (t : ℝ) (ht : ∀ j,t ≠ a j) (ht' : ∀ i,t ≠ θ i) :
    (ψ t-q)⁻¹ = ∑ i,(deriv ψ (θ i))⁻¹/(t-θ i) := by
  let s : Finset ι := Finset.univ
  let N := Lagrange.nodal s a
  let P := Lagrange.nodal (s.erase i₀) a
  let Q := C c*N-∑ i ∈ s,C (b i)*Lagrange.nodal (s.erase i) a
  obtain ⟨hQd,hQc,hQev⟩ := RefractedLevy2010.Bridges.positiveResidueNodalPolynomial a b c hc
  change Q.degree = #s at hQd
  change Q.leadingCoeff = c at hQc
  have hOff (v : ℝ) (hv : ∀ i,v ≠ a i) : Q.eval v = P.eval v*(ψ v-q) := by
    have h := hQev v hv
    change Q.eval v=N.eval v*(c-∑ i,b i/(v-a i)) at h
    have hN : N.eval v=v*P.eval v := by
      have H := congrArg (Polynomial.eval v) (Lagrange.nodal_eq_mul_nodal_erase
        (v := a) (mem_univ i₀ : i₀∈s))
      simpa only [eval_mul,eval_sub,eval_X,eval_C,ha₀,sub_zero] using H
    rw [h,hN,hForm v hv]
    ring
  have hN (v : ℝ) (hv : ∀ i,v ≠ a i) : P.eval v ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (fun i _ => hv i)
  have hFac : Q = C c*Lagrange.nodal s θ := by
    let Q' := C c*Lagrange.nodal s θ
    have hd : Q'.degree = #s := by
      dsimp [Q']
      rw [degree_C_mul hc,Lagrange.degree_nodal]
    have hlead : Q'.leadingCoeff = c :=
      Lagrange.nodal_monic.leadingCoeff_C_mul c
    apply Polynomial.eq_of_degree_le_of_eval_index_eq s hθ.injOn hQd.le
      (hQd.trans hd.symm) (hQc.trans hlead.symm)
    intro i hi
    have h := hOff (θ i) (hRoot i).1
    change Q.eval (θ i) = Q'.eval (θ i)
    rw [h,(hRoot i).2.1,sub_self,mul_zero]
    simp only [Q',eval_mul,eval_C,Lagrange.eval_nodal_at_node hi,mul_zero]
  have hPd : P.degree < (Fintype.card ι : WithBot ℕ) := by
    change (Lagrange.nodal (s.erase i₀) a).degree < (#s : WithBot ℕ)
    rw [Lagrange.degree_nodal]
    exact WithBot.coe_lt_coe.mpr (Finset.card_erase_lt_of_mem (mem_univ i₀ : i₀∈s))
  exact RefractedLevy2010.Bridges.rationalScaleResidues θ hθ a c q hc P Q ψ
    hPd hFac hOff hN hRoot t ht ht'
