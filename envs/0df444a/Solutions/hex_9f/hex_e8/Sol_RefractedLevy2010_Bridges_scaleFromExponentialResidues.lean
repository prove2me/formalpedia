-- Prove2me | solution 1 for RefractedLevy2010.Bridges.scaleFromExponentialResidues
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:42:49.310175+00:00
-- url     : https://prove2.me/submissions/79620e39-ed26-4f0a-a4eb-1812b5c33282

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped Topology BigOperators
noncomputable section

theorem solution {ι : Type*} [Fintype ι] (W ψ : ℝ → ℝ) (q B : ℝ)
    (hW : IsScale ψ q W) (D θ : ι → ℝ)
    (hTail : ∀ p > B, 0 ≤ p ∧ q < ψ p ∧ (∀ i, θ i<p) ∧ (ψ p-q)⁻¹=∑ i,D i/(p-θ i)) :
    ∀ x ≥ (0:ℝ),W x=∑ i,D i*Real.exp (θ i*x) := by
  let F (x : ℝ) := ∑ i,D i*Real.exp (θ i*x)
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have hExact := continuousOn_Ioi_eq_of_laplace_eq_signed W F B
    (hW.2.2.1.mono Ioi_subset_Ici_self) hFc.continuousOn (by
      intro p hp
      obtain ⟨hp0,hψ,hOrd,hF⟩ := hTail p hp
      obtain ⟨hWi,hWl⟩ := hW.2.2.2.2 p hp0 hψ
      let H (i : ι) (x : ℝ) := D i*Real.exp ((θ i-p)*x)
      have hI (i : ι) : IntegrableOn (H i) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (sub_neg.mpr (hOrd i)) 0).const_mul _
      have hIE : (fun x => Real.exp (-p*x)*F x) = fun x => ∑ i,H i x := by
        funext x
        simp only [F,H,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [sub_mul,sub_eq_add_neg,Real.exp_add,← neg_mul]
        ring
      have hI' : IntegrableOn (fun x => ∑ i,H i x) (Ioi 0) :=
        integrable_finsetSum Finset.univ fun i _ => hI i
      rw [hIE]
      refine ⟨hWi,hI',?_⟩
      rw [hWl,hF,integral_finsetSum _ (fun i _ => hI i)]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [H]
      rw [integral_const_mul,integral_exp_mul_Ioi (sub_neg.mpr (hOrd i)) 0, mul_zero,Real.exp_zero,
        show θ i-p=-(p-θ i) by ring,neg_div_neg_eq,← mul_div_assoc,mul_one])
  intro x hx
  rcases lt_or_eq_of_le hx with h|h
  · exact hExact x h
  · subst x
    haveI : NeBot (𝓝[>] (0:ℝ)) := inferInstance
    have hW0 := (hW.2.2.1 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    exact tendsto_nhds_unique hW0
      ((hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).mono (fun x hx => (hExact x hx).symm)))
