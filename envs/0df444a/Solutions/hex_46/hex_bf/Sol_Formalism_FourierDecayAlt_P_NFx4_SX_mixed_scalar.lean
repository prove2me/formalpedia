-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.mixed_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:20:36.110204+00:00
-- url     : https://prove2.me/submissions/42ee2e7d-4dde-4876-9126-28fa8d8a8d21

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_6a.hex_10.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_rho_ne
import Theorems.hex_33.hex_09.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_rho_up
import Theorems.hex_73.hex_d7.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_rho_ne
import Theorems.hex_8f.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_xEx_split
import Theorems.hex_96.hex_27.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_prod_shift
import Theorems.hex_aa.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_rho_up
import Theorems.hex_c3.hex_4f.Thm_Formalism_FourierDecayAlt_P_Mx6_xEx_split
import Theorems.hex_04.hex_e5.Thm_Formalism_FourierDecayAlt_P_Mx7_rho_up
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (hP : P.OK) {l j : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l)
    {τ ρ σ : M.Ty P} (hτ : M.Up P l τ ρ) (hτσ : M.Up P j τ σ) :
    let u : ℂ := -(M.rho P σ l : ℂ)
    let v : ℂ := -(M.rho P σ j : ℂ)
    M.xEx P {l} σ u * M.xEx P {j} ρ v = M.xEx P {j} τ v * M.xEx P {l} τ u ∧
      M.xEx P {l} σ u * M.xEx P {j} ρ v ≠ 0 ∧ u - v ≠ 0 := by
  intro u v
  have hρi : ∀ i ∈ Icc 1 (P.k - 1), M.rho P ρ i = M.rho P τ i + if i = l then 1 else 0 := fun i hi => rho_up hτ hi
  have hσi : ∀ i ∈ Icc 1 (P.k - 1), M.rho P σ i = M.rho P τ i + if i = j then 1 else 0 := fun i hi => rho_up hτσ hi
  have sl : M.rho P σ l = M.rho P τ l := by rw [hσi l hl, if_neg (Ne.symm hjl), add_zero]
  have sj : M.rho P σ j = M.rho P τ j + 1 := by rw [hσi j hj, if_pos rfl]
  have rl : M.rho P ρ l = M.rho P τ l + 1 := by rw [hρi l hl, if_pos rfl]
  have A1 := xEx_split l j hj hjl σ u
  have A2 := xEx_split l j hj hjl τ u
  have A3 := xEx_split j l hl (Ne.symm hjl) ρ v
  have A4 := xEx_split j l hl (Ne.symm hjl) τ v
  rw [prod_shift (τ := τ) (fun i hi h1 h2 => by rw [hσi i hi, if_neg h2, add_zero])] at A1
  rw [prod_shift (τ := τ) (fun i hi h1 h2 => by rw [hρi i hi, if_neg h2, add_zero])] at A3
  set Qu := ∏ i ∈ ((Icc 1 (P.k - 1)).erase l).erase j, (u + (M.rho P τ i : ℂ)) with hQu
  set Qv := ∏ i ∈ ((Icc 1 (P.k - 1)).erase j).erase l, (v + (M.rho P τ i : ℂ)) with hQv
  have hu : u = -(M.rho P τ l : ℂ) := by simp only [u, sl]
  have hv : v = -(M.rho P τ j : ℂ) - 1 := by simp only [v, sj]; push_cast; ring
  have ne1 : (M.rho P τ j : ℂ) - M.rho P τ l + 1 ≠ 0 := by
    have := rho_ne hP σ hj hl hjl; rw [sj, sl] at this
    intro h; apply this; exact_mod_cast (by push_cast; linear_combination h : ((M.rho P τ j + 1 : ℝ) : ℂ) = (M.rho P τ l : ℂ))
  have ne2 : (M.rho P τ l : ℂ) - M.rho P τ j ≠ 0 := by
    have := rho_ne hP τ hl hj (Ne.symm hjl)
    intro h; apply this; exact_mod_cast (by linear_combination h : ((M.rho P τ l : ℝ) : ℂ) = (M.rho P τ j : ℂ))
  have nQu : Qu ≠ 0 := by
    rw [hQu]; refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
    simp only [Finset.mem_erase] at hi
    have := rho_ne hP τ hi.2.2 hl hi.2.1
    rw [hu]; intro h; apply this; exact_mod_cast (by linear_combination h : ((M.rho P τ i : ℝ) : ℂ) = (M.rho P τ l : ℂ))
  have nQv : Qv ≠ 0 := by
    rw [hQv]; refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
    simp only [Finset.mem_erase] at hi
    have := rho_ne hP σ hi.2.2 hj hi.2.1
    rw [hσi i hi.2.2, if_neg hi.2.1, add_zero, sj] at this
    rw [hv]; intro h; apply this; exact_mod_cast (by push_cast; linear_combination h : ((M.rho P τ i : ℝ) : ℂ) = ((M.rho P τ j + 1 : ℝ) : ℂ))
  refine ⟨?_, ?_, ?_⟩
  · rw [A1, A2, A3, A4, sj, rl, hu, hv]; push_cast; ring
  · rw [A1, A3, sj, rl, hu, hv]; push_cast
    have e : (-(M.rho P τ l : ℂ) + ((M.rho P τ j : ℂ) + 1)) * Qu * ((-(M.rho P τ j : ℂ) - 1 + ((M.rho P τ l : ℂ) + 1)) * Qv)
      = ((M.rho P τ j : ℂ) - M.rho P τ l + 1) * ((M.rho P τ l : ℂ) - M.rho P τ j) * Qu * Qv := by ring
    rw [e]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ne1 ne2) nQu) nQv
  · rw [hu, hv]; intro h; apply ne1; linear_combination h
end Formalism.FourierDecayAlt.P.NFx4.SX
