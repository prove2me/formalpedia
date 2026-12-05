-- Prove2me | solution 1 for PositivityTheory.RL.lineEx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:27:20.065724+00:00
-- url     : https://prove2.me/submissions/505c4ddd-ee0e-4702-af30-023e35b8929e

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Theorems.hex_b7.hex_60.Thm_PositivityTheory_RL_continuous_exp_smul
import Theorems.hex_dd.hex_22.Thm_PositivityTheory_RL_exists_section
import Theorems.hex_36.hex_39.Thm_PositivityTheory_RL_exp_add_smul
import Theorems.hex_27.hex_3c.Thm_PositivityTheory_RL_exp_preserves
import Theorems.hex_a3.hex_ee.Thm_PositivityTheory_RL_frame_iff_smul
import Theorems.hex_9c.hex_21.Thm_PositivityTheory_RL_frame_inv
import Theorems.hex_1a.hex_c2.Thm_PositivityTheory_RL_map_form
import Theorems.hex_72.hex_7d.Thm_PositivityTheory_RL_mat_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL
theorem solution : GlobalTheory.RealLift.LineEx := by
  intro F E _ _ _ _ _ σ β _ _ R S τ J b C hcm hC Y hY
  obtain ⟨s, hs, hs'⟩ := exists_section hcm τ
  choose C' h1 h2 using fun w => frame_inv (hC w)
  have : ContinuousAdd (AE F E) := IsModuleTopology.toContinuousAdd (AF F) _
  let g : InfinitePlace F → ℝ → Matrix β β ℂ := fun w t => C w * NormedSpace.exp (t • Y w) * C' w
  have hg : ∀ w, Continuous (g w) := fun w =>
    (continuous_const.matrix_mul (continuous_exp_smul (Y w))).matrix_mul continuous_const
  have hgC : ∀ w t, g w t * C w = C w * NormedSpace.exp (t • Y w) := fun w t => by
    simp only [g]
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  let N : ℝ → Matrix β β (AE F E) := fun t => Matrix.of fun i j => s fun w => (g w t - 1) i j
  have hN : ∀ t u, evI F u = 0 → u • N t = 0 := fun t u hu => by
    ext i j
    exact (hs' _).1 u hu
  have hNc : Continuous N := continuous_matrix fun i j => hs.comp (continuous_pi fun w =>
    ((hg w).sub continuous_const).matrix_elem i j)
  let G : ℝ → Matrix β β (AE F E) := fun t => 1 + N t
  have hGc : Continuous G := continuous_const.add hNc
  have hG : ∀ t w, (G t).map (piInf (τ w)) = g w t := fun t w => by
    have e : (N t).map (piInf (τ w)) = g w t - 1 := by
      ext i j
      exact (hs' _).2 w
    simp only [G]
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), e, add_sub_cancel]
  have hG0 : G 0 = 1 := mat_ext hcm τ (fun u hu => by simp only [G, add_sub_cancel_left]; exact hN 0 u hu) fun w => by
    rw [hG, Matrix.map_one _ (map_zero _) (map_one _)]
    simp [g, h1]
  have hGm : ∀ a c, G (a + c) = G a * G c := fun a c => by
    refine mat_ext hcm τ (fun u hu => ?_) fun w => ?_
    · have e : G (a + c) - G a * G c = N (a + c) - N c - N a * G c := by
        simp only [G]
        noncomm_ring
      rw [e, smul_sub, smul_sub, ← Matrix.smul_mul, hN _ u hu, hN _ u hu, hN _ u hu]
      simp
    · rw [Matrix.map_mul, hG, hG, hG]
      conv_rhs => rw [show g w c = C w * NormedSpace.exp (c • Y w) * C' w from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hgC, Matrix.mul_assoc (C w), ← exp_add_smul]
  have hGU : ∀ t, (G t)ᵀ * J * (G t).map (cA σ) = J := fun t => by
    refine mat_ext hcm τ (fun u hu => ?_) fun w => ?_
    · have e0 : (G t).map (cA σ) = 1 + (N t).map (cA σ) := by
        simp only [G]
        rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
      have e : (G t)ᵀ * J * (G t).map (cA σ) - J = (N t)ᵀ * (J * (G t).map (cA σ)) + J * (N t).map (cA σ) := by
        rw [e0]
        simp only [G, Matrix.transpose_add, Matrix.transpose_one]
        noncomm_ring
      have e1 : u • (N t).map (cA σ) = 0 := by
        ext i j
        have := congrArg (cA σ) (congrFun (congrFun (hN t u hu) i) j)
        simpa using this
      rw [e, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, e1, ← Matrix.transpose_smul, hN t u hu]
      simp
    · rw [map_form hcm, hG]
      refine (frame_iff_smul (hC w) (hgC w t)).2 (exp_preserves ?_)
      have hY' : (Y w)ᴴ * Jm R S + Jm R S * Y w = 0 := hY w
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hY', smul_zero]
  let U : ℝ → GL β (AE F E) := fun t =>
    ⟨G t, G (-t), by rw [← hGm, add_neg_cancel, hG0], by rw [← hGm, neg_add_cancel, hG0]⟩
  have hU : Continuous U := Units.continuous_iff.2 ⟨hGc, hGc.comp continuous_neg⟩
  let γ : Multiplicative ℝ →* UG (cA σ) J :=
    { toFun := fun t => ⟨U t.toAdd, hGU _⟩
      map_one' := Subtype.ext (Units.ext hG0)
      map_mul' := fun a c => Subtype.ext (Units.ext (hGm _ _)) }
  refine ⟨γ, ⟨(hU.comp continuous_toAdd).subtype_mk _, fun t u hu => ?_⟩, fun t w => ?_⟩
  · show u • (1 + N t.toAdd - 1) = 0
    rw [add_sub_cancel_left, hN _ u hu]
  · show (G t).map (piInf (τ w)) * C w = _
    rw [hG, hgC]
