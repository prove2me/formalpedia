-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.kappaFibrePos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:56:23.024149+00:00
-- url     : https://prove2.me/submissions/bbc9442c-8bb1-48bd-8d43-084ca3de337f

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Theorems.hex_bc.hex_23.Thm_Formalism_FourierDecayAlt_P5_Kfp_qdet_symm
import Theorems.hex_5a.hex_08.Thm_Formalism_FourierDecayAlt_P5_Kfp_hs_pos
import Theorems.hex_07.hex_97.Thm_Formalism_FourierDecayAlt_P5_Kfp_kappa_aeval
import Theorems.hex_fc.hex_9b.Thm_Formalism_FourierDecayAlt_P5_Kfp_sep_real
import Theorems.hex_4c.hex_ac.Thm_Formalism_FourierDecayAlt_P5_Kfp_interp_exists
import Theorems.hex_aa.hex_de.Thm_Formalism_FourierDecayAlt_P5_Kfp_aeval_act
import Theorems.hex_3e.hex_32.Thm_Formalism_FourierDecayAlt_P5_Kfp_diagonal_transfer_action
import Theorems.hex_a6.hex_55.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_frame_sub
import Theorems.hex_a8.hex_27.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_sub
import Theorems.hex_1b.hex_82.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_frame_sub
import Theorems.hex_47.hex_0b.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_geom_package


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD Formalism.FourierDecayAlt.P5.Kfp
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution : KappaFibrePos := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' hPl X d hL hS hR hQ f hf Φ c g
  obtain ⟨hP, hz, hz', hTz, hTz', hπ, hπ'⟩ := hPl
  by_cases hx : (c, g) ∈ DomR P.k P.r z z'
  swap
  · have h1 : (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = 0 := Φ.2.1 (c, g) hx
    have h2 : (((d.κ f).1 Φ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = 0 :=
      ((d.κ f).1 Φ).2.1 (c, g) hx
    rw [h1, h2]
    simp [B.hsInner, B.hsVec]
  have hx' := hx
  obtain ⟨hc, hg, hG⟩ := hx'
  have hT : 0 < Tz P.k P.r z := by rw [hTz]; exact hP.T_pos
  have hT' : 0 < Tz P.k P.r z' := by rw [hTz']; exact hP.T'_pos
  obtain ⟨Bs, e', e, hB1, -, -, -, -, -, -, -, -⟩ := LieAlgebraWeightVectors.geom_package hz hz' hT hT' hg hG.ne'
  have hBz' : IsFrameOf P.k P.r [z'] Bs := LieAlgebraWeightVectors.frame_sub hB1 (by simp)
  have hπ'r := hπ'.2.1
  have hπ'c := hπ'.2.2.1
  have hu := hπ'.2.2.2.1
  obtain ⟨Y₀, hY₀⟩ := sep_real hP
  set w0 : ℝ := Y₀ + ((P.k : ℝ) - 2) / 2 with hw0
  set C : Module.End ℂ Wq := qdet (EB π' Bs) (w0 : ℂ) with hCdef
  have hC : C.IsSymmetric := qdet_symm hπ'r hπ'c hu hBz' w0
  obtain ⟨p, hpn, hpE⟩ := interp_exists (fun ρ => M.xC P ρ (Y₀ : ℂ)) hY₀ f hf (minpoly ℂ C).roots.toFinset
  have hκ : d.κ f = Polynomial.aeval (d.x (Y₀ : ℂ)) p := kappa_aeval d (Y₀ : ℂ) p f hpn
  have hx1 : fstAlg _ (d.x (Y₀ : ℂ)) = X.fn 5 * X.t (Y₀ : ℂ) 1 1 := by
    have h : d.x (Y₀ : ℂ) = d.L.GGi * X.QQ (Y₀ : ℂ) 1 1 := by
      rw [hQ]
      simp only [NFData.QQ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.cons_val_zero]
      rw [← mul_assoc, d.L.GGi_GG, one_mul]
    rw [h, hL.2.2.2.2.2.2.2.2.2.2.2.1]
    rfl
  have hfst : (d.κ f).1 = Polynomial.aeval (X.fn 5 * X.t (Y₀ : ℂ) 1 1) p := by
    rw [← hx1, Polynomial.aeval_algHom_apply, hκ]
    rfl
  have hact : ∀ (Ψ : RadSp P.k P.r z z' π π') (v : Wq),
      (((X.fn 5 * X.t (Y₀ : ℂ) 1 1) Ψ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c g v =
        (Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g (C v) := by
    intro Ψ v
    rw [diagonal_transfer_action X hz hz' hπ'r hπ'c hx Bs hB1 (Y₀ : ℂ) Ψ v, hCdef, hw0]
    push_cast
    rfl
  refine hs_pos ((Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g)
    ((((d.κ f).1 Φ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c g) C hC p ?_ ?_
  · intro μ hμ
    apply hpE
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral C))]
    exact Module.End.isRoot_of_hasEigenvalue hμ
  · intro v
    rw [hfst]
    exact aeval_act _ C hact p Φ v
end Formalism.FourierDecayAlt.P5
