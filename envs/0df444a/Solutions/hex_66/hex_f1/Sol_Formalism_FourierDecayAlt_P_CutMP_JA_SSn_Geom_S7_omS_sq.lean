-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.omS_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:59:30.260913+00:00
-- url     : https://prove2.me/submissions/a5045441-3594-43ab-9be7-475968664808

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_e9.hex_66.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_prW_sq
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_b4.hex_39.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_eq
import Theorems.hex_26.hex_70.Thm_PI_UnitaryGroupMassFormula_GsFr_adj_LL
import Theorems.hex_d4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_ginv_cancel
import Theorems.hex_32.hex_40.Thm_PI_UnitaryGroupMassFormula_GsFr_ginv_xcofL_esI
import Theorems.hex_eb.hex_4e.Thm_PI_UnitaryGroupMassFormula_GsFr_omS_eq
import Theorems.hex_cc.hex_6e.Thm_PI_UnitaryGroupMassFormula_GsFr_xcofL_self
import Theorems.hex_6a.hex_04.Thm_PI_UnitaryGroupMassFormula_GsFr_xi_hermitian_cofactor_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {g : Mat k r}
    (hg : g ∈ GV k r) :
    herm (Hpk k r) (PI.UnitaryGroupMassFormula.GsFr.omS k r z z' g) (PI.UnitaryGroupMassFormula.GsFr.omS k r z z' g) =
      ((Gf k r z z' g / Tz k r z' : ℝ) : ℂ) := by
  rw [← PI.UnitaryGroupMassFormula.GsFr.omS_eq z z' hg]
  have h := prW_sq hz' (PI.UnitaryGroupMassFormula.GsFr.ginv_xcofL_esI z z' hg)
  have hs : herm (Hpk k r) (g⁻¹ *ᵥ PI.UnitaryGroupMassFormula.GsFr.xcofL k r z z' g) (g⁻¹ *ᵥ PI.UnitaryGroupMassFormula.GsFr.xcofL k r z z' g) =
      herm (Hpk k r) (PI.UnitaryGroupMassFormula.GsFr.xcofL k r z z' g) (PI.UnitaryGroupMassFormula.GsFr.xcofL k r z z' g) := by
    rw [← Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_UH hg, PI.UnitaryGroupMassFormula.GsFr.ginv_cancel hg]
  rw [hs, PI.UnitaryGroupMassFormula.GsFr.xcofL_self hz, PI.UnitaryGroupMassFormula.GsFr.xi_hermitian_cofactor_det hg, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq z,
    Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq z', PI.UnitaryGroupMassFormula.GsFr.adj_LL, star_star] at h
  have hT : ((Tz k r z' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz'.2.ne'
  have hG : Gf k r z z' g = Complex.normSq (Zhat k r z z' g).det -
      Tz k r z * Tz k r z' * Complex.normSq ((Zhat k r z z' g).submatrix Fin.castSucc Fin.castSucc).det := rfl
  rw [hG, Complex.ofReal_div, eq_div_iff hT]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def] at h
  unfold PI.UnitaryGroupMassFormula.GsFr.omW'
  linear_combination -h
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
