-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.PpG_gq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:27:34.336578+00:00
-- url     : https://prove2.me/submissions/ae267bc9-7ea5-4134-b4a9-3cf15a359ceb

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_31.hex_59.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_nuG__gq_f4752216cc0b
import Theorems.hex_00.hex_51.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_phD_norm
import Theorems.hex_2a.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_star_mul_self_of_norm
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_dc.hex_65.Thm_PI_UnitaryGroupMassFormula_GsFr_Pm_mulVec
import Theorems.hex_9f.hex_db.Thm_PI_UnitaryGroupMassFormula_GsFr_Rk_mulVec
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r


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
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {c : Fin r → ℂ}
    (hc : ∀ a, c a ≠ 0) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (ζ : ℂ)
    (h : (μsec ζ)ᴴ * Hb k * μsec ζ = Hb k) (v : Fin (2 * r + k + 1) → ℂ) :
    PpG z z' (bigCell k r c (μsec ζ)) *ᵥ v =
      prW k r z' v - herm (Hpk k r) (prW k r z' v) (nu0' k r z z' μsec ζ) • nu0' k r z z' μsec ζ := by
  unfold PpG
  rw [sub_mulVec, ← mulVec_mulVec, Pm_mulVec, Rk_mulVec, nuG'_gq hz hz' hc μsec ζ h, hm_smul_r, smul_smul]
  congr 1
  have hl : star (conj (phD c)) * conj (phD c) = 1 :=
    star_mul_self_of_norm (by rw [Complex.norm_conj, phD_norm hc])
  rw [show star (conj (phD c)) * herm (Hpk k r) (prW k r z' v) (nu0' k r z z' μsec ζ) * conj (phD c) =
    (star (conj (phD c)) * conj (phD c)) * herm (Hpk k r) (prW k r z' v) (nu0' k r z z' μsec ζ) by ring, hl, one_mul]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
