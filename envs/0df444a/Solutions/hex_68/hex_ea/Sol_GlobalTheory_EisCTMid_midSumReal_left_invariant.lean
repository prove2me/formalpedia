-- Prove2me | solution 1 for GlobalTheory.EisCTMid.midSumReal_left_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:25:26.698321+00:00
-- url     : https://prove2.me/submissions/b706ee34-7f1a-4668-b058-55e048aafcdf

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_39.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermRationalUnipotent
import Definitions.hex_9c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinTransverseTermFormula
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_df.Thm_GlobalTheory_EisCTMid_rep_ht
import Theorems.hex_a4.hex_8d.Thm_GlobalTheory_EisCTMid_witt_frame_first_column_ne_zero
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory.EisCTMid
namespace GlobalTheory.EisCTMid
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), HidaSetting σ J X Y L a h →
    ∀ T, GlobalTheory.EisCT.IsTransv σ J (col0 X) T → ∀ ν ∈ ratPts σ J, ν ∈ unipRad σ J (col0 X) → ∀ (s : ℝ) (g : GAd σ J),
      ∑' t : GlobalTheory.EisCT.midSet σ J (col0 X) T, ENNReal.ofReal (h (t.1.1 * (ν * g)) ^ s) =
        ∑' t : GlobalTheory.EisCT.midSet σ J (col0 X) T, ENNReal.ofReal (h (t.1.1 * g) ^ s) := by
  intro F E _ _ _ _ _ σ n J r X Y L a h hS T hT ν hνr hνu s g
  have hx := witt_frame_first_column_ne_zero hS.2.2.2.2.1
  have hI := hS.2.2.2.2.2.2
  let μ : ratPts σ J := ⟨ν, hνr⟩
  refine (tsum_congr fun t => ?_).trans
    ((midEquiv hT μ hνu).tsum_eq (fun t => ENNReal.ofReal (h (t.1.1 * g) ^ s)))
  rw [show ν = (μ : GAd σ J) from rfl, rep_ht hI hx hT μ t.1 g]
  rfl
end GlobalTheory.EisCTMid
