-- Prove2me | solution 1 for GlobalTheory.ConePure.exists_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:51.972463+00:00
-- url     : https://prove2.me/submissions/6b20892d-b631-4168-9d92-75c4278751aa

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
import Definitions.hex_2b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteParts
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenTripleStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarEigenStatement
import Definitions.hex_90.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarUnfolding
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_SchwartzPettis_exists_integral
import Theorems.hex_e5.hex_91.Thm_GlobalTheory_SchwartzPettis_iter_integral
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConePure
open scoped SchwartzMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {T : Type} [MeasurableSpace T]
  {μ : Measure T}
namespace GlobalTheory.ConePure
theorem _root_.solution (f : T → 𝓢(V, ℂ)) (hm : ∀ y, AEStronglyMeasurable (fun t => f t y) μ) (b : ℕ → ℕ → T → ℝ)
    (hbi : ∀ k n, Integrable (b k n) μ) (hb : ∀ k n t, SchwartzMap.seminorm ℂ k n (f t) ≤ b k n t) :
    ∃ g : 𝓢(V, ℂ), (∀ y, g y = ∫ t, f t y ∂μ) ∧ ∀ k n, SchwartzMap.seminorm ℂ k n g ≤ ∫ t, b k n t ∂μ := by
  obtain ⟨g, hg, -⟩ := GlobalTheory.SchwartzPettis.exists_integral f hm fun k n => ⟨_, hbi k n, hb k n⟩
  refine ⟨g, hg, fun k n => SchwartzMap.seminorm_le_bound ℂ k n g
    (integral_nonneg fun t => (apply_nonneg _ _).trans (hb k n t)) fun x => ?_⟩
  rw [show (g : V → ℂ) = fun y => ∫ t, f t y ∂μ from funext hg,
    (GlobalTheory.SchwartzPettis.iter_integral f hm (fun n => ⟨_, hbi 0 n, hb 0 n⟩) n).2.1]
  calc _ = ‖∫ t, ‖x‖ ^ k • iteratedFDeriv ℝ n (f t) x ∂μ‖ := by rw [integral_smul, norm_smul, norm_pow, norm_norm]
    _ ≤ _ := norm_integral_le_of_norm_le (hbi k n) (Eventually.of_forall fun t => by
      rw [norm_smul, norm_pow, norm_norm]
      exact (SchwartzMap.le_seminorm ℂ k n (f t) x).trans (hb k n t))
end GlobalTheory.ConePure
