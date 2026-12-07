-- Prove2me | solution 1 for GlobalTheory.CtTypGlob.exp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:28.540386+00:00
-- url     : https://prove2.me/submissions/9db65053-a89b-477c-8377-9d38bdf9cc54

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOneStatement
import Definitions.hex_6a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOneStatement
import Definitions.hex_04.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedAtGoodPlaces
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_98.hex_39.Thm_GlobalTheory_CtTyp_log_absE_eq_zero
import Theorems.hex_c1.hex_7a.Thm_GlobalTheory_CtTyp_norm_twAbs
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5f.hex_d4.Thm_GlobalTheory_PlaceAbove_exists_absE_locIdele_ne_one
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
noncomputable section
open GlobalTheory GlobalTheory.CtTypGlob
open GlobalTheory.IdeleLogHom GlobalTheory.CtTyp GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CtTypGlob
theorem _root_.solution {χ : (AE F E)ˣ →* ℂˣ} {s r : ℝ}
    (hs : ∀ t, Real.log ‖((χ t : ℂˣ) : ℂ)‖ = s * Real.log (absE F E t : ℝ)) {c : Chr F E}
    {w : HeightOneSpectrum (𝓞 E)} (h : ∀ x, χ (locIdele F w x) = twAbs c r (locIdele F w x)) : s = r := by
  obtain ⟨x, hx⟩ := GlobalTheory.PlaceAbove.exists_absE_locIdele_ne_one (F := F) w
  have h1 := hs (locIdele F w x)
  rw [h x, norm_twAbs, Real.log_rpow (absE_pos _)] at h1
  exact (mul_right_cancel₀ (fun h0 => hx (log_absE_eq_zero.1 h0)) h1).symm
end GlobalTheory.CtTypGlob
