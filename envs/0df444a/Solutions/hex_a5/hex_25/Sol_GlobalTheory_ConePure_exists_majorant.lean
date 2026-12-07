-- Prove2me | solution 1 for GlobalTheory.ConePure.exists_majorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:15.14349+00:00
-- url     : https://prove2.me/submissions/ab34e999-72e8-4587-9b44-f11a247db408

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
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4f.hex_f7.Thm_GlobalTheory_TateConv_bound
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_da.hex_82.Thm_GroundTheory_Global_integrable_zetaBound
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_98.hex_41.Thm_UpperTheory_Reformulated_B_Gr23_abs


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
attribute [-instance] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.measAF
open GroundTheory.Global GroundTheory.Global.IdeleGroup GlobalTheory.TateConv
namespace GlobalTheory.ConePure
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (μ : Measure (AE F E)ˣ) [μ.IsHaarMeasure] {s : ℝ} (hs : 1 < s) {U : Set (Fin (Module.finrank F E) → Af F)}
    (hU : IsCompact U) : ∃ (N : ℕ) (m : (AE F E)ˣ → ℝ), Integrable m μ ∧ (∀ l, 0 ≤ m l) ∧ ∀ l : (AE F E)ˣ,
      (fun i => (GlobalTheory.XTermMaj.crd F E (l : AE F E) i).2) ∈ U →
      (1 + ∑ i, ∑ v : InfinitePlace F, ‖(GlobalTheory.XTermMaj.crd F E (l : AE F E) i).1 v‖) ^ (-(N : ℝ)) *
        (absE F E l : ℝ) ^ s ≤ m l := by
  obtain ⟨N, k, L, C, hk, hb⟩ := GlobalTheory.TateConv.bound F E hs hU
  haveI : BorelSpace (AE F E)ˣ := ⟨rfl⟩
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  haveI : (μ.map (idl F E)).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ (idl F E)
  have h1 := ((integrable_zetaBound hs hk L).const_mul C).abs
  have h2 := h1.smul_measure_nnreal (c := Measure.haarScalarFactor (μ.map (idl F E)) (ideleMeasure E))
  rw [← Measure.isMulLeftInvariant_eq_smul] at h2
  refine ⟨N, _, (integrable_map_equiv (idl F E).toHomeomorph.toMeasurableEquiv _).1 h2, fun l => abs_nonneg _,
    fun l hl => ?_⟩
  have h3 := hb l
  rw [GlobalTheory.XTermMaj.maj, Set.indicator_of_mem hl, ← ENNReal.ofReal_mul (by positivity)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 (h3.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
end GlobalTheory.ConePure
