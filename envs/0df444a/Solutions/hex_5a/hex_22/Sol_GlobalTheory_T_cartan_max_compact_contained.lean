-- Prove2me | solution 1 for GlobalTheory.T.cartan_max_compact_contained
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:52.851965+00:00
-- url     : https://prove2.me/submissions/aba2bfd8-90e4-479e-96e7-2fe4a1094ccf

import Mathlib
import Definitions.hex_0c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanMaxCompactContained
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_6a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanMaxCompactContainedStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_46.hex_94.Thm_GlobalTheory_ThK_SqIntMaxCptGen_exists_isMaxCpt_le_kInf_of_cartan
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E), B.IsGood σ → ∀ (n : ℕ) (Y : Spc F E n), (∀ i j, σ (Y.J j i) = -Y.J i j) →
      (∀ w, IsCartan (Complex.I • Y.J.map (B.emb w).1) (Y.θ w)) → ∀ (c : E) (hc : c ≠ 0), σ c = -c →
      ∃ K, IsMaxCpt σ (c • Y.J.map σ) K ∧ ∀ x ∈ K, (toGAd hσ Y.J hc).symm x ∈ KInf σ Y B.emb := by
  first | exact @GlobalTheory.ThK.SqIntMaxCptGen.exists_isMaxCpt_le_kInf_of_cartan | exact GlobalTheory.ThK.SqIntMaxCptGen.exists_isMaxCpt_le_kInf_of_cartan | (intros; apply GlobalTheory.ThK.SqIntMaxCptGen.exists_isMaxCpt_le_kInf_of_cartan <;> assumption)
end _root_.GlobalTheory.T
