-- Prove2me | solution 1 for GlobalTheory.ThK.SplitSiegel.mem_siegel_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:32.109494+00:00
-- url     : https://prove2.me/submissions/3680be9d-0c64-4eb2-bfb8-bdf3769697a5

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_57.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralKeepsDoublingDiagonalAdicCompletio
import Definitions.hex_f6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubledUnitaryChartSplitPlace
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasIwasawaDecompositionDoubledSplitPlace
import Definitions.hex_a6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormCmExtensionSplitPlaceEqZpow
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_60.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalPreservingInSiegelParabolic
import Theorems.hex_3d.hex_d2.Thm_GlobalTheory_ThK_SplitSiegel_keepsDiag_map_of_sub_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_de.hex_f5.Thm_GlobalTheory_Core_Rk_IwSplit_mem_siegelH_of_split
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_08.hex_72.Thm_GlobalTheory_DblIwasawa_transpose_dblGram
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitSiegel
namespace GlobalTheory.ThK.SplitSiegel
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (X₂ : Spc F E (n + n)), J.det ≠ 0 → X₂.J = dblGram finSumFinEquiv J → ∀ (v : Pl F) (t : E →ₐ[F] Fv F v) (p : UA σ X₂.J), p ∈ UAt σ X₂ (evFin F v) → KeepsDiag finSumFinEquiv ((mat p).map (piW t)) → p ∈ siegelOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype := by
  intro F E _ _ _ _ _ σ hcm n J X₂ hJ hQ v t p hp hk
  have hent : ∀ i j, At (evFin F v) ((mat p - 1) i j) := fun i j u hu => congrFun (congrFun (hp u hu) i) j
  have hQ' : X₂.Jᵀ = dblGram finSumFinEquiv Jᵀ := by rw [hQ, GlobalTheory.DblIwasawa.transpose_dblGram]
  have key : (GlobalTheory.IwLine.ofGAd σ X₂.J).symm p ∈ siegelH (AF F) σ X₂.Jᵀ := by
    refine mem_siegelH_adelic.2 ⟨fun w => mem_siegelOf.2 ?_, fun u => ?_⟩
    · exact keepsDiag_map_of_sub_one (compInf F E w : AE F E →+* _) fun i j => (at_evFin_iff.1 (hent i j)).1 w
    · by_cases hu : u = v
      · subst hu
        exact GlobalTheory.Core.Rk.IwSplit.mem_siegelH_of_split hcm hQ' (by rwa [Matrix.det_transpose]) t
          (mem_stabGL_diagSub.2 hk)
      · exact mem_siegelOf.2 (keepsDiag_map_of_sub_one (compFin F E u : AE F E →+* _)
          fun i j => (at_evFin_iff.1 (hent i j)).2 u hu)
  exact mem_siegelOf.2 (mem_siegelOf.1 key)
end GlobalTheory.ThK.SplitSiegel
