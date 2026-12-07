-- Prove2me | solution 1 for GlobalTheory.GlueCount.locSet_encard_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:36:19.636978+00:00
-- url     : https://prove2.me/submissions/ffb0a746-1516-459a-837a-c34ca178dad3

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_bf.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsComplementUnitaryMulActionLocalInnerDatum
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumTransversalEqTsumOrbitQuotientGeneral
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryComplementMovesHermitianTermsStatement
import Definitions.hex_5c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumInvStabilizerEqTsumMulFiberStatement
import Definitions.hex_43.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedLatticesLocalDataUnimodularStatement
import Definitions.hex_bb.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalLatticesCountEqProdLocalCountsBadPlacesStatement
import Definitions.hex_c1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumRationalClassesEqProdLocalSumsStatement
import Definitions.hex_c4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryFixingSpanPreservesGluedLatticesStatement
import Definitions.hex_b8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteRationalStabiliserGluedLatticeLocalDataStatement
import Definitions.hex_b9.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedCountGluedLatticesEqMassMulLocal
import Theorems.hex_03.hex_15.Thm_P2M_GlobalTheory_GlueCount_rank_Vp__3db65df08482
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a0.hex_30.Thm_GlobalTheory_InnerDatumAct_inU_of_mem
import Theorems.hex_2c.hex_c6.Thm_GlobalTheory_InnerDatumAct_moves_act
import Theorems.hex_43.hex_56.Thm_GlobalTheory_InnerDatumAct_moves_comp
import Theorems.hex_f4.hex_d8.Thm_GlobalTheory_InnerDatumAct_moves_one
import Theorems.hex_e6.hex_32.Thm_GlobalTheory_InnerDatumAct_moves_unique
import Theorems.hex_b4.hex_9b.Thm_GlobalTheory_T_unitaryComplement_moves_hermitianTerms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlueCount
namespace GlobalTheory.GlueCount
theorem _root_.solution : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (u u' : D.what₂.Word) (F G : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' G' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (P : Finset (PlF D)) (d0 : Dat Z FP), 4 * D.R.rS + 7 ≤ D.R.k → BaseOK (Tu D u) (Tu D u') F F' P d0 → StdOff Z P F G F' G' → ∀ (p : PlF D) (d d' : LocNG.Datum (FP p)), LocNG.Datum.Rel d d' → ((locSet G G' p d).encard : ℝ≥0∞) = ((locSet G G' p d').encard : ℝ≥0∞) := by
  intro D Z FP u u' F G F' G' P d0 _ hB _ p
  have aux : ∀ g ∈ (FP p).UW0, ∀ d d' : LocNG.Datum (FP p), LocNG.Datum.Moves g d d' →
      (locSet G G' p d).Nonempty → (locSet G G' p d).encard = (locSet G G' p d').encard := by
    intro g hg d d' hmv ⟨Λ, hΛ⟩
    obtain ⟨n, hn, hf, -⟩ := hΛ.1.2.2.1
    obtain ⟨n', hn', hf', -⟩ := hΛ.1.2.2.2.1
    have key := (GlobalTheory.T.unitaryComplement_moves_hermitianTerms (Z.M p) (Z.agree p).1 (locH Z p) D.R.rS D.R.k (FP p) (rank_Vp' D p)
      (hB.2.1 p) _ _ ⟨n, hn, hf⟩ ⟨n', hn', hf'⟩ g hg d d' hmv).2
    have hset : locSet G G' p d' = LocNG.img g '' locSet G G' p d := key.symm
    rw [hset]
    refine (Set.InjOn.encard_image fun x _ y _ hxy => ?_).symm
    exact Submodule.map_injective_of_injective (f := (g : Vp D p →ₗ[(D.s.atP p).Ep] Vp D p).restrictScalars (Z.M p).L.O)
      g.injective hxy
  have back : ∀ g ∈ (FP p).UW0, ∀ d d' : LocNG.Datum (FP p), LocNG.Datum.Moves g d d' →
      LocNG.Datum.Moves g⁻¹ d' d := by
    intro g hg d d' hmv
    have hU := GlobalTheory.InnerDatumAct.inU_of_mem hg
    have hUi := GlobalTheory.InnerDatumAct.inU_of_mem ((FP p).UW0.inv_mem hg)
    have h1 := GlobalTheory.InnerDatumAct.moves_act hUi d'
    have h2 := GlobalTheory.InnerDatumAct.moves_comp hU hmv h1
    rw [inv_mul_cancel] at h2
    have h3 := GlobalTheory.InnerDatumAct.moves_unique (GlobalTheory.InnerDatumAct.inU_of_mem ((FP p).UW0.one_mem))
      (GlobalTheory.InnerDatumAct.moves_one d) h2
    rw [h3]
    exact h1
  rintro d d' ⟨g, hg, hmv⟩
  by_cases hne : (locSet G G' p d).Nonempty
  · rw [aux g hg d d' hmv hne]
  by_cases hne' : (locSet G G' p d').Nonempty
  · rw [aux g⁻¹ ((FP p).UW0.inv_mem hg) d' d (back g hg d d' hmv) hne']
  rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.not_nonempty_iff_eq_empty.1 hne']
end GlobalTheory.GlueCount
