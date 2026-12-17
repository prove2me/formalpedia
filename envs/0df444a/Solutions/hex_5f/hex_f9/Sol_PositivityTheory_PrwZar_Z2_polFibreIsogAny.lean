-- Prove2me | solution 1 for PositivityTheory.PrwZar.Z2.polFibreIsogAny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:40:46.259924+00:00
-- url     : https://prove2.me/submissions/142ab642-0828-4d77-8a98-922c264834df

import Definitions.hex_c9.hex_df.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiDefs
import Definitions.hex_7f.hex_e4.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_KerMemKL
import Definitions.hex_c1.hex_58.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PfiFRangeFiniteClosed
import Definitions.hex_9b.hex_b7.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_SurjOfFiniteDimS
import Definitions.hex_16.hex_54.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_FibLamC
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsogenousRetractPolarisedFiniteExt
import Definitions.hex_68.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteClosedSubschemeRepresentsKernelAmpleStatement
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FlatAndSurjectiveOfSurjectivePointsStatement
import Definitions.hex_db.hex_25.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PolFibreIsogAny
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_03.hex_d2.Thm_GlobalTheory_FiniteData_relDim_pullback
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_T_exists_finite_closed_subscheme_represents_kernel_ample
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_01.hex_48.Thm_PositivityTheory_PrwZar_Z2_flat_surj_of_finite
import Theorems.hex_07.hex_92.Thm_PositivityTheory_PrwZar_Z2_isFinite_of_ker
import Theorems.hex_c1.hex_cc.Thm_PositivityTheory_PrwZar_Z2_ker_memKL
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase toBase)
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open PositivityTheory PositivityTheory.PrwZar PositivityTheory.PrwZar.Z2
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Ar.GR
namespace PositivityTheory.PrwZar.Z2
theorem _root_.solution : PositivityTheory.PrwZar.PolFibreIsogAny := by
  intro C _ _ v R _ _ hv A B _ _ P l g hA hB hgA hgB hD hD' hp Ω _ _ s
  have : IsMonHom l := hp.1
  obtain ⟨L, hL, ha, e⟩ := hp.2 Ω s
  have hA' := GlobalTheory.isAbelianScheme_pullback_obj s A hA
  have hB' := GlobalTheory.isAbelianScheme_pullback_obj s B hB
  have hgA' := GlobalTheory.FiniteData.relDim_pullback s A hgA
  have hgB' := GlobalTheory.FiniteData.relDim_pullback s B hgB
  haveI := hA'.comm
  obtain ⟨H, j, -, hH, hK⟩ := GlobalTheory.T.exists_finite_closed_subscheme_represents_kernel_ample GlobalTheory.globalFns_holds Ω ((Over.pullback s).obj A) hA' L hL ha
  have hfin : IsFinite ((Over.pullback s).map l).left :=
    isFinite_of_ker hA' hB' _ H j hH fun T x hx => (hK T x).1 (ker_memKL hD l s L hL e x hx)
  obtain ⟨hfl, hsu⟩ := flat_surj_of_finite hA' hB' g hgA' hgB' _ hfin
  exact ⟨hfin, hfl, hsu⟩
end PositivityTheory.PrwZar.Z2
