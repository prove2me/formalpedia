-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Pl.linkUnr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T17:10:37.158422+00:00
-- url     : https://prove2.me/submissions/88c0ae02-6530-46c3-bd85-2eb751fcf700

import Definitions.hex_4d.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_PlacesOverFinite_LinkedEndEOf
import Definitions.hex_a3.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CrDefs
import Definitions.hex_b5.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsUnramifiedAtTotallyRealOfInertiaLeRestrictionR
import Definitions.hex_f3.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsSplitAtOfDecompositionLeRestrictionRange
import Definitions.hex_70.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_PlacesOverFinite_LinkUnr
import Theorems.hex_74.hex_72.Thm_Formalism_CountingSumsFrames_GoodRankMultinomialDepth_split
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c9.hex_d0.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_SpanImageLemmas_split
import Theorems.hex_82.hex_11.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_split
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_27.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMTypeEmbeddings_IsCuspParam_unr
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_db.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_split
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split
import Theorems.hex_94.hex_96.Thm_UpperTheory_V_Pr_GalLink_mem_range_resP
import Theorems.hex_e7.hex_e7.Thm_UpperTheory_V_Pr_natCast_place
import Theorems.hex_0c.hex_6b.Thm_UpperTheory_isSplitAt_of_decomposition_le_restriction_range
import Theorems.hex_b9.hex_05.Thm_UpperTheory_isUnramifiedAt_totallyReal_of_inertia_le_restriction_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.UnitaryBC UpperTheory.V
open UpperTheory.V.W (Plc Lp resP)
private theorem isPlaceOver_under {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω]
    {A : ValuationSubring Ω} {w : Plc L} (h : IsPlaceOver A w) : IsPlaceOver A (w.under (𝓞 (Lp L))) := by
  intro x
  exact h (algebraMap _ (𝓞 L) x)
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.UnitaryBC UpperTheory.V
open UpperTheory.V.W (Plc Lp resP)
namespace UpperTheory.V.Z.Sym.Pl
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Pl.LinkUnr := by
  intro Ω _ _ _ l _ O _ _ η Ψ σ g₁ B M L _ _ _ _ Φ k
  haveI : IsAlgClosure L Ω :=
    { isAlgClosed := IsAlgClosure.isAlgClosed ℚ
      isAlgebraic := haveI : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
        Algebra.IsAlgebraic.tower_top (K := ℚ) L }
  refine ⟨UpperTheory.isUnramifiedAt_totallyReal_of_inertia_le_restriction_range L Ω fun A _ _ g hg => (k.mem_range_resP g).2 (k.unr A ⟨hg, (Pr.toUpl Ω L g).2⟩), fun w hw => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ValuationSubring Ω, IsPlaceOver A w := exists_isPlaceOver Ω w
  have hM : A.valuation (M : Ω) < 1 := (Pr.natCast_place hA M).2 hw
  exact UpperTheory.isSplitAt_of_decomposition_le_restriction_range L Ω A _ (isPlaceOver_under hA)
    (fun g hg => (k.mem_range_resP g).2 (k.split A hM ⟨hg, (Pr.toUpl Ω L g).2⟩)) w rfl
end UpperTheory.V.Z.Sym.Pl
