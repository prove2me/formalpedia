-- Prove2me | solution 1 for GlobalTheory.SplitCorr.unrAt_of_unrPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:32:13.830404+00:00
-- url     : https://prove2.me/submissions/fa4f6640-318f-4201-9204-3fd109e8372b

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_ee.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuaMatchingConjugatePrime
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftTransferHeckePolySplitPrime
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_a8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceUniformiserIdeleValueUnramifiedChar
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_48.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeOfMemPartW
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e5.hex_f8.Thm_GlobalTheory_Hk3_SplitMatch_unr
import Theorems.hex_f8.hex_be.Thm_GlobalTheory_LFun_compAt_ext
import Theorems.hex_73.hex_09.Thm_GlobalTheory_LFun_compAt_singleAt
import Theorems.hex_7f.hex_f6.Thm_GlobalTheory_LFun_finPart_of_isPrimeIdem
import Theorems.hex_24.hex_66.Thm_GlobalTheory_LFun_finSingle_ne
import Theorems.hex_1f.hex_7f.Thm_GlobalTheory_LFun_finSingle_self
import Theorems.hex_1c.hex_1e.Thm_GlobalTheory_LFun_finTens_locIdele
import Theorems.hex_fb.hex_67.Thm_GlobalTheory_LFun_infTens_locIdele
import Theorems.hex_d9.hex_58.Thm_GlobalTheory_LFun_singleAt_mem_intAE
import Theorems.hex_44.hex_85.Thm_GlobalTheory_LFun_singleAt_mul
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_PlaceIdem_parts_inj
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4e.hex_5f.Thm_GlobalTheory_UnitarySplit_parts_inj
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory GlobalTheory.SplitCorr
open GlobalTheory.Hk3 GlobalTheory.LFun
variable {D : D7}
namespace GlobalTheory.SplitCorr
theorem _root_.solution {w : HeightOneSpectrum (𝓞 D.host.E)} {e : AE D} (he : Formalism.L2.NTheta.IsIdemAt e w)
    {χ : (AE D)ˣ →* Circle} (h : UnrPl w χ) : UnrAt χ w := by
  intro y hy
  have hP : IsPrimeIdem w e (e + cA D e) := Or.inl ⟨he, rfl⟩
  have hf := finPart_of_isPrimeIdem hP
  have hc : ∀ (y : (w.adicCompletion D.host.E)ˣ) u, compAt D.host.F u (finPart D (locIdele D.host.F w y : AE D)) =
      Neutral.B1.finiteSingle D.host.E w y u := fun y u =>
    congrArg (fun z : FiniteAdeleRing (𝓞 D.host.E) D.host.E => z u) (finTens_locIdele (F := D.host.F) w y)
  have hint : ∀ y : (w.adicCompletion D.host.E)ˣ, Valued.v (y : w.adicCompletion D.host.E) = 1 →
      finPart D (e * (locIdele D.host.F w y : AE D)) ∈ intAE D := fun y hy => by
    rw [RingHom.map_mul, hf, singleAt_mul, one_mul, hc, finSingle_self]
    exact singleAt_mem_intAE hy.le
  have h1 : χ (locIdele D.host.F w y) = 1 := by
    refine GlobalTheory.Hk3.SplitMatch.unr he h _ ?_ (hint y hy) ?_
    · refine GlobalTheory.PlaceIdem.parts_inj D _ _ ?_ (compAt_ext fun u => ?_)
      · rw [RingHom.map_mul, show infPart D (locIdele D.host.F w y : AE D) = 1 from infTens_locIdele w y, mul_one]
      · rw [RingHom.map_mul, RingHom.map_mul, hc, RingHom.map_sub, RingHom.map_one, RingHom.map_sub, RingHom.map_one, hf]
        by_cases hu : u = w
        · subst hu
          rw [compAt_singleAt, sub_self, zero_mul]
        · rw [finSingle_ne hu, mul_one]
    · rw [← map_inv]
      refine hint _ ?_
      rw [Units.val_inv_eq_inv_val, map_inv₀, show Valued.v (y : w.adicCompletion D.host.E) = 1 from hy, inv_one]
  exact (congrArg Circle.toUnits h1).trans (map_one _)
end GlobalTheory.SplitCorr
