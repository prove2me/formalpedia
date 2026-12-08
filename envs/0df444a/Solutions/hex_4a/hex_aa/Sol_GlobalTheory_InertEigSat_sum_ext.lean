-- Prove2me | solution 1 for GlobalTheory.InertEigSat.sum_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:18:31.161282+00:00
-- url     : https://prove2.me/submissions/b17c1bad-a002-471a-8ecd-dab0b410842a

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_25.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaEigenCompatibilitySecond
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValMulVecLe
import Definitions.hex_af.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaEigenCompatibilityNinth
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c5.hex_64.Thm_GlobalTheory_DefLiftHecke_ext_hkF
import Theorems.hex_8b.hex_c4.Thm_GlobalTheory_DefLiftHecke_ext_level
import Theorems.hex_6d.hex_eb.Thm_GlobalTheory_DefLiftHecke_one_pow_notMem
import Theorems.hex_ec.hex_96.Thm_GlobalTheory_DownLift_Params_ext_level
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5a.hex_4e.Thm_GlobalTheory_InertLoc_Chart_ext
import Theorems.hex_1c.hex_ba.Thm_GlobalTheory_LevOp_level_operators
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_be.hex_17.Thm_GlobalTheory_SphLabelOps_label_operators
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.InertEigSat
open Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Mult Formalism.L2.Theta Formalism.L2.DIV GlobalTheory.Hk3
set_option maxHeartbeats 1000000
namespace GlobalTheory.InertEigSat
theorem _root_.solution {D : D7} {V : HSp D} (c : CoefA V) (hc : c.Is)
    {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (hβ : IsSDFrame V β Λ 1)
    {L : LevDat D.host.E ℂ V.rank} {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hw : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ w ∧ ¬ Formalism.IndefR.Lev.IsConjPl PP w) {f : Bridge.Gf V → c.W}
    (hf : f ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ)
    {d : List ℤ} {R : Finset (GA D V)} (hR : SphOp V w d R) (z : ℂ)
    (he : hkF V w (Finsupp.single d 1) f = z • f) (g : GA D V) :
    ∑ γ ∈ R, c.ext f (g * γ) = z • c.ext f g := by
  obtain ⟨n, hB⟩ := hβ
  rw [one_pow] at hB
  have h1 : ((1 : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal := GlobalTheory.DefLiftHecke.one_pow_notMem w 0
  obtain ⟨hk, -⟩ := GlobalTheory.LevOp.level_operators V β Λ 1 (flag1L L) hB w h1 hw
  have h2 := ((GlobalTheory.SphLabelOps.label_operators V w).1 d R hR).2 _
    (GlobalTheory.PRep.rightReg ℂ (GA D V) c.W) (c.ext f) fun k hkk => funext fun g =>
      GlobalTheory.DefLiftHecke.ext_level c hc hf (hk k hkk).1 (hk k hkk).2 g
  have h3 := congrFun h2 g
  have h4 := GlobalTheory.DefLiftHecke.ext_hkF c hc w (Finsupp.single d 1) f g
  rw [he, map_smul, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, one_smul] at h4
  rw [opOf, Finsupp.sum_single_index (by exact zero_smul _ _), one_smul, Finset.sum_apply, LinearMap.sum_apply,
    Finset.sum_apply] at h3
  exact h3.trans h4.symm
end GlobalTheory.InertEigSat
