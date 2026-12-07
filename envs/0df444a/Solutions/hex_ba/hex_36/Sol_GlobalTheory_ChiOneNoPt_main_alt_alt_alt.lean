-- Prove2me | solution 1 for GlobalTheory.ChiOneNoPt.main_alt_alt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:33:45.380366+00:00
-- url     : https://prove2.me/submissions/bf2eec54-b078-4e58-85d7-4a385bcfcbc4

import Definitions.hex_6a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiOneAwayFromType
import Definitions.hex_0a.hex_8e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_CuspOfCq
import Mathlib
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_cd.hex_77.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MainAltAltAltMore
import Theorems.hex_d8.hex_fa.Thm_GlobalTheory_BlockCrys_isCrys_inv
import Theorems.hex_5e.hex_d9.Thm_GlobalTheory_BlockCrys_matCrysAt_iff
import Theorems.hex_70.hex_6d.Thm_GlobalTheory_BlockCrys_subDualRules_of_fontaine
import Theorems.hex_a1.hex_ee.Thm_GlobalTheory_ChiOneEnl_isCrys_chiE_of_constituent
import Theorems.hex_bc.hex_c7.Thm_GlobalTheory_ChiOneNoPt_eq_chi
import Theorems.hex_2d.hex_6f.Thm_GlobalTheory_ChiOneNoPt_integral
import Theorems.hex_55.hex_f5.Thm_GlobalTheory_ChiOneNoPt_isConstituent_chiGL
import Theorems.hex_33.hex_b5.Thm_GlobalTheory_CrysCoef_isCrys_inclusion
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_5a.hex_50.Thm_GlobalTheory_JumpDictionaryFoundation_continuous_chiGL
import Theorems.hex_4e.hex_cd.Thm_GlobalTheory_WeilDeligne_WD_unr_tw
import Theorems.hex_c1.hex_f2.Thm_P2M_UpperTheory_GalN_weak__67062ab841f9
import Theorems.hex_6d.hex_4d.Thm_P2M_UpperTheory_GalS_weak__9c33bcbba6a0
import Theorems.hex_53.hex_f6.Thm_P2M_UpperTheory_Lit_Car_weak__9d829a2d6564
import Theorems.hex_62.hex_c5.Thm_UpperTheory_GalN_RelA_tw
import Theorems.hex_18.hex_47.Thm_UpperTheory_GalN_RelW_tw
import Theorems.hex_78.hex_ba.Thm_UpperTheory_GalN_Spl_tw
import Theorems.hex_70.hex_74.Thm_UpperTheory_GalS_RelW_tw
import Theorems.hex_d3.hex_8a.Thm_UpperTheory_Lit_Car_RelA_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.ChiOneNoPt
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary GlobalTheory.JumpDictionaryFoundation
namespace GlobalTheory.ChiOneNoPt
theorem _root_.solution : GlobalTheory.Published.FontaineBcris → ∀ D : D7, SumRepresentations.tie0 D → _root_.Formalism.MainNotions.SumRepresentations.adm2_alt D → SumRepresentations.adm5 D →
    GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary.BlockCharParam D → GlobalTheory.HubX.MuUnr D → ∀ i : D.nd.Loc, D.nd.l i ∉ TwistedPlaces.gset D →
    GlobalTheory.PtCore.ChiOneE D i := by
  intro hF D _h0 h2 h5 hB hM i hl w hw L' hL
  obtain ⟨ρ, hρc, haway, habove⟩ :=
    (_root_.UpperTheory.GalS.weak' h2 i).2.2 (D.naut.tw (D.naut.muC i) D.naut.etaTinv) (sOne D) (integral D hB i)
  have hρ := eq_chi D h5 i w hw ρ hρc haway
  obtain ⟨hdR, hwd, -⟩ := habove w hw
  have hun : D.naut.unr (D.naut.wdOf i ρ w) := by
    rw [hwd]; exact (D.naut.unr_tw _ _).2 (hM i hl w hw)
  have hcW : D.naut.IsCrysW i ρ w := (D.naut.wdOf_unrL i ρ w hw hρc hdR).1 hun
  subst hρ
  have hc : Br.IsCrysW D.loc D.nbr i w hw (chiGL D i 1) :=
    (((D.loc_tie i w hw).2.1 1 _ (continuous_chiGL D i 1)).1).1 hcW
  have hR := GlobalTheory.BlockCrys.subDualRules_of_fontaine hF (D.nd.l i) (D.loc _) (D.locA _) ⟨D.locT _⟩
  have hE := GlobalTheory.CrysCoef.isCrys_inclusion (D.nd.l i) (D.loc _) (D.nbr i w hw).Kw (D.nbr i w hw).LL L' hL _ _
    ((GlobalTheory.BlockCrys.matCrysAt_iff D i w hw _).2 hc)
  exact GlobalTheory.BlockCrys.isCrys_inv _ (hR.1 _ _) (hR.2 _ _) _
    (GlobalTheory.ChiOneEnl.isCrys_chiE_of_constituent D i w hw L' hL (hR.1 _ _) _ _ (isConstituent_chiGL D i) hE)
end GlobalTheory.ChiOneNoPt
