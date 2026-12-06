-- Prove2me | solution 1 for GlobalTheory.VacStabFixed.vacFixedAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:09:17.073799+00:00
-- url     : https://prove2.me/submissions/761b86e6-8d8c-4a49-b3d9-dc937de77dd8

import Mathlib
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplit
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFixesVacuumNonSplitPlaceUnramifiedStatement
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Definitions.hex_d1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsDetAtUnram
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Theorems.hex_3c.hex_f3.Thm_GlobalTheory_VacStabFixed_unramAt_of
import Theorems.hex_68.hex_55.Thm_GlobalTheory_VacStabFixed_suppPl_of
import Theorems.hex_09.hex_eb.Thm_GlobalTheory_VacStabFixed_unram_detAt
import Theorems.hex_52.hex_dd.Thm_GlobalTheory_VacStabFixed_om_split_halves
import Theorems.hex_2d.hex_d8.Thm_GlobalTheory_VacStabFixed_half_mem_place
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_67.hex_b5.Thm_GlobalTheory_FinWeilO_exists_half_of_nonSplit
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_37.hex_55.Thm_GlobalTheory_LatVac_evalV_singleV_ne
import Theorems.hex_b7.hex_8a.Thm_GlobalTheory_LatVac_evalV_singleV_same
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_a1.hex_ac.Thm_GlobalTheory_LocalLatStab_actO_mem
import Theorems.hex_55.hex_c4.Thm_GlobalTheory_LocalLatStab_inv_keeps
import Theorems.hex_c3.hex_46.Thm_GlobalTheory_LocalLatStab_mem_latO_place_iff_actO
import Theorems.hex_6e.hex_49.Thm_GlobalTheory_Mem_EtaTilde_exists_etaTilde
import Theorems.hex_85.hex_f8.Thm_GlobalTheory_SplitHeckeLabel_evalV_singleV_ne
import Theorems.hex_b8.hex_00.Thm_GlobalTheory_SplitHeckeLabel_evalV_singleV_same
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_fa.hex_72.Thm_GlobalTheory_T_weilDatum_fixes_vacuum_nonSplitPlace_unramified
import Theorems.hex_a0.hex_dd.Thm_GlobalTheory_VecInvInert_idem_smul_eq
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField
open MeasureTheory GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
open scoped TensorProduct
open GlobalTheory GlobalTheory.VacStabFixed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.VacStabFixed
theorem _root_.solution (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) : VacFixedAt D v := by
  intro ψ S T χS χT om hW uS uT LS LT hS hT f hf hvac k k' hk hk'
  obtain ⟨ε, hε⟩ : ∃ ε, IsPlaceIdem D v ε :=
    ⟨_, singleV D.host.F v 1, rfl, GlobalTheory.SplitIdem.evalV_singleV_same _ _ _,
      fun w hw => GlobalTheory.SplitIdem.evalV_singleV_ne _ _ _ hw⟩
  have uS' := unramAt_of hε uS
  have uT' := unramAt_of hε uT
  have sk := suppPl_of hε hk
  have sk' := suppPl_of hε hk'
  by_cases hsp : ∃ e : AE D, IsSplitIdem D e ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) ε
  · obtain ⟨e, he, hb⟩ := hsp
    have he' := GlobalTheory.SplitScalar.isSplitIdem_conj he
    have s1 : algebraMap (AF D.host.F) (AE D) ε * e = e := by
      rw [← hb]; linear_combination he.1 + he.2.1
    have s2 : algebraMap (AF D.host.F) (AE D) ε * cA D e = cA D e := by
      rw [← hb]; linear_combination he'.1 + he.2.1
    have key := om_split_halves hW hS hT he (fun i j => by rw [hb]; exact sk i j) (fun i j => by rw [hb]; exact sk' i j)
      (fun u hu => ⟨GlobalTheory.LocalLatStab.actO_mem S T _ _ _ k k' (fun y hy => (hk.2.2 y).1 hy)
          (fun y hy => (hk'.2.2 y).1 hy) u hu,
        GlobalTheory.LocalLatStab.actO_mem S T _ _ _ k⁻¹ k'⁻¹ (GlobalTheory.LocalLatStab.inv_keeps S _ k hk.2.2)
          (GlobalTheory.LocalLatStab.inv_keeps T _ k' hk'.2.2) u hu⟩)
      (GlobalTheory.VecInv.isDetAt_detAt e he.1 S k) (GlobalTheory.VecInv.isDetAt_detAt e he.1 T k') hf
      (fun u hu hh => hvac.2 e he u (half_mem_place hε s1 hu hh) hh)
      (fun u hu hh => hvac.2 _ he' u (half_mem_place hε s2 hu hh) hh)
    rwa [splitFacO, unram_detAt hS.1 hk.2.2 he.1 s1 uT', unram_detAt hT.1 hk'.2.2 he.1 s1 uS', inv_one, mul_one,
      Circle.coe_one, one_smul] at key
  · have hv : NonSplitAt D v ε := ⟨hε, hsp⟩
    obtain ⟨η, e1, e2, e3, e4⟩ := GlobalTheory.Mem.EtaTilde.exists_etaTilde D
    refine GlobalTheory.T.weilDatum_fixes_vacuum_nonSplitPlace_unramified D ψ hW.std S T LS LT hS hT χS χT om ⟨η, e1, e4, e3, e2⟩ hW v ε hv uS' uT' k k' sk sk'
      (GlobalTheory.LocalLatStab.mem_latO_place_iff_actO D S T LS LT hS hT v ε hε k k' hk.2.2 hk'.2.2) f hf fun u hu => ?_
    obtain ⟨a, ha, ha2⟩ := GlobalTheory.FinWeilO.exists_half_of_nonSplit hv
    have h1 : 2 • (a • u) = u := by
      rw [two_nsmul, ← add_smul, ← two_mul, ha2, GlobalTheory.VecInvInert.idem_smul_eq hε hu]
    have h2 := hvac.1 (a • u) (GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ a ha u hu)
    rwa [h1] at h2
end GlobalTheory.VacStabFixed
