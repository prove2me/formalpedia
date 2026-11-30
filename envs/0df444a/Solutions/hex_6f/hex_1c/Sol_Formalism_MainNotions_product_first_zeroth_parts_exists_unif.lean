-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.exists_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:50:07.393146+00:00
-- url     : https://prove2.me/submissions/972014db-76ee-49d4-9e6d-1b441dc79e3a

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_db.hex_18.Thm_Formalism_MainNotions_product_first_zeroth_parts_val_decomp
import Theorems.hex_d0.hex_34.Thm_Formalism_BasicNotions_D7_intW_dvr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (w : D.what₂.places.Pl) (hw : OverT D u w) :
    ∃ ϖ : Ow D w, Irreducible ϖ ∧ ∃ ε : (Ow D w)ˣ,
      (((D.mem u).A.T : ℕ) : Ow D w) = ε * ϖ ^ D.what₂.places.ramIdx w := by
  have := D.intW_dvr w
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Ow D w)
  obtain ⟨x, hx⟩ := D.what₂.places.val_surj w 1
  have hxm : x ∈ Ow D w := by
    show (0 : WithTop ℤ) ≤ D.what₂.places.val w x
    rw [hx]; exact_mod_cast (zero_le_one : (0 : ℤ) ≤ 1)
  have hx0 : (⟨x, hxm⟩ : Ow D w) ≠ 0 := by
    intro h
    have h0 : x = 0 := congrArg Subtype.val h
    rw [h0, AddValuation.map_zero] at hx
    exact WithTop.top_ne_coe hx
  obtain ⟨n, ε, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  have hv := val_decomp w ϖ ε n _ hn
  have hϖ0 : D.what₂.places.val w (ϖ : D.what₂.LL) ≠ ⊤ := by
    intro h
    exact hϖ.ne_zero (Subtype.ext ((AddValuation.top_iff _).mp h))
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hϖ0
  have ha0 : 0 ≤ a := by
    have : (0 : WithTop ℤ) ≤ D.what₂.places.val w (ϖ : D.what₂.LL) := ϖ.2
    rw [← ha] at this; exact_mod_cast this
  have ha1 : a = 1 := by
    have h1 : ((1 : ℤ) : WithTop ℤ) = ((n • a : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_nsmul, ha, ← hv]; exact hx.symm
    have h2 : (1 : ℤ) = n • a := WithTop.coe_injective h1
    rw [nsmul_eq_mul, mul_comm] at h2
    exact Int.eq_one_of_mul_eq_one_right ha0 h2.symm
  have hT0 : (((D.mem u).A.T : ℕ) : Ow D w) ≠ 0 := by
    intro h
    have h0 : (((D.mem u).A.T : ℕ) : D.what₂.LL) = 0 := by
      have := congrArg (Subtype.val) h; simpa using this
    have h1 := D.what₂.places.val_resChar w
    rw [show D.what₂.places.resChar w = (D.mem u).A.T from hw, h0, AddValuation.map_zero] at h1
    exact WithTop.top_ne_coe h1
  obtain ⟨n', ε', hn'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hT0 hϖ
  refine ⟨ϖ, hϖ, ε', ?_⟩
  have hv' := val_decomp w ϖ ε' n' _ hn'
  have h1 := D.what₂.places.val_resChar w
  rw [show D.what₂.places.resChar w = (D.mem u).A.T from hw] at h1
  have h2 : (((D.what₂.places.ramIdx w : ℕ) : ℤ) : WithTop ℤ) = ((n' • (1 : ℤ) : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_nsmul, ← ha1, ha, ← hv', ← h1]; simp
  have h3 : ((D.what₂.places.ramIdx w : ℕ) : ℤ) = n' • (1 : ℤ) := WithTop.coe_injective h2
  have h4 : D.what₂.places.ramIdx w = n' := by simpa using h3
  rw [h4]; exact hn'
end Formalism.MainNotions.product_first_zeroth_parts
