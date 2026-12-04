-- Prove2me | solution 1 for GlobalTheory.InertLoc.span_vacua
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:42:00.632191+00:00
-- url     : https://prove2.me/submissions/ae9f2c40-1b49-4ce0-9e4b-9da8d5617847

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiser
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PiEqOfFinPart
import Theorems.hex_5a.hex_4e.Thm_GlobalTheory_InertLoc_Chart_ext
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_InertLoc_latO_dual
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_FinTranslate_isTheta_heisO_fin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_FinWeilO_XF_coe_mk
import Theorems.hex_58.hex_74.Thm_GlobalTheory_FinWeilO_coe_opF
import Theorems.hex_d6.hex_2d.Thm_GlobalTheory_FinWeilO_coe_smul
import Theorems.hex_9e.hex_c6.Thm_GlobalTheory_FinWeilO_exists_w
import Theorems.hex_b7.hex_fa.Thm_GlobalTheory_FinWeilO_isHeis_opF
import Theorems.hex_17.hex_11.Thm_GlobalTheory_FinWeilO_selfDual_latF
import Theorems.hex_8f.hex_e8.Thm_GlobalTheory_FinWeilO_smooth_theta
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_LatVac_latO_selfDual_approx_sign
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_aa.hex_89.Thm_GlobalTheory_PlaceModel_coe_latFrame
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_SplitScalar_symplOH_add_left
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SplitScalar_symplOH_add_self
import Theorems.hex_57.hex_e7.Thm_GlobalTheory_SplitScalar_symplO_eq_zero
import Theorems.hex_9d.hex_c1.Thm_GlobalTheory_T_completedHomLattice_finitelyGenerated
import Theorems.hex_5b.hex_5c.Thm_GlobalTheory_T_completedHomLattice_multiple_mem_open_level
import Theorems.hex_1c.hex_21.Thm_GlobalTheory_T_span_heisenberg_translates_of_lattice_vacua_eq_top
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.InertLoc
open Formalism.UG (intL IsUnramInv UJ GLint cT cT_mul cT_one)
open GlobalTheory.LatticeStable GlobalTheory.SplitScalar GlobalTheory.SplitHomLattice
variable {D : D7} {P : HeightOneSpectrum (𝓞 D.host.E)} {e : AE D} {σ : LP D P →+* LP D P} {π : AE D →+* LP D P}
variable {S T : HSp D} {βS : GL (Fin S.rank) (LP D P)} {βT : GL (Fin T.rank) (LP D P)} {c : LP D P}
variable {ψ : AddChar (AF D.host.F) ℂ}
open GlobalTheory.FinWeilO GlobalTheory.FinWeil
namespace GlobalTheory.InertLoc
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (he : e * e = e) (hce : cA D e = e)
    (h2 : ∀ u ∈ latO S T (L0c D S) (L0c D T) (fun _ => True), IsHalf e u →
      ∃ u' ∈ latO S T (L0c D S) (L0c D T) (fun _ => True), u' + u' = u) (N : Submodule ℂ (thetaSub ψ S T))
    (hN : ∀ x, IsHalf e x → ∀ s m : thetaSub ψ S T,
      (∀ u ∈ latO S T (L0c D S) (L0c D T) (fun _ => True), IsHalf e u → heisO ψ S T u s = s) →
        (m : WO S T → ℂ) = heisO ψ S T x s → m ∈ N) : N = ⊤ := by
  have hS := GlobalTheory.PlaceModel.isSelfDualC_latFrame S
  have hT := GlobalTheory.PlaceModel.isSelfDualC_latFrame T
  obtain ⟨w, hw⟩ := exists_w D
  have hA := selfDual_latF (GlobalTheory.LatVac.latO_selfDual_approx_sign D ψ S T _ _ hψ hS hT).1
  have hspan := GlobalTheory.T.span_heisenberg_translates_of_lattice_vacua_eq_top (isHeis_opF hψ.1 S T hw) _ hA
    (smooth_theta hψ.1 hS hT hw hA (GlobalTheory.T.completedHomLattice_multiple_mem_open_level D S T _ _ hS hT (GlobalTheory.T.completedHomLattice_finitelyGenerated D S T _ _ hS hT)).1)
  rw [GlobalTheory.PlaceModel.coe_latFrame, GlobalTheory.PlaceModel.coe_latFrame] at hspan
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨x, s, hs, rfl⟩
  have hfix : ∀ u ∈ latO S T (L0c D S) (L0c D T) (fun _ => True), IsHalf e u → heisO ψ S T u s = s := by
    intro u hu hh
    have h3 := congrArg Subtype.val (hs (XF.mk u (latO_fin hu)) hu)
    obtain ⟨u', hu', rfl⟩ := h2 u hu hh
    have h4 := smul_mem_latO D S T _ _ _ _ (finPart_intA w) _ hu'
    rw [coe_opF, phase, XF.coe_mk, smul_add, symplOH_add_left, symplOH_add_self, AddChar.map_neg_eq_inv,
      (latO_dual hψ S T _ (latO_fin h4)).1 h4 _ hu, inv_one, one_smul] at h3
    exact h3
  have h0 : cA D e * (1 - e) = 0 := by rw [hce, mul_sub, mul_one, he, sub_self]
  have hx1 : IsHalf e (e • (x : WO S T)) := by rw [isHalf_iff, smul_smul, he]
  have hx2 : IsHalf (1 - e) ((1 - e) • (x : WO S T)) := by
    rw [isHalf_iff, smul_smul, sub_mul, one_mul, mul_sub, mul_one, he, sub_self, sub_zero]
  have hf1 : (e • (x : WO S T)).map (infPart D) = 0 := (finSub S T).smul_mem e x.fin
  have hf2 : ((1 - e) • (x : WO S T)).map (infPart D) = 0 := (finSub S T).smul_mem (1 - e) x.fin
  let s' : thetaSub ψ S T := ⟨_, GlobalTheory.FinTranslate.isTheta_heisO_fin hψ.1 hf2 s.2⟩
  let m : thetaSub ψ S T := ⟨_, GlobalTheory.FinTranslate.isTheta_heisO_fin hψ.1 hf1 s'.2⟩
  have hm : m ∈ N := hN _ hx1 s' m (fun u hu hh => by
    show heisO ψ S T u (heisO ψ S T _ s) = heisO ψ S T _ s
    rw [heisO_comm, symplO_eq_zero S T h0 hh hx2, AddChar.map_zero_eq_one, one_smul, hfix u hu hh]) rfl
  have h5 : opF hψ.1 S T w x s = phase ψ w x • m := Subtype.ext (by
    rw [coe_opF, Submodule.coe_smul]
    congr 1
    show _ = heisO ψ S T _ (heisO ψ S T _ s)
    rw [← heisO_add_of_orth ψ S T (symplO_eq_zero S T h0 hx1 hx2), ← add_smul, add_sub_cancel, one_smul])
  rw [SetLike.mem_coe, h5]
  exact N.smul_mem _ hm
end GlobalTheory.InertLoc
