-- Prove2me | solution 1 for GlobalTheory.TwistDet.sIdx_le_of_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:35.541173+00:00
-- url     : https://prove2.me/submissions/3ec1c9d7-d84b-49b6-beea-336438ec155f

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DvdTraceOfBalancedTensor
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Theorems.hex_30.hex_5a.Thm_GlobalTheory_TwistDet_sIdx_span_of_smul_eq
import Theorems.hex_d8.hex_ee.Thm_GlobalTheory_TwistDet_baseChange_span_range
import Theorems.hex_32.hex_87.Thm_GlobalTheory_TwistDet_linearIndependent_one_tmul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_54.hex_10.Thm_GlobalTheory_sIdx_add_and_mono
import Theorems.hex_aa.hex_f8.Thm_GlobalTheory_sIdx_baseChange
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
open Formalism.MainNotions.IntegralHeckeForms Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
namespace GlobalTheory.TwistDet
theorem _root_.solution {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O']
    [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [IsLocalHom (algebraMap O O')]
    (hinj : Function.Injective (algebraMap O O')) {W : Type} [AddCommGroup W] [Module O W] (l : ℕ) {n : ℕ}
    {bs th : Fin n → W} {x : O} {m₀ : Matrix (Fin n) (Fin n) O} {m : Matrix (Fin n) (Fin n) O'}
    {w : Fin n → O' ⊗[O] W} {V : Submodule O W} {T : Submodule O' (O' ⊗[O] W)} (hx : x ≠ 0)
    (hbs : LinearIndependent O bs) (hV : IsLatIn (Submodule.span O (Set.range bs)) V) (hth : ∀ a, th a ∈ V)
    (hm₀ : ∀ a, x • th a = ∑ c, m₀ c a • bs c) (hd₀ : m₀.det ≠ 0)
    (hm : ∀ a, algebraMap O O' x • w a = ∑ c, m c a • (1 : O') ⊗ₜ[O] bs c) (hd : m.det ≠ 0)
    (hT : IsLatIn T (V.baseChange O')) (hw : ∀ a, w a ∈ T) :
    sIdx l ((Submodule.span O (Set.range bs)).baseChange O') T ≤
      sIdx l (Submodule.span O (Set.range bs)) (Submodule.span O (Set.range th)) +
        (nval O' l m.det - nval O l m₀.det) := by
  have hx' : algebraMap O O' x ≠ 0 := (map_ne_zero_iff _ hinj).2 hx
  have hbs' := linearIndependent_one_tmul hinj hbs
  have hV' := (GlobalTheory.sIdx_baseChange O O' hinj W l V _ _ hV hV).1
  have hV'' := hV'
  rw [baseChange_span_range] at hV''
  obtain ⟨-, e1⟩ := sIdx_span_of_smul_eq l hx hbs hV hth hm₀ hd₀
  obtain ⟨hL, e2⟩ := sIdx_span_of_smul_eq l hx' hbs' hV'' (fun a => hT.2.1 (hw a)) hm hd
  have e3 := (GlobalTheory.sIdx_add_and_mono O' _ l _ _ _ _ hV'' hT hL).2
    (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hw a))
  have hxd : (x • (1 : Matrix (Fin n) (Fin n) O)).det = x ^ n := by simp
  have hbV : ∀ a, bs a ∈ V := fun a => hV.2.1 (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨hL2, e4⟩ := sIdx_span_of_smul_eq l (w := fun a => x • bs a) (m := x • 1) one_ne_zero hbs hV
    (fun a => V.smul_mem _ (hbV a)) (fun a => by simp [Matrix.one_apply]) (by rw [hxd]; exact pow_ne_zero _ hx)
  have hxd' : (algebraMap O O' x • (1 : Matrix (Fin n) (Fin n) O')).det = algebraMap O O' x ^ n := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have e5 := (GlobalTheory.sIdx_baseChange O O' hinj W l V _ _ hV hL2).2
  rw [baseChange_span_range, baseChange_span_range] at e5
  obtain ⟨-, e6⟩ := sIdx_span_of_smul_eq l (w := fun a => (1 : O') ⊗ₜ[O] (x • bs a)) (m := algebraMap O O' x • 1)
    one_ne_zero hbs' hV'' (fun a => Submodule.tmul_mem_baseChange_of_mem _ (V.smul_mem _ (hbV a)))
    (fun a => by
      rw [one_smul, TensorProduct.tmul_smul, ← algebraMap_smul O' x, Finset.sum_eq_single a]
      · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      · intro c _ hc
        simp only [Matrix.smul_apply, Matrix.one_apply_ne hc, smul_zero, zero_smul]
      · simp)
    (by rw [hxd']; exact pow_ne_zero _ hx')
  have n1 : nval O l (1 ^ n) = 0 := by simp [nval]
  have n2 : nval O' l (1 ^ n) = 0 := by simp [nval]
  rw [hxd, n1] at e4
  rw [hxd', n2] at e6
  rw [baseChange_span_range]
  linarith
end GlobalTheory.TwistDet
