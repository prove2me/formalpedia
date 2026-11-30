-- Prove2me | solution 1 for GlobalTheory.HilbTensorRep.commutant_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:07:57.775704+00:00
-- url     : https://prove2.me/submissions/02c2b82f-98be-4b08-8b86-25fbae497117

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar
import Theorems.hex_1b.hex_cf.Thm_GlobalTheory_HilbTensorRep_ext_vec
import Theorems.hex_4a.hex_e0.Thm_GlobalTheory_HilbTensorRep_ext_op
import Theorems.hex_48.hex_b3.Thm_GlobalTheory_HilbTensorRep_exists_continuousLinearMap_tens_update
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_HilbTensorRep_exists_unit
import Theorems.hex_d4.hex_6e.Thm_GlobalTheory_HilbTensorRep_inner_inv_loc
import Theorems.hex_43.hex_f8.Thm_GlobalTheory_HilbTensorRep_inner_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cf.hex_30.Thm_GlobalTheory_hilbert_schur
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbTensorRep
variable {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  {tens : (∀ i, H i) → Hs}
variable [DecidableEq ι]
variable {G : ι → Type} [∀ i, Group (G i)] {π : ∀ i, G i →* (H i →L[ℂ] H i)}
  {σs : (∀ i, G i) → (Hs →L[ℂ] Hs)}
namespace GlobalTheory.HilbTensorRep
theorem _root_.solution [∀ i, CompleteSpace (H i)] [CompleteSpace Hs]
    (hi : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Set.range tens) : Set Hs))
    (hs : ∀ g x, σs g (tens x) = tens fun i => π i (g i) (x i))
    (hn : ∀ i g a, ‖π i g a‖ = ‖a‖)
    (hirr : ∀ i, ∀ S : Submodule ℂ (H i), IsClosed (S : Set (H i)) →
      (∀ g, ∀ v ∈ S, π i g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (T : Hs →L[ℂ] Hs) (hT : ∀ g u, σs g (T u) = T (σs g u)) :
    ∃ c : ℂ, T = c • (1 : Hs →L[ℂ] Hs) := by
  choose e he using fun v => exists_unit (H := H) v
  have hposition : ∀ (v : ι) (g : ∀ i, G i), (∀ i, i ≠ v → g i = 1) → ∀ (z : ∀ i, H i) (a : H v),
      σs g (tens (Function.update z v a)) = tens (Function.update z v (π v (g v) a)) := by
    intro v g hg z a
    rw [hs]
    congr 1
    funext i
    by_cases hiv : i = v
    · subst hiv
      simp only [Function.update_self]
    · rw [Function.update_of_ne hiv, Function.update_of_ne hiv, hg i hiv, map_one,
        one_apply_eq_self]
  have key : ∀ (v : ι) (y x : ∀ i, H i) (a b : H v),
      ⟪tens (Function.update y v b), T (tens (Function.update x v a))⟫_ℂ
        = ⟪b, a⟫_ℂ * ⟪tens (Function.update y v (e v)), T (tens (Function.update x v (e v)))⟫_ℂ := by
    intro v y x a b
    obtain ⟨Lx, hLx⟩ := exists_continuousLinearMap_tens_update hi hd v x
    obtain ⟨Ly, hLy⟩ := exists_continuousLinearMap_tens_update hi hd v y
    obtain ⟨K, hK⟩ : ∃ K : H v →L[ℂ] H v, K = (ContinuousLinearMap.adjoint Ly).comp (T.comp Lx) :=
      ⟨_, rfl⟩
    have hKin : ∀ a b, ⟪b, K a⟫_ℂ
        = ⟪tens (Function.update y v b), T (tens (Function.update x v a))⟫_ℂ := by
      intro a b
      rw [hK, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, hLy, hLx]
    have hcomm : ∀ h : G v, π v h * K = K * π v h := by
      intro h
      refine ContinuousLinearMap.ext fun a => ext_inner_left ℂ fun b => ?_
      have hg1 : ∀ i, i ≠ v → (Pi.mulSingle v h : ∀ i, G i) i = 1 := fun i hiv =>
        Pi.mulSingle_eq_of_ne hiv h
      have hg2 : ∀ i, i ≠ v → (Pi.mulSingle v h : ∀ i, G i)⁻¹ i = 1 := fun i hiv => by
        rw [Pi.inv_apply, Pi.mulSingle_eq_of_ne hiv h, inv_one]
      have e1 := hposition v _ hg1 x a
      have e2 := hposition v _ hg2 y b
      rw [Pi.mulSingle_eq_same] at e1
      rw [Pi.inv_apply, Pi.mulSingle_eq_same] at e2
      rw [mul_apply_eq_comp, mul_apply_eq_comp]
      have l1 : ⟪b, π v h (K a)⟫_ℂ = ⟪π v h⁻¹ b, K a⟫_ℂ := by
        simpa only [inv_inv] using inner_inv_loc hn v h⁻¹ (K a) b
      have l2 : ⟪tens (Function.update y v b),
            σs (Pi.mulSingle v h) (T (tens (Function.update x v a)))⟫_ℂ
          = ⟪σs (Pi.mulSingle v h)⁻¹ (tens (Function.update y v b)),
            T (tens (Function.update x v a))⟫_ℂ := by
        simpa only [inv_inv] using inner_inv hi hd hs hn (Pi.mulSingle v h)⁻¹
          (T (tens (Function.update x v a))) (tens (Function.update y v b))
      rw [l1, hKin, hKin, ← e2, ← e1, ← hT, l2]
    obtain ⟨c, hc⟩ := GlobalTheory.hilbert_schur (H v) (G v) (π v) (hn v) (hirr v) K hcomm
    rw [← hKin, ← hKin, hc]
    simp only [smul_apply, one_apply_eq_self, inner_smul_right]
    linear_combination c * he v a b
  have hF : ∀ (s : Finset ι) (y x : ∀ i, H i), (∀ i, i ∉ s → y i = e i ∧ x i = e i) →
      ⟪tens y, T (tens x)⟫_ℂ = (∏ i ∈ s, ⟪y i, x i⟫_ℂ) * ⟪tens e, T (tens e)⟫_ℂ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y x hyx
      have hy : y = e := funext fun i => (hyx i (Finset.notMem_empty i)).1
      have hx : x = e := funext fun i => (hyx i (Finset.notMem_empty i)).2
      rw [hy, hx, Finset.prod_empty, one_mul]
    | insert j s hj ih =>
      intro y x hyx
      have h1 := key j y x (x j) (y j)
      rw [Function.update_eq_self, Function.update_eq_self] at h1
      rw [h1, ih (Function.update y j (e j)) (Function.update x j (e j)), Finset.prod_insert hj,
        mul_assoc]
      · congr 2
        refine Finset.prod_congr rfl fun i his => ?_
        have hij : i ≠ j := fun hij => hj (hij ▸ his)
        rw [Function.update_of_ne hij, Function.update_of_ne hij]
      · intro i his
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, and_self]
        · rw [Function.update_of_ne hij, Function.update_of_ne hij]
          exact hyx i (fun hmem => (Finset.mem_insert.mp hmem).elim hij his)
  refine ⟨⟪tens e, T (tens e)⟫_ℂ, ext_op hd fun x => ext_vec hd fun y => ?_⟩
  rw [hF Finset.univ y x (fun i hi' => absurd (Finset.mem_univ i) hi'),
    smul_apply, one_apply_eq_self, inner_smul_right, hi, mul_comm]
end GlobalTheory.HilbTensorRep
