-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:42:21.200142+00:00
-- url     : https://prove2.me/submissions/f779bba4-2058-475a-a7c2-242a6206a1bf

import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
import Theorems.hex_4b.hex_73.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_pQ_ne
import Theorems.hex_dc.hex_42.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_smul_psi_gUp
import Theorems.hex_09.hex_a3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_gUp_det
import Theorems.hex_dd.hex_23.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_up_card
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_a9.hex_95.Thm_Formalism_G0_countAboveRangeCodimFormula
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_72.hex_76.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_down_card
import Theorems.hex_73.hex_70.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_mem_colSpan
import Theorems.hex_7a.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_apply
import Theorems.hex_ac.hex_39.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_mem_LatOf
import Theorems.hex_d0.hex_8b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_red_apply
import Theorems.hex_22.hex_02.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_red_eq_zero
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_63.hex_a2.Thm_Formalism_TwoAdicCyclotomicDecomposition_psi_apply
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
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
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


section
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
private theorem psi_injective_of_isUnit_det (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det) :
    Function.Injective (psi (W := W) g) := by
  intro a b hab
  rw [psi_apply, psi_apply] at hab
  have hinj : Function.Injective g.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det g).mpr hg)
  funext c
  exact IsFractionRing.injective W Qq (congrFun (hinj hab) c)
private theorem isEdge_src_le_tgt {k p n' r : ℕ} {e : Edge W Qq k} (h : IsEdge p n' r e) : e.src ≤ e.tgt := by
  unfold IsEdge at h
  exact h.2.2.1
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G
end Formalism.MainNotions.FormalGroupSystem.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
theorem _root_.solution (p n' : ℕ) (h : Res (p : W) F) (hq : Nat.card F = p ^ n') (N g i : ℕ)
    (gA : Matrix (Fin N) (Fin N) Qq) (hgA : IsUnit gA.det) (gB : Matrix (Fin (N + g)) (Fin (N + g)) Qq)
    (hgB : IsUnit gB.det) (x : Matrix (Fin (N + g)) (Fin N) Qq) :
    Nat.card {B1 : Submodule W (Fin (N + g) → Qq) // IsEdge p n' i ⟨B1, colSpan W gB⟩ ∧
        ∀ y ∈ colSpan W gA, x.mulVec y ∈ B1} =
      ∑ l ∈ Finset.range (i + 1), (p ^ n') ^ ((i - l) * (g - l)) * Formalism.G0.gaussBinom (p ^ n') g l *
        Nat.card {A1 : Submodule W (Fin N → Qq) // IsEdge p n' (i - l) ⟨colSpan W gA, A1⟩ ∧
          ∀ y ∈ A1, x.mulVec y ∈ colSpan W gB} := by
  classical
  have hp0 : (p : Qq) ≠ 0 := pQ_ne h
  haveI hFfin : Finite F := by
    apply Nat.finite_of_card_ne_zero
    rw [hq]
    refine pow_ne_zero _ ?_
    rintro rfl
    exact h.ne Nat.cast_zero
  have hq1 : 2 ≤ p ^ n' := by
    rw [← hq]
    exact Finite.one_lt_card
  letI : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ n' := by rw [← Nat.card_eq_fintype_card, hq]
  by_cases hx : ∀ y ∈ colSpan W gA, x.mulVec y ∈ colSpan W gB
  swap
  · push_neg at hx
    obtain ⟨y0, hy0, hxy0⟩ := hx
    have hL : Nat.card {B1 : Submodule W (Fin (N + g) → Qq) // IsEdge p n' i ⟨B1, colSpan W gB⟩ ∧
        ∀ y ∈ colSpan W gA, x.mulVec y ∈ B1} = 0 :=
      Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨B1, hE, hB1⟩ => hxy0 (isEdge_src_le_tgt hE (hB1 y0 hy0))⟩)
    rw [hL]
    symm
    apply Finset.sum_eq_zero
    intro l _
    rw [Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨A1, hE, hA1⟩ => hxy0 (hA1 _ (isEdge_src_le_tgt hE hy0))⟩), mul_zero]
  have injB := psi_injective_of_isUnit_det (W := W) gB hgB
  have memA : ∀ w, psi gA w ∈ colSpan W gA := fun w => (mem_colSpan (W := W) gA _).2 ⟨w, psi_apply gA w⟩
  have hex : ∀ w : Fin N → W, ∃ v : Fin (N + g) → W, psi gB v = x.mulVec (psi gA w) := by
    intro w
    obtain ⟨v, hv⟩ := (mem_colSpan (W := W) gB _).1 (hx _ (memA w))
    exact ⟨v, by rw [hv, psi_apply]⟩
  choose T hT using hex
  let Tl : (Fin N → W) →ₗ[W] (Fin (N + g) → W) :=
    { toFun := T
      map_add' := fun a b => injB (by rw [map_add, hT, hT, hT, map_add, Matrix.mulVec_add])
      map_smul' := fun c a => injB (by
        rw [RingHom.id_apply, map_smul, hT, hT, map_smul, Matrix.mulVec_smul]) }
  let Mf : Matrix (Fin (N + g)) (Fin N) F :=
    Matrix.of fun r c => algebraMap W F (T (fun j => if c = j then 1 else 0) r)
  let f : (Fin N → F) →ₗ[F] (Fin (N + g) → F) := Matrix.mulVecLin Mf
  have key : ∀ w, red F (N + g) (Tl w) = f (red F N w) := by
    intro w
    funext r
    rw [LinearMap.pi_apply_eq_sum_univ Tl w]
    simp only [red_apply, f, Mf, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have redSurj : ∀ (m : ℕ) (u : Fin m → F), ∃ w : Fin m → W, red F m w = u := by
    intro m u
    choose w hw using fun c => h.surj (u c)
    exact ⟨w, funext fun c => by rw [red_apply, hw]⟩
  have hL : ∀ w : Fin N → W, x.mulVec (psi (gUp p gA) w) ∈ colSpan W gB ↔ f (red F N w) = 0 := by
    intro w
    have e1 : (p : W) • x.mulVec (psi (gUp p gA) w) = psi gB (T w) := by
      rw [hT, ← smul_psi_gUp h gA w, Matrix.mulVec_smul]
    rw [← key]
    show _ ↔ red F (N + g) (T w) = 0
    rw [red_eq_zero h]
    constructor
    · intro hm
      obtain ⟨v, hv⟩ := (mem_colSpan (W := W) gB _).1 hm
      refine ⟨v, injB ?_⟩
      rw [map_smul, ← e1, hv, psi_apply]
    · rintro ⟨v, hv⟩
      refine (mem_colSpan (W := W) gB _).2 ⟨v, ?_⟩
      rw [← psi_apply]
      rw [hv, map_smul, ← algebraMap_smul Qq (p : W) (x.mulVec _), ← algebraMap_smul Qq (p : W),
        map_natCast] at e1
      exact smul_right_injective (Fin (N + g) → Qq) hp0 e1
  have hPd : ∀ U : Submodule F (Fin (N + g) → F),
      (∀ y ∈ colSpan W gA, x.mulVec y ∈ LatOf (W := W) gB U) ↔ LinearMap.range f ≤ U := by
    intro U
    constructor
    · intro H v hv
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hv
      obtain ⟨w, rfl⟩ := redSurj N u
      have hm := H _ (memA w)
      rw [← hT, psi_mem_LatOf gB hgB U] at hm
      change red F (N + g) (Tl w) ∈ U at hm
      rwa [key] at hm
    · intro H y hy
      obtain ⟨w, rfl⟩ := (mem_colSpan (W := W) gA y).1 hy
      rw [← psi_apply, ← hT, psi_mem_LatOf gB hgB U]
      change red F (N + g) (Tl w) ∈ U
      rw [key]
      exact H (LinearMap.mem_range_self f _)
  have hPu : ∀ U : Submodule F (Fin N → F),
      (∀ y ∈ LatOf (W := W) (gUp p gA) U, x.mulVec y ∈ colSpan W gB) ↔ U ≤ LinearMap.ker f := by
    intro U
    constructor
    · intro H u hu
      obtain ⟨w, rfl⟩ := redSurj N u
      exact LinearMap.mem_ker.2 ((hL w).1 (H _ ((psi_mem_LatOf (gUp p gA) (gUp_det h gA hgA) U w).2 hu)))
    · intro H y hy
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      exact (hL w).2 (LinearMap.mem_ker.1 (H hw))
  have hdown : Nat.card {B1 : Submodule W (Fin (N + g) → Qq) // IsEdge p n' i ⟨B1, colSpan W gB⟩ ∧
        ∀ y ∈ colSpan W gA, x.mulVec y ∈ B1} =
      Nat.card {U : Submodule F (Fin (N + g) → F) // LinearMap.range f ≤ U ∧ Module.finrank F U + i = N + g} :=
    down_card p n' i h hq hq1 gB hgB (fun B1 => ∀ y ∈ colSpan W gA, x.mulVec y ∈ B1)
      (fun U => LinearMap.range f ≤ U) hPd
  have hup : ∀ l, Nat.card {A1 : Submodule W (Fin N → Qq) // IsEdge p n' (i - l) ⟨colSpan W gA, A1⟩ ∧
      ∀ y ∈ A1, x.mulVec y ∈ colSpan W gB} = Formalism.G0.countBelow (LinearMap.ker f) (i - l) :=
    fun l => up_card p n' (i - l) h hq hq1 gA hgA (fun A1 => ∀ y ∈ A1, x.mulVec y ∈ colSpan W gB)
      (fun U => U ≤ LinearMap.ker f) hPu
  rw [hdown]
  simp only [hup]
  have hT2 := Formalism.G0.countAboveRangeCodimFormula f N g i (Module.finrank_fin_fun F) (Module.finrank_fin_fun F)
  rw [hcardF] at hT2
  exact_mod_cast hT2
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
