-- Prove2me | solution 1 for GlobalTheory.UPel.Sm.KSCount.ksDim_of_eigen_reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:36:26.461488+00:00
-- url     : https://prove2.me/submissions/a65a29df-72d0-4b4a-8580-ed4a807602a5

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_8e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMapEqOfKerEq
import Definitions.hex_77.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerSkewDimSemisimpleTwoRoots
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_49.hex_2a.Thm_GlobalTheory_IsSymplecticBasis_mem_orthogonal_iff
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_c7.hex_ad.Thm_GlobalTheory_UPel_Sm_KSCount_finrank_map_add_ker
import Theorems.hex_6a.hex_e0.Thm_GlobalTheory_UPel_Sm_KSCount_ksDim_finrank
import Theorems.hex_4f.hex_f4.Thm_GlobalTheory_UPel_Sm_Model_KSDim_unique
import Theorems.hex_07.hex_6a.Thm_GlobalTheory_UPel_Sm_Model_cls_eq_iff
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open Module GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model GlobalTheory.UPel.Sm.KSCount
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.KSCount
namespace GlobalTheory.UPel.Sm.KSCount
theorem _root_.solution : ∀ (k : Type) (H : Type 1) (O : Type) [Field k] [AddCommGroup H] [Module k H] [FiniteDimensional k H] [Ring O] (ρ : O →+* Module.End k H) (st : O → O) (φ : LinearMap.BilinForm k H) (Fil Z : Submodule k H) (w : O) (r r' : k) (d : ℕ), Function.Surjective st → (∀ b x y, φ (ρ b x) y = φ x (ρ (st b) y)) → (∀ x y, φ x y = -φ y x) → (∀ x, (∀ y, φ x y = 0) → x = 0) → (∀ x ∈ Fil, ∀ y ∈ Fil, φ x y = 0) → 2 * Module.finrank k Fil = Module.finrank k H → (∀ a, ∀ x ∈ Fil, ρ a x ∈ Fil) → (∀ a, ρ w * ρ a = ρ a * ρ w) → (ρ w - r • 1) * (ρ w - r' • 1) = 0 → r ≠ r' → (∀ x y, φ (ρ w x) y = φ x ((r + r') • y - ρ w y)) → Z ≤ LinearMap.range (ρ w - r' • 1) → KSDim ρ 0 (Fil ⊔ LinearMap.range (ρ w - r • 1)) Z d → KSDim ρ φ Fil Z d := by
  intro k H O _ _ _ _ _ ρ st φ Fil Z w r r' d hst hadj hskew hnd hiso hdim hstab hcomm hA hr hφw hZ hd
  set A := ρ w with hAdef
  have hA2 : ∀ x, A (A x) = (r + r') • A x - (r * r') • x := by
    intro x
    have h := LinearMap.congr_fun hA x
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, LinearMap.zero_apply] at h
    linear_combination (norm := module) h
  have hrr : r - r' ≠ 0 := sub_ne_zero.2 hr
  set c := (r - r')⁻¹ with hc
  have hc1 : c * (r - r') = 1 := inv_mul_cancel₀ hrr
  let P : Module.End k H := c • (A - r' • 1)
  have hPx : ∀ x, P x = c • (A x - r' • x) := fun x => by simp [P]
  have hPA : ∀ x, A (P x) = r • P x := by
    intro x; rw [hPx, map_smul, map_sub, map_smul, hA2]
    linear_combination (norm := module) (0:k) • x
  have hPfix : ∀ x, A x = r • x → P x = x := by
    intro x hx; rw [hPx, hx]
    linear_combination (norm := module) hc1 • x
  have hPkill : ∀ x, A x = r' • x → P x = 0 := by
    intro x hx; rw [hPx, hx]; simp
  have hQA : ∀ x, A (x - P x) = r' • (x - P x) := by
    intro x; rw [map_sub, hPA]
    have : A x - r' • x = (r - r') • P x := by rw [hPx, smul_smul, mul_comm, hc1, one_smul]
    linear_combination (norm := module) this
  have hPP : ∀ x, P (P x) = P x := fun x => hPfix _ (hPA x)
  have hPQ : ∀ x, P (x - P x) = 0 := fun x => hPkill _ (hQA x)

  have hAρ : ∀ a x, A (ρ a x) = ρ a (A x) := fun a x => LinearMap.congr_fun (hcomm a) x
  have hPρ : ∀ a x, P (ρ a x) = ρ a (P x) := by
    intro a x; rw [hPx, hPx, hAρ, map_smul, map_sub, map_smul]
  have hPFil : ∀ x ∈ Fil, P x ∈ Fil := fun x hx => by
    rw [hPx]; exact Fil.smul_mem _ (Fil.sub_mem (hstab w x hx) (Fil.smul_mem _ hx))
  have hQFil : ∀ x ∈ Fil, x - P x ∈ Fil := fun x hx => Fil.sub_mem hx (hPFil x hx)
  have hφeig : ∀ (s t : k), s ≠ t → s + t = r + r' → ∀ u v, A u = s • u → A v = s • v → φ u v = 0 := by
    intro s t hst' hsum u v hu hv
    have h := hφw u v
    rw [hu, hv] at h
    simp only [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, smul_eq_mul] at h
    have h2 : (s - t) * φ u v = 0 := by linear_combination h - (φ u v) * hsum
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hst')
  have hφPP : ∀ x y, φ (P x) (P y) = 0 := fun x y => hφeig r r' hr rfl _ _ (hPA x) (hPA y)
  have hφQQ : ∀ x y, φ (x - P x) (y - P y) = 0 := fun x y =>
    hφeig r' r (Ne.symm hr) (add_comm _ _) _ _ (hQA x) (hQA y)
  have hφdec : ∀ a b, φ a b = φ (P a) (b - P b) + φ (a - P a) (P b) := by
    intro a b
    have e : φ a b = φ (P a + (a - P a)) (P b + (b - P b)) := by simp
    rw [e]
    simp only [map_add, LinearMap.add_apply, hφPP, hφQQ]
    ring
  have hnd' : φ.Nondegenerate := ⟨hnd, fun y h => hnd y (fun x => by rw [hskew, h x, neg_zero])⟩
  have hperp : ∀ v, (∀ y ∈ Fil, φ v y = 0) → v ∈ Fil := by
    have hle : Fil ≤ φ.orthogonal Fil := by
      intro x hx
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      exact hiso y hy x hx
    have hdim2 := LinearMap.BilinForm.finrank_orthogonal hnd' Fil
    have heq : Fil = φ.orthogonal Fil := Submodule.eq_of_le_of_finrank_le hle (by omega)
    intro v hv
    rw [heq, LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    change φ y v = 0
    rw [hskew, hv y hy, neg_zero]

  have hAP : ∀ v, A v - r' • v = (r - r') • P v := fun v => by
    rw [hPx, smul_smul, mul_comm, hc1, one_smul]
  have hPAc : ∀ x, P (A x) = A (P x) := fun x => by rw [hPx, hPx, map_smul, map_sub, map_smul]
  set G := Fil ⊔ LinearMap.range (A - r • 1) with hG
  have hrangeP : ∀ y ∈ LinearMap.range (A - r • 1), P y = 0 := by
    rintro _ ⟨z, rfl⟩
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hPAc, hPA, sub_self]
  have hFilG : Fil ≤ G := le_sup_left
  have hmemG : ∀ x ∈ G, P x ∈ Fil := by
    intro x hx
    obtain ⟨f, hf, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, hrangeP y hy, add_zero]
    exact hPFil f hf
  have hQG : ∀ x, x - P x ∈ G := by
    intro x
    apply Submodule.mem_sup_right
    refine ⟨(-c) • x, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul]
    have h := hAP x
    linear_combination (norm := module) (-c) • h - hc1 • P x + hc1 • x
  have hZP : ∀ z ∈ Z, P z = z := by
    intro z hz
    obtain ⟨y, rfl⟩ := hZ hz
    apply hPfix
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hA2]
    module
  have hwQ : ∀ (F : Submodule k H) v, r • v - A v ∈ F → v - P v ∈ F := by
    intro F v hv
    have e : v - P v = c • (r • v - A v) := by
      have h := hAP v
      linear_combination (norm := module) c • h - hc1 • v + hc1 • P v
    rw [e]; exact F.smul_mem _ hv
  have hwP : ∀ (F : Submodule k H) v, r' • v - A v ∈ F → P v ∈ F := by
    intro F v hv
    have e : P v = (-c) • (r' • v - A v) := by
      have h := hAP v
      linear_combination (norm := module) (-c) • h - hc1 • P v
    rw [e]; exact F.smul_mem _ hv
  have L1 : ∀ v y, φ (P v) y = φ (P v) (y - P y) := fun v y => by
    rw [hφdec (P v) y]; simp [hPP]
  have L2 : ∀ v y, φ (v - P v) y = φ v (P y) := fun v y => by
    rw [hφdec (v - P v) y, hφdec v (P y)]; simp [hPP, hPQ]
  have L3 : ∀ x v, φ x (P v) = φ (x - P x) (P v) := fun x v => by
    rw [hφdec x (P v)]; simp [hPP]
  have L4 : ∀ x v, φ x (v - P v) = φ (P x) v := fun x v => by
    rw [hφdec x (v - P v), hφdec (P x) v]; simp [hPP, hPQ]
  have hQcrit : ∀ v, (∀ y ∈ Fil, φ v (P y) = 0) → v - P v ∈ Fil := by
    intro v hv
    apply hperp
    intro y hy
    rw [L2]; exact hv y hy

  let conj : (H →ₗ[k] H) →ₗ[k] (H →ₗ[k] H) :=
    { toFun := fun g => P ∘ₗ g ∘ₗ P
      map_add' := fun f g => by ext; simp
      map_smul' := fun a f => by ext; simp }
  have hconj : ∀ g x, conj g x = P (g (P x)) := fun _ _ => rfl
  have hi : ∀ g, IsKS ρ φ Fil Z g → IsKS ρ 0 G Z (conj g) := by
    intro g hg
    refine ⟨fun a x hx => ?_, fun x hx => ?_, fun x _ y _ => by simp⟩
    · rw [hconj, hconj, hPρ a x, ← hPρ a (g (P x)), ← map_sub]
      exact hFilG (hPFil _ (hg.1 a _ (hmemG x hx)))
    · rw [hconj, hZP x hx]; exact hFilG (hPFil _ (hg.2.1 x hx))
  have hker : ∀ g, IsKS ρ φ Fil Z g → ((∀ x ∈ Fil, g x ∈ Fil) ↔ (∀ x ∈ G, conj g x ∈ G)) := by
    intro g hg
    constructor
    · intro h x hx
      rw [hconj]; exact hFilG (hPFil _ (h _ (hmemG x hx)))
    · intro h
      have hPpart : ∀ u ∈ Fil, P (g (P u)) ∈ Fil := by
        intro u hu
        have := hmemG _ (h (P u) (hFilG (hPFil u hu)))
        rwa [hconj, hPP, hPP] at this
      have hgP : ∀ u ∈ Fil, g (P u) ∈ Fil := by
        intro u hu
        have hq : g (P u) - P (g (P u)) ∈ Fil := by
          apply hwQ
          have := hg.1 w (P u) (hPFil u hu)
          rwa [← hAdef, hPA, map_smul] at this
        have := Fil.add_mem hq (hPpart u hu)
        rwa [sub_add_cancel] at this
      intro x hx
      have hu : x - P x ∈ Fil := hQFil x hx
      have hp : P (g (x - P x)) ∈ Fil := by
        apply hwP
        have := hg.1 w (x - P x) hu
        rwa [← hAdef, hQA, map_smul] at this
      have hq : g (x - P x) - P (g (x - P x)) ∈ Fil := by
        apply hQcrit
        intro y hy
        have h1 := hg.2.2 (x - P x) hu (P y) (hPFil y hy)
        have h2 := hiso (x - P x) hu _ (hgP y hy)
        linear_combination h1 - h2
      have e : g x = g (P x) + (P (g (x - P x)) + (g (x - P x) - P (g (x - P x)))) := by
        rw [add_sub_cancel, ← map_add, add_sub_cancel]
      rw [e]
      exact Fil.add_mem (hgP x hx) (Fil.add_mem hp hq)

  have hiii : ∀ f', IsKS ρ 0 G Z f' → ∃ g, IsKS ρ φ Fil Z g ∧ ∀ x ∈ G, conj g x - f' x ∈ G := by
    intro f' hf'
    have hinj : Function.Injective φ.flip := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      apply hnd v
      intro u
      rw [hskew]
      have : φ u v = 0 := LinearMap.congr_fun hv u
      rw [this, neg_zero]
    have hsurj : Function.Surjective φ.flip :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq).symm).1 hinj
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective φ.flip (LinearMap.range_eq_top.2 hsurj)
    let L : H →ₗ[k] H := P ∘ₗ f' ∘ₗ P
    let T : H →ₗ[k] H := s ∘ₗ (-(L.dualMap ∘ₗ φ.flip))
    have hT : ∀ u v, φ u (T v) = -φ (P (f' (P u))) v := by
      intro u v
      have := LinearMap.congr_fun (LinearMap.congr_fun hs (-(L.dualMap ∘ₗ φ.flip) v)) u
      simpa [T, L] using this
    let g : H →ₗ[k] H := L + (1 - P) ∘ₗ T ∘ₗ (1 - P)
    have hg : ∀ x, g x = P (f' (P x)) + (T (x - P x) - P (T (x - P x))) := fun x => by
      simp [g, L]
    have hT0 : T 0 = 0 := map_zero T
    refine ⟨g, ⟨fun a x hx => ?_, fun z hz => ?_, fun x _ y _ => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨q, hq⟩ : ∃ q, q = x - P x := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = T (ρ a q) - ρ a (T q) := ⟨_, rfl⟩
      have hqF : q ∈ Fil := hq ▸ hQFil x hx
      have eq : g (ρ a x) - ρ a (g x) = P (f' (ρ a (P x)) - ρ a (f' (P x))) + (e - P e) := by
        have hq' : ρ a x - P (ρ a x) = ρ a q := by rw [hq, hPρ, ← map_sub]
        rw [hg, hg, hq', he, ← hq]
        simp only [hPρ, map_sub, map_add]
        abel
      rw [eq]
      refine Fil.add_mem (hmemG _ (hf'.1 a _ (hFilG (hPFil x hx)))) (hQcrit e fun y hy => ?_)
      set u := P y with hu
      set t := T q with ht
      have hm : P (f' (ρ (st a) u)) - ρ (st a) (P (f' u)) ∈ Fil := by
        rw [← hPρ (st a) (f' u), ← map_sub]; exact hmemG _ (hf'.1 (st a) u (hFilG (hPFil y hy)))
      have h4 := hiso _ hm q hqF
      rw [LinearMap.map_sub₂] at h4
      have F2 : φ u (T (ρ a q)) = -φ (P (f' u)) (ρ a q) := by rw [hT, hu, hPP]
      have F5 : φ (ρ (st a) u) t = -φ (P (f' (ρ (st a) u))) q := by rw [ht, hT, hu, hPρ, hPP]
      have F3 := hadj a t u
      have F7 := hadj a q (P (f' u))
      have S1 := hskew (T (ρ a q)) u
      have S2 := hskew t (ρ (st a) u)
      have S3 := hskew (P (f' u)) (ρ a q)
      have S4 := hskew q (ρ (st a) (P (f' u)))
      rw [he, LinearMap.map_sub₂]
      linear_combination S1 - F2 + S3 - F7 - S4 - F3 - S2 + F5 - h4
    · rw [hg, hZP z hz, sub_self, hT0, map_zero, sub_zero, add_zero]
      exact hmemG _ (hf'.2.1 z hz)
    · have ex : φ (g x) y = φ (P (f' (P x))) y + φ (T (x - P x) - P (T (x - P x))) y := by
        rw [hg, map_add, LinearMap.add_apply]
      have ey : φ x (g y) = φ x (P (f' (P y))) + φ x (T (y - P y) - P (T (y - P y))) := by
        rw [hg, map_add]
      have K1 := L1 (f' (P x)) y
      have K2 := L2 (T (x - P x)) y
      have K3 := L3 x (f' (P y))
      have K4 := L4 x (T (y - P y))
      have K5 := hT (P x) (y - P y)
      have K6 := hT (P y) (x - P x)
      rw [hPP] at K5 K6
      have K7 := hskew (T (x - P x)) (P y)
      have K8 := hskew (x - P x) (P (f' (P y)))
      linear_combination ex + ey + K1 + K2 + K3 + K4 + K5 + K7 - K6 + K8
    · rw [hconj, hg, hPP, sub_self, hT0, map_zero, sub_zero, add_zero, hPP]
      have hu : x - P x ∈ G := hQG x
      have hp : P (f' (x - P x)) ∈ G := hwP G _ (by
        have := hf'.1 w (x - P x) hu
        rwa [← hAdef, hQA, map_smul] at this)
      have hq1 := hQG (f' (x - P x))
      have hq2 := hQG (f' (P x))
      have e1 : f' x = f' (P x) + f' (x - P x) := by rw [← map_add, add_sub_cancel]
      have e : P (f' (P x)) - f' x = -(f' (P x) - P (f' (P x))) -
          (P (f' (x - P x)) + (f' (x - P x) - P (f' (x - P x)))) := by rw [e1]; abel
      rw [e]
      exact G.sub_mem (G.neg_mem hq2) (G.add_mem hp hq1)

  set p := ksSub ρ φ Fil Z with hp
  have hmap : p.map (cls G ∘ₗ conj) = (ksSub ρ 0 G Z).map (cls G) := by
    ext m
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨conj g, hi g hg, rfl⟩
    · rintro ⟨f', hf', rfl⟩
      obtain ⟨g, hg, hgf⟩ := hiii f' hf'
      exact ⟨g, hg, (cls_eq_iff (Fil := G) _ _).2 hgf⟩
  have hkerEq : LinearMap.ker (cls Fil ∘ₗ p.subtype) = LinearMap.ker ((cls G ∘ₗ conj) ∘ₗ p.subtype) := by
    ext ⟨g, hg⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
    have e1 : cls Fil g = 0 ↔ ∀ x ∈ Fil, g x ∈ Fil := by
      rw [← (cls Fil).map_zero, cls_eq_iff]; simp
    have e2 : cls G (conj g) = 0 ↔ ∀ x ∈ G, conj g x ∈ G := by
      rw [← (cls G).map_zero, cls_eq_iff]; simp
    rw [e1, e2]
    exact hker g hg
  have h1 := finrank_map_add_ker p (cls Fil)
  have h2 := finrank_map_add_ker p (cls G ∘ₗ conj)
  rw [hkerEq] at h1
  rw [hmap] at h2
  have hfin : finrank k (p.map (cls Fil)) = finrank k ((ksSub ρ 0 G Z).map (cls G)) := by omega
  have hd' := KSDim.unique hd (ksDim_finrank ρ 0 G Z)
  have := ksDim_finrank ρ φ Fil Z
  rwa [← hp, hfin, ← hd'] at this
end GlobalTheory.UPel.Sm.KSCount
