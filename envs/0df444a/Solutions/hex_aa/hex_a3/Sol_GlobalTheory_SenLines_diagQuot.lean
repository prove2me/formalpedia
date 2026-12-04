-- Prove2me | solution 1 for GlobalTheory.SenLines.diagQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:40.444189+00:00
-- url     : https://prove2.me/submissions/a3d4ea16-4dd5-40bd-8dc2-ce74dbe9c891

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfSpan
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_48.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootCoeffRingOfGood
import Definitions.hex_f3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemXSmulOfProjective
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAddPiSmul
import Definitions.hex_6a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixFrobenius
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Theorems.hex_84.hex_cd.Thm_GlobalTheory_SenLines_quot_equiv
import Theorems.hex_c3.hex_5b.Thm_GlobalTheory_SenLines_exists_factor
import Theorems.hex_88.hex_20.Thm_GlobalTheory_SenLines_dvd_zpow_sub_one
import Theorems.hex_be.hex_5d.Thm_GlobalTheory_SenLines_exists_mu
import Theorems.hex_fd.hex_5d.Thm_GlobalTheory_SenLines_eigMs_eq
import Theorems.hex_dc.hex_64.Thm_P2M_GlobalTheory_SenLines__D_th_7e1c6b985024
import Theorems.hex_25.hex_6d.Thm_GlobalTheory_SenLines_lev_eq
import Theorems.hex_cc.hex_eb.Thm_GlobalTheory_SenLines_exists_matrix
import Theorems.hex_3f.hex_d3.Thm_GlobalTheory_SenLines_exists_theta
import Theorems.hex_8d.hex_14.Thm_GlobalTheory_SenLines_zpow_th
import Theorems.hex_f0.hex_84.Thm_GlobalTheory_SenLines_theta_mem
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SenLines_nab_iff
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SenLines_exists_eta
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_78.hex_ba.Thm_GlobalTheory_TruncDiag_diagWith_trunc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open GlobalTheory GlobalTheory.SenLines
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen TensorProduct
open GlobalTheory.WachTie.MatF
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
    (J : O⟦X⟧ →ₐ[O] O⟦X⟧) {r : ℕ} (b : Module.Basis (Fin r) (LetA O n) ↥(W.N T)) (i : ZMod n)
namespace GlobalTheory.SenLines
theorem _root_.solution [IsDomain O] [CharZero LL] (hinj : Function.Injective (algebraMap O LL))
    {g : W.Gam} (hJ : QFrame W g J) (b : Module.Basis (Fin (Module.finrank LL T.V)) (LetA O n) ↥(W.N T))
    (hb : ∀ k, (b k : W.DD T) ∈ W.NΔ T) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p)
    (hρ : ∀ f, W.lev i ζ (W.γA g f) = rescale (1 + (PD.p : LL)) (W.lev i ζ f))
    (u : Fin (Module.finrank LL T.V) → ℤ) (e : ↥(W.N T) →+ (Fin (Module.finrank LL T.V) → LL⟦X⟧))
    (he : ∀ a x, e (a • x) = W.lev i ζ a • e x) (hsp : Submodule.span LL⟦X⟧ (Set.range e) = ⊤)
    (hγ : ∀ (x : ↥(W.N T)) hx k, e ⟨W.γD T g x, hx⟩ k =
      C ((1 + (PD.p : LL)) ^ (-u k)) * rescale (1 + (PD.p : LL)) (e x k))
    (a : LetA O n) (a₀ : (O⟦X⟧)ˣ) (ha : a i = J a₀) (ha₁ : X - ((PD.p : ℕ) : O⟦X⟧) ∣ (a₀ : O⟦X⟧) - 1)
    (w : ℤ) (m : (LL⟦X⟧)ˣ)
    (hm : W.lev i ζ a * m = C ((1 + (PD.p : LL)) ^ (-w)) * rescale (1 + (PD.p : LL)) (m : LL⟦X⟧))
    (j j' : ℤ) (hj : j < j') :
    DiagQuot W T g a i j j' (eigMs LL PD.p (Finset.univ.val.map u) w j j') := by
  obtain ⟨s, hs, hs₁⟩ := hJ.2.2.2.2.1
  obtain ⟨Qu, hQ⟩ : IsUnit (algebraMap (LetA O n) W.EE (qΔ W)) := hJ.2.2.2.2.2.2
  obtain ⟨θ, hθ⟩ := exists_theta W T J b i hJ hb Qu hQ j
  have hP : ∀ c, θ c ∈ (qN W T i j').submoduleOf (qN W T i j) ↔
      ∀ k, (X : O⟦X⟧) ^ (j' - j).toNat ∣ c k := fun c => by
    rw [← theta_mem W T J b i hJ hb Qu hQ hj.le, ← hθ]; rfl
  obtain ⟨eq⟩ := quot_equiv _ _ θ hP
  have hp := PD.hp
  have hχ : (1 + (PD.p : LL)) ≠ 0 := by exact_mod_cast (by omega : 1 + PD.p ≠ 0)
  have hX : X - ((PD.p : ℕ) : O⟦X⟧) ≠ 0 := fun h => by
    have := congrArg (coeff 1) h
    rw [← map_natCast (C : O →+* O⟦X⟧), map_sub, coeff_one_X, coeff_C, if_neg one_ne_zero, sub_zero,
      map_zero] at this
    exact one_ne_zero this
  refine ⟨fun x hx => ?_, Module.Free.of_equiv eq.symm, Module.Finite.equiv eq.symm, ?_, ?_, fun nb hnb => ?_⟩
  · obtain ⟨θ', hθ'⟩ := exists_theta W T J b i hJ hb Qu hQ j'
    obtain ⟨c, hc⟩ := θ'.surjective ⟨x, hx⟩
    have h1 : x = (Qu ^ j') • th W T J b i c := by rw [← hθ', hc]
    rw [h1, zpow_th W T J b i hJ Qu hQ hj.le, theta_mem W T J b i hJ hb Qu hQ le_rfl]
    simp
  · rw [eq.finrank_eq]; simp
  · refine exists_factor ((mulD W T (a * W.π₀)).comp (qN W T i j).subtype)
      ((W.γD T g - mulD W T a).comp (qN W T i j).subtype) ?_ fun x => ?_
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨c, rfl⟩ := θ.surjective x
      have h1 := (nab_iff W T J b i hJ s hs Qu hQ j ha (c := 0) (c' := c) (d := 0) (by simp)).1
        (by rw [← hθ, map_zero, smul_zero, map_zero, smul_zero, sub_zero]; exact hx)
      rw [smul_zero, smul_zero, sub_zero, smul_eq_zero_iff_right (mul_ne_zero a₀.ne_zero hX)] at h1
      rw [h1, map_zero]
    · obtain ⟨c, rfl⟩ := θ.surjective x
      obtain ⟨c₁, hc₁⟩ := γD_th W T J b i hJ hb c
      obtain ⟨y, hy⟩ := dvd_zpow_sub_one _ s hs₁ j
      obtain ⟨z, hz⟩ := ha₁
      refine ⟨θ (((a₀⁻¹ : (O⟦X⟧)ˣ) : O⟦X⟧) • ((y - z) • c + ((s ^ j : (O⟦X⟧)ˣ) : O⟦X⟧) • c₁)), ?_⟩
      have := (nab_iff W T J b i hJ s hs Qu hQ j ha hc₁
        (c' := ((a₀⁻¹ : (O⟦X⟧)ˣ) : O⟦X⟧) • ((y - z) • c + ((s ^ j : (O⟦X⟧)ˣ) : O⟦X⟧) • c₁))).2 (by
          funext k
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
          have := a₀.mul_inv
          linear_combination (c k) * hz - (c k) * hy +
            (X - ((PD.p : ℕ) : O⟦X⟧)) * ((y - z) * c k + ((s ^ j : (O⟦X⟧)ˣ) : O⟦X⟧) * c₁ k) * this)
      rw [← hθ, ← hθ] at this
      exact this
  · obtain ⟨η, hη⟩ := exists_eta W J i hJ ζ hζ
    obtain ⟨M, hM, hMe⟩ := exists_matrix W T J b i ζ e he
    have hMu : IsUnit M.det :=
      (Matrix.isUnit_iff_isUnit_det M).1 (Matrix.mulVec_surjective_iff_isUnit.1 (hM hsp))
    let Λu : (O⟦X⟧)ˣ →* (LL⟦X⟧)ˣ := Units.map (abelian₂ W J i ζ).toRingHom.toMonoidHom
    obtain ⟨μ, hμ⟩ := exists_mu _ hχ η m (Λu s) (Λu a₀) j w (by
      have h1 := hρ (cst J X)
      rw [lev_eq W J i ζ (e := X * (s : O⟦X⟧)) (by rw [map_mul, ← hs]; rfl), map_mul] at h1
      change _ = rescale _ (abelian₂ W J i ζ X) at h1
      rw [hη, map_mul, rescale_X] at h1
      apply mul_left_cancel₀ (X_ne_zero (R := LL))
      change X * ((η : LL⟦X⟧) * abelian₂ W J i ζ s) = _
      linear_combination h1) (by rw [← hm, lev_eq W J i ζ ha]; rfl)
    rw [← map_zpow] at hμ
    change abelian₂ W J i ζ ((s ^ j : (O⟦X⟧)ˣ) : O⟦X⟧) * (μ : LL⟦X⟧) = C _ * abelian₂ W J i ζ a₀ * _ at hμ
    have hc : constantCoeff (X * (η : LL⟦X⟧) - ((PD.p : ℕ) : LL⟦X⟧)) = -(PD.p : LL) := by simp
    rw [eigMs_eq, ← hc]
    refine GlobalTheory.TruncDiag.diagWith_trunc _ _ _ θ (abelian₂ W J i ζ) η (X * (η : LL⟦X⟧) - ((PD.p : ℕ) : LL⟦X⟧))
      ((μ : LL⟦X⟧) • M) (1 + (PD.p : LL)) (fun k => (1 + (PD.p : LL)) ^ (j + w - u k)) nb hinj hP hη η.isUnit ?_ ?_ hχ ?_
      (fun k => zpow_ne_zero _ hχ) ?_
    · rw [Matrix.det_smul]
      exact (μ.isUnit.pow _).mul hMu
    · rw [hc, neg_ne_zero]
      exact Nat.cast_ne_zero.2 hp.ne_zero
    · intro k hk h
      have h1 : (1 + PD.p) ^ k = 1 := by exact_mod_cast h
      have := hp.pos
      rw [Nat.pow_eq_one] at h1
      omega
    · intro c c' hcc k
      obtain ⟨d, hd⟩ := γD_th W T J b i hJ hb c
      set d' := c + (X - ((PD.p : ℕ) : O⟦X⟧)) • d
      have h1 := hnb (θ c)
      rw [hcc, hθ, hθ, nab_iff W T J b i hJ s hs Qu hQ j ha hd] at h1
      have h2 : (abelian₂ W J i ζ a₀ * (X * (η : LL⟦X⟧) - ((PD.p : ℕ) : LL⟦X⟧))) • (fun k => abelian₂ W J i ζ (c' k)) =
          abelian₂ W J i ζ ((s ^ j : (O⟦X⟧)ˣ) : O⟦X⟧) • (fun k => abelian₂ W J i ζ (d' k)) -
            abelian₂ W J i ζ a₀ • (fun k => abelian₂ W J i ζ (c k)) := by
        funext k
        have := congrArg (abelian₂ W J i ζ) (congrFun h1 k)
        simpa [hη] using this
      have h3 := congrFun (congrArg M.mulVec h2) k
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul] at h3
      have h4 := hγ ⟨_, th_mem_N W T J b i c⟩ (hd ▸ th_mem_N W T J b i d') k
      simp only [hd] at h4
      rw [hMe, hMe] at h4
      simp only [Matrix.smul_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul] at h3 ⊢
      rw [h4] at h3
      apply mul_left_cancel₀ (Λu a₀).ne_zero
      change abelian₂ W J i ζ a₀ * _ = abelian₂ W J i ζ a₀ * _
      rw [sub_eq_add_neg (j + w), zpow_add₀ hχ, map_mul]
      linear_combination (μ : LL⟦X⟧) * h3 + C ((1 + (PD.p : LL)) ^ (-u k)) *
        rescale (1 + (PD.p : LL)) (M.mulVec (fun k => abelian₂ W J i ζ (c k)) k) * hμ
end GlobalTheory.SenLines
