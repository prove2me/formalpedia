-- Prove2me | solution 1 for GlobalTheory.TruncDiag.diagWith_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:15:45.34696+00:00
-- url     : https://prove2.me/submissions/f555af81-11db-4e36-bb13-bc665dd030a4

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRescaleEigenSeriesZero
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfSpan
import Theorems.hex_d3.hex_74.Thm_GlobalTheory_TruncDiag_mem_of_gens
import Theorems.hex_73.hex_20.Thm_GlobalTheory_TruncDiag_pow_dvd_of_map
import Theorems.hex_92.hex_f7.Thm_GlobalTheory_TruncDiag_map_pow_dvd
import Theorems.hex_1e.hex_3c.Thm_GlobalTheory_TruncDiag_mulVec_dvd
import Theorems.hex_e1.hex_3d.Thm_GlobalTheory_TruncDiag_rescale_dvd
import Theorems.hex_ef.hex_a9.Thm_GlobalTheory_TruncDiag_tr_eq_zero
import Theorems.hex_35.hex_ec.Thm_GlobalTheory_TruncDiag_tr_surjective
import Theorems.hex_d4.hex_43.Thm_GlobalTheory_TruncDiag_injective_of_span
import Theorems.hex_9c.hex_02.Thm_GlobalTheory_TruncDiag_diag_of_model
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.SenLines GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen TensorProduct
open GlobalTheory GlobalTheory.TruncDiag
namespace GlobalTheory.TruncDiag
theorem _root_.solution : ∀ {O F P : Type} [CommRing O] [Field F] [Algebra O F] [AddCommGroup P] [Module O P] (P' : Submodule O P) (r m : ℕ) (θ : (Fin r → O⟦X⟧) ≃ₗ[O] P) (Λ : O⟦X⟧ →ₐ[O] F⟦X⟧) (η p : F⟦X⟧) (M : Matrix (Fin r) (Fin r) F⟦X⟧) (χ : F) (κ : Fin r → F) (nb : P →ₗ[O] P), Function.Injective (algebraMap O F) → (∀ c, θ c ∈ P' ↔ ∀ k, (X : O⟦X⟧) ^ m ∣ c k) → Λ X = X * η → IsUnit η → IsUnit M.det → constantCoeff p ≠ 0 → χ ≠ 0 → (∀ k : ℕ, 0 < k → χ ^ k ≠ 1) → (∀ u, κ u ≠ 0) → (∀ c c', nb (θ c) = θ c' → ∀ u, p * M.mulVec (fun k => Λ (c' k)) u = C (κ u) * rescale χ (M.mulVec (fun k => Λ (c k)) u) - M.mulVec (fun k => Λ (c k)) u) → ∃ hs : P' ≤ P'.comap nb, DiagWith ((Submodule.mapQ P' P' nb hs).baseChange F) ((Finset.univ : Finset (Fin r × Fin m)).val.map fun x => (κ x.1 * χ ^ (x.2 : ℕ) - 1) / constantCoeff p) := by
  intro O F P _ _ _ _ _ P' r m θ Λ η p M χ κ nb hinj hP' hX hη hM hp hχ0 hχ hκ hnb
  classical
  have hsolve : ∀ c c', nb (θ c) = θ c' →
      M.mulVec (fun k => Λ (c' k)) = opD p χ κ (M.mulVec (fun k => Λ (c k))) := by
    intro c c' hcc
    funext u
    show _ = p⁻¹ * (C (κ u) * rescale χ (M.mulVec (fun k => Λ (c k)) u) - M.mulVec (fun k => Λ (c k)) u)
    rw [← hnb c c' hcc u, ← mul_assoc, PowerSeries.inv_mul_cancel p hp, one_mul]
  have hdiv : ∀ c : Fin r → O⟦X⟧, (∀ k, (X : O⟦X⟧) ^ m ∣ c k) →
      ∀ u, (X : F⟦X⟧) ^ m ∣ M.mulVec (fun k => Λ (c k)) u := fun c hc =>
    mulVec_dvd M _ _ fun k => map_pow_dvd Λ η hX m (c k) (hc k)
  have hs : P' ≤ P'.comap nb := by
    intro x hx
    rw [Submodule.mem_comap]
    obtain ⟨c, rfl⟩ := θ.surjective x
    have hcc : nb (θ c) = θ (θ.symm (nb (θ c))) := (θ.apply_symm_apply _).symm
    rw [hcc, hP']
    have hdc := (hP' c).mp hx
    have h1 : ∀ u, (X : F⟦X⟧) ^ m ∣ M.mulVec (fun k => Λ (θ.symm (nb (θ c)) k)) u := by
      intro u
      rw [hsolve c _ hcc]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right
        (rescale_dvd χ m _ (hdiv c hdc u)) _) (hdiv c hdc u)) _
    intro k
    apply pow_dvd_of_map Λ η hinj hX hη m
    have h2 := mulVec_dvd M⁻¹ _ _ h1 k
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec] at h2
  refine ⟨hs, ?_⟩
  have hΛs : ∀ (a : O) (c : O⟦X⟧), Λ (a • c) = algebraMap O F a • Λ c := by
    intro a c
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, PowerSeries.algebraMap_apply, smul_eq_C_mul]
  obtain ⟨L, hL⟩ : ∃ L : (Fin r → F⟦X⟧) →ₗ[F] (Fin r × Fin m → F),
      ∀ y, L y = tr F r m (M.mulVec y) :=
    ⟨{ toFun := fun y => tr F r m (M.mulVec y)
       map_add' := fun y z => by simp only [Matrix.mulVec_add, map_add]
       map_smul' := fun b y => by simp only [Matrix.mulVec_smul, map_smul, RingHom.id_apply] },
     fun _ => rfl⟩
  obtain ⟨Ψ0, hΨ0⟩ : ∃ Ψ0 : P →ₗ[O] (Fin r × Fin m → F),
      ∀ x, Ψ0 x = L (fun k => Λ (θ.symm x k)) :=
    ⟨{ toFun := fun x => L (fun k => Λ (θ.symm x k))
       map_add' := fun x y => by
         simp only [map_add, Pi.add_apply]
         rw [← map_add]
         rfl
       map_smul' := fun a x => by
         simp only [RingHom.id_apply]
         have : (fun k => Λ (θ.symm (a • x) k)) = algebraMap O F a • (fun k => Λ (θ.symm x k)) := by
           funext k
           rw [map_smul, Pi.smul_apply, hΛs, Pi.smul_apply]
         rw [this, map_smul, algebraMap_smul] },
     fun _ => rfl⟩
  have hker : P' ≤ LinearMap.ker Ψ0 := by
    intro x hx
    rw [LinearMap.mem_ker]
    obtain ⟨c, rfl⟩ := θ.surjective x
    rw [hΨ0, hL, LinearEquiv.symm_apply_apply, tr_eq_zero]
    exact hdiv c ((hP' c).mp hx)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : F ⊗[O] (P ⧸ P') →ₗ[F] (Fin r × Fin m → F),
      ∀ (a : F) (x : P), Ψ (a ⊗ₜ Submodule.Quotient.mk x) = a • Ψ0 x :=
    ⟨(P'.liftQ Ψ0 hker).liftBaseChange F, fun a x => by
      rw [LinearMap.liftBaseChange_tmul, Submodule.liftQ_apply]⟩
  have hsurj : Function.Surjective Ψ := by
    intro t
    have hN : ∀ y : Fin r → F⟦X⟧, L y ∈ LinearMap.range Ψ := fun y =>
      mem_of_gens (S := F) m (fun _ n => η ^ n) (fun _ n => hη.pow n)
        ((LinearMap.range Ψ).comap L)
        (fun y hy => by
          rw [Submodule.mem_comap, hL, (tr_eq_zero _).mpr (mulVec_dvd M _ _ hy)]
          exact Submodule.zero_mem _)
        (fun k n _ => by
          rw [Submodule.mem_comap, LinearMap.mem_range]
          refine ⟨1 ⊗ₜ Submodule.Quotient.mk (θ (Pi.single k ((X : O⟦X⟧) ^ n))), ?_⟩
          rw [hΨ, one_smul, hΨ0, LinearEquiv.symm_apply_apply]
          congr 1
          funext j
          by_cases hj : j = k
          · subst hj
            simp [map_pow, hX, mul_pow]
          · simp [Pi.single_eq_of_ne hj])
        y
    obtain ⟨y, rfl⟩ := tr_surjective F r m t
    obtain ⟨q, hq⟩ := LinearMap.mem_range.mp (hN (M⁻¹.mulVec y))
    refine ⟨q, ?_⟩
    rw [hq, hL, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  obtain ⟨g0, hg0⟩ : ∃ g0 : Fin r × Fin m → P ⧸ P',
      g0 = fun x => Submodule.Quotient.mk (θ (Pi.single x.1 ((X : O⟦X⟧) ^ (x.2 : ℕ)))) := ⟨_, rfl⟩
  have hspanO : ∀ z : P ⧸ P', z ∈ Submodule.span O (Set.range g0) := by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P' z
    obtain ⟨c, rfl⟩ := θ.surjective x
    exact mem_of_gens (S := O) m (fun _ _ => 1) (fun _ _ => isUnit_one)
      ((Submodule.span O (Set.range g0)).comap (P'.mkQ ∘ₗ θ.toLinearMap))
      (fun y hy => by
        rw [Submodule.mem_comap, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero P').mpr ((hP' y).mpr hy)]
        exact Submodule.zero_mem _)
      (fun k n hn => by
        rw [Submodule.mem_comap]
        exact Submodule.subset_span ⟨(k, ⟨n, hn⟩), by rw [hg0]; simp⟩)
      c
  have hspanF : Submodule.span F (Set.range fun x => (1 : F) ⊗ₜ[O] g0 x) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    induction q using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul a z =>
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp (hspanO z)
      rw [← hc, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun x _ => ?_
      have : a ⊗ₜ[O] (c x • g0 x) = (c x • a) • ((1 : F) ⊗ₜ[O] g0 x) := by
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)
  have hinjΨ : Function.Injective Ψ :=
    injective_of_span (ι := Fin r × Fin m) (Module.finrank_fintype_fun_eq_card F) Ψ _ hspanF hsurj
  have hI : ∀ q, ∃ y, Ψ q = tr F r m y ∧
      Ψ (((Submodule.mapQ P' P' nb hs).baseChange F) q) = tr F r m (opD p χ κ y) := by
    intro q
    induction q using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp, by simp⟩
    | tmul a z =>
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P' z
      obtain ⟨c, rfl⟩ := θ.surjective x
      refine ⟨a • M.mulVec (fun k => Λ (c k)), ?_, ?_⟩
      · rw [hΨ, hΨ0, hL, LinearEquiv.symm_apply_apply, map_smul]
      · rw [LinearMap.baseChange_tmul, Submodule.mapQ_apply, hΨ, hΨ0, hL,
          hsolve c _ (θ.apply_symm_apply _).symm, map_smul, map_smul]
    | add x y hx hy =>
      obtain ⟨y1, h1, h2⟩ := hx
      obtain ⟨y2, h3, h4⟩ := hy
      exact ⟨y1 + y2, by rw [map_add, h1, h3, map_add],
        by rw [map_add, map_add, h2, h4, map_add, map_add]⟩
  exact diag_of_model r m p χ κ hp hχ0 hχ hκ _ Ψ ⟨hinjΨ, hsurj⟩ hI
end GlobalTheory.TruncDiag
