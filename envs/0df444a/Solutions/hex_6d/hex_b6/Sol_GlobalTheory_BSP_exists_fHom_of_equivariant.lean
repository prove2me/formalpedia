-- Prove2me | solution 1 for GlobalTheory.BSP.exists_fHom_of_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:51:11.34658+00:00
-- url     : https://prove2.me/submissions/a336c80c-a926-471f-b503-4b62da9424a8

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_35.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinDatumStatement
import Definitions.hex_7b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFramedStratifiedCrystalBasisStatement
import Definitions.hex_97.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFCrystalHomOfStratifiedPhiModuleHomStatement
import Definitions.hex_ec.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStratifiedPhiModuleHomOfGaloisEquivariantStatement
import Definitions.hex_e9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivariantLatticeMatrixOverBreuilKisinStatement
import Definitions.hex_30.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeExistsBasisEqImageOfBasisStatement
import Definitions.hex_8d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFramedMatricesOfEtaleRealisationStatement
import Definitions.hex_3b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFCrystalHomOfEquivariantEtaleMapAinf
import Theorems.hex_78.hex_56.Thm_GlobalTheory_BSP_semilinear_square_of_basis
import Theorems.hex_0f.hex_cf.Thm_GlobalTheory_BSP_sum_smul_column_eq
import Theorems.hex_d7.hex_36.Thm_GlobalTheory_BSP_square_column
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_T_equivariant_latticeMatrix_over_breuilKisin
import Theorems.hex_7d.hex_d3.Thm_GlobalTheory_T_exists_fCrystalHom_of_stratifiedPhiModuleHom
import Theorems.hex_59.hex_f0.Thm_GlobalTheory_T_exists_framedMatrices_of_etaleRealisation
import Theorems.hex_3c.hex_e0.Thm_GlobalTheory_T_exists_framedStratifiedCrystalBasis
import Theorems.hex_1b.hex_bd.Thm_GlobalTheory_T_isSemilinearBaseChange_exists_basis_eq_image_of_basis
import Theorems.hex_2d.hex_fd.Thm_GlobalTheory_T_isStratifiedPhiModuleHom_of_galois_equivariant
import Theorems.hex_3b.hex_c1.Thm_GlobalTheory_T_nonempty_breuilKisinDatum
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP
namespace GlobalTheory.BSP
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (T : Type) [AddCommGroup T] [Module ℤ_[l] T] (ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T)) (T' : Type) [AddCommGroup T'] [Module ℤ_[l] T'] (ρ' : ↥(GK K) → (T' →ₗ[ℤ_[l]] T')) (M M' : FCrys l ↥(OL K)) (j : M.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T)) (j' : M'.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T')), Realises K M (ainfObj K) (ainfId K) T ρ j → Realises K M' (ainfObj K) (ainfId K) T' ρ' j' → ∀ f : T →ₗ[ℤ_[l]] T', (∀ g x, f (ρ g x) = ρ' g (f x)) → ∃ u : FHom M M', ∀ x, j' (u.u (ainfObj K) x) = f.lTensor (WCb l) (j x) := by
  intro l _ K T _ _ ρ T' _ _ ρ' M M' j j' H H' f hf
  obtain ⟨bk⟩ := GlobalTheory.T.nonempty_breuilKisinDatum l K
  obtain ⟨d, S, e, hS⟩ := GlobalTheory.T.exists_framedStratifiedCrystalBasis l K bk M
  obtain ⟨d', S', e', hS'⟩ := GlobalTheory.T.exists_framedStratifiedCrystalBasis l K bk M'
  obtain ⟨b, U, hU, hj⟩ := GlobalTheory.T.exists_framedMatrices_of_etaleRealisation l K bk d S M e hS T ρ j H
  obtain ⟨b', U', hU', hj'⟩ := GlobalTheory.T.exists_framedMatrices_of_etaleRealisation l K bk d' S' M' e' hS' T' ρ' j' H'
  have hF : ∀ g, LinearMap.toMatrix b b' f * LinearMap.toMatrix b b (ρ g) =
      LinearMap.toMatrix b' b' (ρ' g) * LinearMap.toMatrix b b' f := fun g => by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    congr 1
    exact LinearMap.ext (hf g)
  obtain ⟨Y, hY⟩ := GlobalTheory.T.equivariant_latticeMatrix_over_breuilKisin l K bk d d' S S' _ _ U U' hU hU' _ hF
  obtain ⟨u, hu⟩ := GlobalTheory.T.exists_fCrystalHom_of_stratifiedPhiModuleHom l K bk d d' S S' M M' e e' hS hS' Y
    (GlobalTheory.T.isStratifiedPhiModuleHom_of_galois_equivariant l K bk d d' S S' _ _ U U' hU hU' _ hF Y hY)
  obtain ⟨β, hβ⟩ := GlobalTheory.T.isSemilinearBaseChange_exists_basis_eq_image_of_basis _ _ _ _ _ (M.tr bk.ι) (M.tr_bc bk.ι) _ e
  refine ⟨u, fun x => ?_⟩
  refine semilinear_square_of_basis β (u.u (ainfObj K)) j j' (f.baseChange (WCb l)) (fun k => ?_) x
  refine square_column (M.tr bk.ι) (M'.tr bk.ι) (u.u bk.prism) (u.u (ainfObj K)) j j' (f.baseChange (WCb l))
    (u.u_tr bk.ι) (hβ k) (hu k) (hj k) hj' ?_
  exact sum_smul_column_eq b b' f U U' _ hY k
end GlobalTheory.BSP
