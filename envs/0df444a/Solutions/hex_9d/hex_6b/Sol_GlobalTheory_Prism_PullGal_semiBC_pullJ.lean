-- Prove2me | solution 1 for GlobalTheory.Prism.PullGal.semiBC_pullJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:28:13.493471+00:00
-- url     : https://prove2.me/submissions/fe9cf12c-7908-47d0-9130-8c9835f74bdf

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGalois
import Theorems.hex_f5.hex_1e.Thm_GlobalTheory_Prism_PullGal_map_gal_inv
import Theorems.hex_1a.hex_b7.Thm_P2M_GlobalTheory_Prism_PullGal_map_gal_inv__9e039b57182f
import Theorems.hex_db.hex_02.Thm_GlobalTheory_Prism_PullGal_homTo_comp_homFrom
import Theorems.hex_76.hex_7f.Thm_GlobalTheory_Prism_PullGal_pullJ_tr
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.Prism GlobalTheory.Prism.PullGal
variable {l : ℕ} [hl : Fact l.Prime]
variable {K : FinExt l} {E : FCrys l ↥(OL K)} {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
namespace GlobalTheory.Prism.PullGal
theorem _root_.solution (j : E.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T))
    (hbc : SemiBC j) (g : GQ l) (σ : ↥(OL K) →+* ↥(OL K))
    (hσ : ∀ x, (((σ x : ↥K.1) : Om l)) = g ((x : ↥K.1) : Om l)) (ρg : T ≃ₗ[ℤ_[l]] T) :
    SemiBC (pullJ j g σ hσ ρg) := by
  intro Q _ _ v
  let τ : WCb l →+* WCb l := (galW l g : WCb l →+* WCb l)
  let G := TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap
  let Gi := TensorProduct.map (galW l g⁻¹).toLinearMap ρg.symm.toLinearMap
  let v₁ : E.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] Tw τ Q :=
    { toFun := fun z => (v (E.tr (homTo K g σ hσ) z) : Q)
      map_add' := fun z z' => by
        have h1 := map_add (E.tr (homTo K g σ hσ)) z z'
        exact (congrArg v h1).trans (map_add v _ _)
      map_smul' := fun a z => by
        have h1 := LinearMap.map_smulₛₗ (E.tr (homTo K g σ hσ)) a z
        have h2 := LinearMap.map_smulₛₗ v ((homTo K g σ hσ).f a) (E.tr (homTo K g σ hσ) z)
        refine (congrArg v h1).trans (h2.trans ?_)
        exact congrArg (fun c : WCb l => c • (v (E.tr (homTo K g σ hσ) z) : Q)) (galW_inclW g a).symm }
  obtain ⟨w₁, hw₁, hu₁⟩ := hbc (Tw τ Q) v₁
  let w : (WCb l ⊗[ℤ_[l]] T) →ₗ[WCb l] Q :=
    { toFun := fun x => (w₁ (Gi x) : Q)
      map_add' := fun x y => by
        change (w₁ (Gi (x + y)) : Q) = (w₁ (Gi x) : Q) + (w₁ (Gi y) : Q)
        rw [map_add, map_add]
      map_smul' := fun c x => by
        change (show Q from w₁ (Gi (c • x))) = (RingHom.id (WCb l) c) • (show Q from w₁ (Gi x))
        rw [RingHom.id_apply, map_gal_smul, w₁.map_smul]
        change galW l g (galW l g⁻¹ c) • (show Q from w₁ (Gi x)) = _
        rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] }
  refine ⟨w, fun y => ?_, fun w' hw' => ?_⟩
  · change (w₁ (Gi (G (j (E.tr (homFrom K g σ hσ) y)))) : Q) = v y
    rw [map_gal_inv, hw₁]
    exact congrArg v ((E.tr_comp _ _ y).symm.trans
      ((congrArg (fun f => E.tr f y) (homTo_comp_homFrom K g σ hσ)).trans (E.tr_id _ y)))
  · let w'' : (WCb l ⊗[ℤ_[l]] T) →ₗ[WCb l] Tw τ Q :=
      { toFun := fun x => (w' (G x) : Q)
        map_add' := fun x y => by
          change w' (G (x + y)) = w' (G x) + w' (G y)
          rw [map_add, map_add]
        map_smul' := fun c x => by
          change w' (G (c • x)) = galW l g c • w' (G x)
          rw [map_gal_smul, w'.map_smul] }
    have h1 : w'' = w₁ := hu₁ w'' fun z => by
      change w' (G (j z)) = v (E.tr (homTo K g σ hσ) z)
      rw [← hw' (E.tr (homTo K g σ hσ) z), pullJ_tr]
    refine LinearMap.ext fun x => ?_
    change w' x = (w₁ (Gi x) : Q)
    rw [← h1]
    change w' x = w' (G (Gi x))
    rw [map_gal_inv']
end GlobalTheory.Prism.PullGal
