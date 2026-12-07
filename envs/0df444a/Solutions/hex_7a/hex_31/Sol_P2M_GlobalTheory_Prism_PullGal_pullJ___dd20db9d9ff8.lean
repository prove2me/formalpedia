-- Prove2me | solution 1 for P2M_GlobalTheory_Prism_PullGal_pullJ___dd20db9d9ff8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:22.032477+00:00
-- url     : https://prove2.me/submissions/d4c26e3d-5a39-44ff-8734-8922ecbd4033

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGalois
import Theorems.hex_d0.hex_cb.Thm_GlobalTheory_Prism_PullGal_map_gal_frob
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_c8.hex_a6.Thm_GlobalTheory_Prism_IsAinf_isUnit_inclW
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_Prism_exists_isFrac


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
  {ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T)}
namespace GlobalTheory.Prism.PullGal
theorem _root_.solution {j : E.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T)}
    (hj : Realises K E (ainfObj K) (ainfId K) T ρ j) (g : GQ l) (σ : ↥(OL K) →+* ↥(OL K))
    (hσ : ∀ x, (((σ x : ↥K.1) : Om l)) = g ((x : ↥K.1) : Om l)) (ρg : T ≃ₗ[ℤ_[l]] T)
    (d₀ : ↥(ainfObj K).I) (hd : Ideal.span {(d₀ : (ainfObj K).A)} = (ainfObj K).I)
    (hd0 : (d₀ : (ainfObj K).A) ≠ 0) (x m : (E.pullback σ).M (ainfObj K)) (k : ℕ)
    (h : IsFrac (d₀ : (ainfObj K).A) ((E.pullback σ).Φ (ainfObj K) d₀ x) m k) :
    inclW l ((ainfId K) (d₀ : (ainfObj K).A)) ^ k •
        TensorProduct.map (frobW l).toLinearMap LinearMap.id (pullJ j g σ hσ ρg x) =
      pullJ j g σ hσ ρg m := by
  have : IsDomain (ainfObj K).A := (ainfId K).toMulEquiv.isDomain
  have := E.proj (ainfObj K)
  obtain ⟨d', hd'⟩ : ∃ d' : ↥(ainfObj K).I, (d' : (ainfObj K).A) = (homFrom K g σ hσ).f (d₀ : (ainfObj K).A) :=
    ⟨⟨_, (homFrom K g σ hσ).f_I _ d₀.2⟩, rfl⟩
  have hσd : Per.σA g (d' : (ainfObj K).A) = (d₀ : (ainfObj K).A) := by
    rw [hd']; exact σA_σA_inv g _
  have hd'0 : (d' : (ainfObj K).A) ≠ 0 := fun h0 => hd0 (hσd.symm.trans ((congrArg (Per.σA g) h0).trans (map_zero _)))
  obtain ⟨n, i, hn⟩ := exists_isFrac (d' : (ainfObj K).A) (E.Φ (ainfObj K) d' (E.tr (homFrom K g σ hσ) x))
  obtain ⟨r, hr⟩ := E.Φ_nat (homFrom K g σ hσ) d₀ d' x m k n i h hn
  rw [← hd'] at hr
  have heq : (d' : (ainfObj K).A) ^ i • E.tr (homFrom K g σ hσ) m = (d' : (ainfObj K).A) ^ k • n :=
    sub_eq_zero.1 ((smul_eq_zero.1 hr).resolve_left (pow_ne_zero _ (mul_ne_zero hd'0 hd'0)))
  have hjn := hj.j_φ d' hd'0 (E.tr (homFrom K g σ hσ) x) n i hn
  have hc2 : ∀ i : ℕ, galW l g (inclW l ((ainfId K) (d' : (ainfObj K).A)) ^ i) =
      inclW l ((ainfId K) (d₀ : (ainfObj K).A)) ^ i := fun i => by
    rw [map_pow]
    exact congrArg (· ^ i) ((galW_inclW g _).trans (congrArg (inclW l) hσd))
  have hc : ∀ i : ℕ, galW l g (((inclW l).comp (ainfId K).toRingHom) ((d' : (ainfObj K).A) ^ i)) =
      inclW l ((ainfId K) (d₀ : (ainfObj K).A)) ^ i := fun i =>
    (congrArg (galW l g) (map_pow ((inclW l).comp (ainfId K).toRingHom) _ i)).trans (hc2 i)
  have hsm : ∀ (a : (ainfObj K).A) (y : E.M (ainfObj K)),
      TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap (j (a • y)) =
        galW l g (((inclW l).comp (ainfId K).toRingHom) a) •
          TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap (j y) := fun a y =>
    (congrArg (TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap) (LinearMap.map_smulₛₗ j a y)).trans
      (map_gal_smul g _ _ _)
  have h5 := congrArg (TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap) hjn
  have h6 := (map_gal_smul g ρg.toLinearMap _ _).symm.trans h5
  have e1 := h6.symm.trans (congrArg₂ (· • ·) (hc2 i) (map_gal_frob g ρg.toLinearMap _))
  have e2 := ((congrArg₂ (· • ·) (hc i).symm rfl).trans (hsm _ _).symm).trans
    ((congrArg (fun y => TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap (j y)) heq).trans
      ((hsm _ _).trans (congrArg₂ (· • ·) (hc k) rfl)))
  have hu : IsUnit (inclW l ((ainfId K) (d₀ : (ainfObj K).A))) := (isAinf_ainfObj K).isUnit_inclW hd
  apply (hu.pow i).smul_left_cancel.1
  exact (smul_comm _ _ _).trans ((congrArg (_ • ·) e1.symm).trans e2.symm)
end GlobalTheory.Prism.PullGal
