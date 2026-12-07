-- Prove2me | solution 1 for GlobalTheory.Prism.PullGal.pullJ_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:16.235581+00:00
-- url     : https://prove2.me/submissions/2e1d36f7-b003-499d-904e-2140b79fb7a2

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGalois
import Theorems.hex_b5.hex_5c.Thm_GlobalTheory_Prism_PullGal_map_gal_comp
import Theorems.hex_ec.hex_ff.Thm_P2M_GlobalTheory_Prism_PullGal__A_conj_ee17be63e6b5
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_86.hex_b4.Thm_P2M_GlobalTheory_Prism_Hom_ext__fc72cc082215
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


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
    (hσ : ∀ x, (((σ x : ↥K.1) : Om l)) = g ((x : ↥K.1) : Om l)) (hconj : ∀ h ∈ GK K, g⁻¹ * h * g ∈ GK K)
    (ρg : T ≃ₗ[ℤ_[l]] T)
    (hρg : ∀ h h' : ↥(GK K), (h' : GQ l) = g⁻¹ * h * g → ∀ x, ρg (ρ h' x) = ρ h (ρg x))
    (h : ↥(GK K)) (x : (E.pullback σ).M (ainfObj K)) :
    pullJ j g σ hσ ρg ((E.pullback σ).tr ((isAinf_ainfObj K).galHom h) x) =
      TensorProduct.map (galW l (h : GQ l)).toLinearMap (ρ h) (pullJ j g σ hσ ρg x) := by
  let h' : ↥(GK K) := ⟨_, hconj (h : GQ l) h.2⟩
  have hc : (homFrom K g σ hσ).comp (((isAinf_ainfObj K).galHom h).restrict σ) =
      ((isAinf_ainfObj K).galHom h').comp (homFrom K g σ hσ) :=
    Hom.ext' (RingHom.ext fun a => σA_conj g (h : GQ l) a)
  have e0 : E.tr (homFrom K g σ hσ) (E.tr (((isAinf_ainfObj K).galHom h).restrict σ) x) =
      E.tr ((isAinf_ainfObj K).galHom h') (E.tr (homFrom K g σ hσ) x) :=
    (E.tr_comp _ _ x).symm.trans ((congrArg (fun f => E.tr f x) hc).trans (E.tr_comp _ _ x))
  have e1 : g * (h' : GQ l) = (h : GQ l) * g := by
    change g * (g⁻¹ * (h : GQ l) * g) = _
    group
  have e2 : ρg.toLinearMap ∘ₗ ρ h' = ρ h ∘ₗ ρg.toLinearMap :=
    LinearMap.ext fun t => hρg h h' rfl t
  refine (congrArg (fun y => TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap (j y)) e0).trans ?_
  refine (congrArg (TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap) (hj.j_act h' _)).trans ?_
  refine (map_gal_comp _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (map_gal_comp _ _ _ _ _).symm
  rw [e1, e2]
end GlobalTheory.Prism.PullGal
