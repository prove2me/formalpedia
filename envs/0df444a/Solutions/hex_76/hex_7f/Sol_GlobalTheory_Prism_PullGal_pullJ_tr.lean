-- Prove2me | solution 1 for GlobalTheory.Prism.PullGal.pullJ_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:26:38.424373+00:00
-- url     : https://prove2.me/submissions/a0a11fc6-bee8-4186-9e41-23a48ba7d0c3

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGalois
import Theorems.hex_f9.hex_cf.Thm_GlobalTheory_Prism_PullGal_homFrom_comp_homTo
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
    (g : GQ l) (σ : ↥(OL K) →+* ↥(OL K)) (hσ : ∀ x, (((σ x : ↥K.1) : Om l)) = g ((x : ↥K.1) : Om l))
    (ρg : T ≃ₗ[ℤ_[l]] T) (z : E.M (ainfObj K)) :
    pullJ j g σ hσ ρg (E.tr (homTo K g σ hσ) z) =
      TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap (j z) := by
  change TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap
    (j (E.tr (homFrom K g σ hσ) (E.tr (homTo K g σ hσ) z))) = _
  rw [← E.tr_comp, homFrom_comp_homTo, E.tr_id]
end GlobalTheory.Prism.PullGal
