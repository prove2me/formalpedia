-- Prove2me | solution 1 for GlobalTheory.TorsLL.pQ_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:07:34.613587+00:00
-- url     : https://prove2.me/submissions/9d4179e3-184f-4da1-854f-5bcefe3b5fe6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_43.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSmulCocycleEqCoboundary
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitOfEventually
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordEquivariant
import Definitions.hex_f9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationallyStatement
import Definitions.hex_25.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionExponentDevissageCommRing
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
open GlobalTheory GlobalTheory.TorsLL
variable {O G WC : Type} [CommRing O] [Group G] [CommRing WC] [Algebra O WC]
  {AA : Subalgebra O WC} {act : G →* (WC ≃ₐ[O] WC)} {ξ : WCˣ}
variable {T : Type} [AddCommGroup T] [Module O T] (ρT : G →* (T →ₗ[O] T)) (h : XiOK AA act ξ)
theorem solution (a : ℤ) {e b : ℤ} (heb : Mxi AA ξ b ≤ Mxi AA ξ e) (g : G)
    (x : TensorProduct O T (Qab AA ξ a b)) :
    LinearMap.lTensor T (pQ a heb) (repX ρT h a b g x) =
      repX ρT h a e g (LinearMap.lTensor T (pQ a heb) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t q =>
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]
