-- Prove2me | solution 1 for GlobalTheory.ThetaGLSub.SumProper.tmap_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:21:58.234951+00:00
-- url     : https://prove2.me/submissions/e8c9c61b-8a18-4d66-8f01-8bdb322ab78b

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleChainBoundedStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_cc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTop
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Theorems.hex_ec.hex_d6.Thm_GlobalTheory_ThetaGLSub_SumProper_mk_om
import Theorems.hex_e2.hex_8a.Thm_GlobalTheory_ThetaGLSub_SumProper_tmap_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.ThetaGLSub
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLSub.SumProper
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
variable {χ : GL (Fin n) k →* ℂˣ}
theorem solution {M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)} (hM : IsSub χ M) {V : Type}
    [AddCommGroup V] [Module ℂ V] (π' : Representation ℂ (GL (Fin m) k) V)
    (e : (SB (Matrix (Fin n) (Fin m) k) ⧸ res M) →ₗ[ℂ] V)
    (he : ∀ g x, e (rhoQ M hM.2.2 g x) = π' g (e x)) (g : GL (Fin m) k) (h : GL (Fin n) k)
    (Φ Φ' : SB (Matrix (Fin n) (Fin m) k)) (hΦ : (Φ' : Matrix (Fin n) (Fin m) k → ℂ) = om 1 g h Φ) :
    tmap M e Φ' = TensorProduct.map (π' g) (ofChar χ h) (tmap M e Φ) := by
  rw [tmap_apply, tmap_apply, mk_om hM g h Φ Φ' hΦ, map_smul, he, TensorProduct.map_tmul, ofChar_apply,
    TensorProduct.smul_tmul, smul_eq_mul]
