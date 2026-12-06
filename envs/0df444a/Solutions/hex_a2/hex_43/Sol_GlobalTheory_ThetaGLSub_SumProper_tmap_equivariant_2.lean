-- Prove2me | solution 2 for GlobalTheory.ThetaGLSub.SumProper.tmap_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:17.283401+00:00
-- url     : https://prove2.me/submissions/4437bb1c-db6e-419f-9c85-87cd53dae244

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleChainBoundedStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_cc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTop
import Theorems.hex_ec.hex_d6.Thm_GlobalTheory_ThetaGLSub_SumProper_mk_om
import Theorems.hex_e2.hex_8a.Thm_GlobalTheory_ThetaGLSub_SumProper_tmap_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
namespace GlobalTheory.ThetaGLSub.SumProper
theorem _root_.solution {M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)} (hM : IsSub χ M) {V : Type}
    [AddCommGroup V] [Module ℂ V] (π' : Representation ℂ (GL (Fin m) k) V)
    (e : (SB (Matrix (Fin n) (Fin m) k) ⧸ res M) →ₗ[ℂ] V)
    (he : ∀ g x, e (rhoQ M hM.2.2 g x) = π' g (e x)) (g : GL (Fin m) k) (h : GL (Fin n) k)
    (Φ Φ' : SB (Matrix (Fin n) (Fin m) k)) (hΦ : (Φ' : Matrix (Fin n) (Fin m) k → ℂ) = om 1 g h Φ) :
    tmap M e Φ' = TensorProduct.map (π' g) (ofChar χ h) (tmap M e Φ) := by
  rw [tmap_apply, tmap_apply, mk_om hM g h Φ Φ' hΦ, map_smul, he, TensorProduct.map_tmul, ofChar_apply,
    TensorProduct.smul_tmul, smul_eq_mul]
end GlobalTheory.ThetaGLSub.SumProper
