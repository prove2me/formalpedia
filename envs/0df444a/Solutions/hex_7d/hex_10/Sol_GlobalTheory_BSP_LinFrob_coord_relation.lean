-- Prove2me | solution 1 for GlobalTheory.BSP.LinFrob.coord_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:24:29.80308+00:00
-- url     : https://prove2.me/submissions/998d2bfb-67de-45b9-9ceb-9614b1803a25

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomEisensteinSpanAndNonZeroDivisorStatement
import Definitions.hex_be.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismCoverInjectiveAndDescentStatement
import Definitions.hex_fc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteProjectiveModuleElementDescentEqualizerStatement
import Definitions.hex_bb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveAndRangeOfPrismCoverStatement
import Definitions.hex_f7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearizedFrobeniusInvertibleUpToPow
import Theorems.hex_d0.hex_d0.Thm_GlobalTheory_BSP_LinFrob_induction_bc
import Theorems.hex_ba.hex_fe.Thm_GlobalTheory_BSP_LinFrob_smul_cancel_nzd
import Theorems.hex_92.hex_d1.Thm_GlobalTheory_BSP_LinFrob_mul_pow_smul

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
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LinFrob
open scoped Matrix
namespace GlobalTheory.BSP.LinFrob
theorem _root_.solution {l : ℕ} [Fact l.Prime] {K : FinExt l} {bk : BK K} {d : ℕ} {S : Strat bk d}
    {B : Obj l ↥(OL K)} {N : Type} [AddCommGroup N] [Module B.A N] (V : Eval S B N) {t : B.A}
    {Ψ : N →ₛₗ[B.D.φ] N} (hΨ : IsPsi V t Ψ) {P : Type} [AddCommGroup P] [Module B.A P] {u : N →ₛₗ[B.D.φ] P}
    (hu : SemiBC u) (L : P →ₗ[B.A] N) (hL : ∀ x, L (u x) = Ψ x) {C : Obj l ↥(OL K)} (h : Hom B C)
    (f : Hom bk.prism C) (hEnzd : BK.hf f bk.E ∈ nonZeroDivisors C.A) (κ : P →ₛₗ[h.f] (Fin d → C.A))
    (hκu : ∀ x i, κ (u x) i = C.D.φ (V.v h f x i)) (c : C.A) (hc : c * BK.hf f bk.E = h.f t) (y : P) :
    V.v h f (L y) = c ^ S.a • (S.A.map (BK.hf f)) *ᵥ (κ y) := by
  refine induction_bc hu (fun y => V.v h f (L y) = c ^ S.a • (S.A.map (BK.hf f)) *ᵥ (κ y))
    (fun x => ?_) (fun y z (hy : V.v h f (L y) = _) (hz : V.v h f (L z) = _) => ?_)
    (fun b y (hy : V.v h f (L y) = _) => ?_) y
  · show V.v h f (L (u x)) = c ^ S.a • (S.A.map (BK.hf f)) *ᵥ (κ (u x))
    have h2 : (fun i => C.D.φ (V.v h f x i)) = κ (u x) := funext fun i => (hκu x i).symm
    exact smul_cancel_nzd (pow_mem hEnzd S.a)
      ((congrArg (fun v => BK.hf f bk.E ^ S.a • V.v h f v) (hL x)).trans ((hΨ h f x).trans
        ((congrArg (fun v => h.f t ^ S.a • (S.A.map (BK.hf f)) *ᵥ v) h2).trans
          ((congrArg (fun s => s ^ S.a • (S.A.map (BK.hf f)) *ᵥ (κ (u x))) hc.symm).trans
            (mul_pow_smul _ _ _ _)))))
  · exact ((congrArg (V.v h f) (L.map_add y z)).trans ((V.v h f).map_add _ _)).trans
      ((congrArg₂ (· + ·) hy hz).trans
        ((congrArg (fun v => c ^ S.a • (S.A.map (BK.hf f)) *ᵥ v) (κ.map_add y z)).trans
          ((congrArg (c ^ S.a • ·) (Matrix.mulVec_add _ _ _)).trans (smul_add _ _ _))).symm)
  · exact ((congrArg (V.v h f) (L.map_smul b y)).trans ((V.v h f).map_smulₛₗ _ _)).trans
      ((congrArg (h.f b • ·) hy).trans
        ((congrArg (fun v => c ^ S.a • (S.A.map (BK.hf f)) *ᵥ v) (κ.map_smulₛₗ b y)).trans
          ((congrArg (c ^ S.a • ·) (Matrix.mulVec_smul _ _ _)).trans (smul_comm _ _ _))).symm)
end GlobalTheory.BSP.LinFrob
