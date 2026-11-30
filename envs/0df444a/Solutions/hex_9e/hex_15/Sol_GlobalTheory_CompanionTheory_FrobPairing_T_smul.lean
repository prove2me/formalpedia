-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FrobPairing.T_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:43:59.209138+00:00
-- url     : https://prove2.me/submissions/eb062eab-b667-4253-8c2e-6269076df06f

import Mathlib
import Definitions.hex_8b.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PsiApply
import Definitions.hex_3a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingSmulLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.Pb.Psi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobPairing
namespace GlobalTheory.CompanionTheory.FrobPairing
theorem _root_.solution {W A C₀ : Type} [CommRing W] [CommRing A] [CommRing C₀] [Algebra W A]
    {K₀ : Type} [Field K₀] [Algebra W K₀] {L : Type 1} [AddCommGroup L] [Module W L]
    (c : A →+* C₀) (k : K₀ →+* C₀) (hk : ∀ w : W, k (algebraMap W K₀ w) = c (algebraMap W A w))
    (f : Module.Dual K₀ (K₀ ⊗[W] L)) (a : A) (z : A ⊗[W] L) :
    T c k hk f (a • z) = c a * T c k hk f z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | tmul b y =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    simp only [T, TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]
end GlobalTheory.CompanionTheory.FrobPairing
