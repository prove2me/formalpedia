-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_tri_add_60a04093e15e
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:45:30.14755+00:00
-- url     : https://prove2.me/submissions/8eb84dbc-276b-48e0-acc7-6f8e9f93fa71

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_7a.hex_ae.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_b_pow_9a45a1df4c7a
import Theorems.hex_90.hex_c9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_add_0fc564849df1
import Theorems.hex_ed.hex_91.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_succ_2132a6e263d1
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {R : Type*} [CommRing R] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M₁ M₂ P : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup P] [Module R P]
theorem solution (f₁ : Module.End R M₁) (f₂ : Module.End R M₂) (fP : Module.End R P)
    (b : M₁ →ₗ[R] M₂ →ₗ[R] P) (hb : ∀ x y, b (f₁ x) (f₂ y) = fP (b x y)) (m₁ : M₁) (m₂ : M₂)
    (a c : ℕ) :
    tri f₁ f₂ b m₁ m₂ (a + c) = tri f₁ f₂ b m₁ m₂ a + (fP ^ a) (tri f₁ f₂ b m₁ m₂ c) +
      b (geo f₁ m₁ a) ((f₂ ^ a) (geo f₂ m₂ c)) := by
  induction c with
  | zero => simp [tri]
  | succ c ih =>
    have e1 : tri f₁ f₂ b m₁ m₂ (a + (c + 1)) = tri f₁ f₂ b m₁ m₂ (a + c) +
        b (geo f₁ m₁ (a + c)) ((f₂ ^ (a + c)) m₂) := by
      simp [tri, ← add_assoc, Finset.sum_range_succ]
    have e2 : tri f₁ f₂ b m₁ m₂ (c + 1) = tri f₁ f₂ b m₁ m₂ c +
        b (geo f₁ m₁ c) ((f₂ ^ c) m₂) := by
      simp [tri, Finset.sum_range_succ]
    rw [e1, ih, e2, geo_add, geo_succ, pow_add, Module.End.mul_apply]
    simp only [map_add, LinearMap.add_apply]
    rw [b_pow f₁ f₂ fP b hb]
    abel
