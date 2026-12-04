-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.lower_vert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:36:57.96285+00:00
-- url     : https://prove2.me/submissions/baa05d8a-ab98-49e8-8a4b-1bff62bf6808

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Theorems.hex_20.hex_fc.Thm_GlobalTheory_CompanionTheory_CechSerre_lower_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] (K : DCx.{w} R) {n : ℕ}
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution (x : ∀ p q, K.X p q) (hT : x ∈ K.T n) {a q : ℕ} (haq : a + q = n) (h0 : ∀ p q, p < a → x p q = 0)
    (v₁ : K.X a q) (W₁ : ∀ p q, K.X p q) (hs : ∀ p q, p + q + 1 ≠ n → W₁ p q = 0) (hW₁ : K.D W₁ = K.sgl a q v₁)
    (hv : x a q - v₁ ∈ (K.col a).B q) :
    ∃ W : ∀ p q, K.X p q, (∀ p q, p + q + 1 ≠ n → W p q = 0) ∧ ∀ p r, p < a + 1 → (x - K.D W) p r = 0 := by
  cases q with
  | zero =>
    have h1 : x a 0 = v₁ := sub_eq_zero.1 ((Submodule.mem_bot R).1 hv)
    exact ⟨W₁, hs, lower_fin K x hT haq h0 W₁ fun p r _ => by rw [hW₁, h1]⟩
  | succ q =>
    obtain ⟨u, hu⟩ := hv
    have hu' : K.dv a q u = x a (q + 1) - v₁ := hu
    refine ⟨W₁ + (-1 : ℤ) ^ a • K.sgl a q u, fun p r h => ?_, lower_fin K x hT haq h0 _ fun p r hp => ?_⟩
    · show W₁ p r + (-1 : ℤ) ^ a • K.sgl a q u p r = 0
      rw [hs p r h, K.sgl_ne u (by omega)]
      simp
    · have hsq : ((-1 : ℤ) ^ a * (-1) ^ a) = 1 := by rw [← mul_pow]; simp
      rw [map_add, map_zsmul, K.D_sgl, hW₁, hu', smul_add, smul_smul, hsq, one_smul, map_sub]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      rw [K.sgl_ne (K.dh a q u) (Or.inl (by omega) : p ≠ a + 1 ∨ r ≠ q)]
      simp
end GlobalTheory.CompanionTheory.CechSerre
