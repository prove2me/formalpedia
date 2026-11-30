-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.suppSplit_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:20.01705+00:00
-- url     : https://prove2.me/submissions/d4aef1d5-5349-42a8-a07c-83b929378ed8

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_TwoPrimesOfSplitPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnRepCheck
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField F]
namespace GlobalTheory.UnRepCheck
theorem _root_.solution (c : E ≃ₐ[F] E) {n N : ℕ} {h h' : Matrix (Fin n) (Fin n) (RA F E)} (hh : SuppSplit c N h)
    (hh' : SuppSplit c N h') : SuppSplit c N (h * h') := by
  obtain ⟨e, ee, fe, he, h1⟩ := hh
  obtain ⟨e', ee', fe', he', h1'⟩ := hh'
  have hv : ∀ v, (e + e' - e * e') v ≠ 0 → e v ≠ 0 ∨ e' v ≠ 0 := by
    intro v hv
    by_contra hc
    push Not at hc
    apply hv
    change e v + e' v - e v * e' v = 0
    simp [hc.1, hc.2]
  refine ⟨e + e' - e * e', by linear_combination (1 - 2 * e' + e' * e') * ee + (1 - e) * ee',
    (fe.union fe').subset fun v h => hv v h, fun v h => (hv v h).elim (he v) (he' v), ?_⟩
  have a1 : ((e + e' - e * e') ⊗ₜ[F] (1 : E) : RA F E) • (h - 1) = h - 1 := by
    rw [← h1, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    congr 2; linear_combination (1 - e') * ee
  have a2 : ((e + e' - e * e') ⊗ₜ[F] (1 : E) : RA F E) • (h' - 1) = h' - 1 := by
    rw [← h1', smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    congr 2; linear_combination (1 - e) * ee'
  have : h * h' - 1 = (h - 1) * h' + (h' - 1) := by noncomm_ring
  rw [this, smul_add, ← smul_mul_assoc, a1, a2]
end GlobalTheory.UnRepCheck
