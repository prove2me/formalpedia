-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.zTen_expFact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:22:37.583352+00:00
-- url     : https://prove2.me/submissions/8bc53638-3776-45d7-8f34-aeada1296031

import Definitions.hex_5d.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestBlockForm
import Definitions.hex_44.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Kummer
import Theorems.hex_97.hex_97.Thm_Formalism_MainNotions_ColumnSystems_Pf_pow_div_int
import Theorems.hex_13.hex_76.Thm_Formalism_MainNotions_ColumnSystems_Pf_expFact_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {O K : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {p : ℕ} (hp : p.Prime)
    (hpO : ¬ IsUnit (p : O)) [CharZero K] {n' : ℕ} (m : ℕ) (TT : Finset (Fin n')) (aT bT : Fin n' → ℕ)
    (μ : (TT × Bool) × Fin (m + 1) →₀ ℕ) (hμ : ∀ x, multideg μ x = hhDegs TT aT bT x) :
    ∃ y : O, zTen K p m TT aT bT * (expFact μ : K) = algebraMap O K y := by
  obtain ⟨M, hM0, hM, hv⟩ := expFact_mul p (hhDegs TT aT bT) μ hμ
  have hE : M.factorization p ≤ kapZ p m TT aT bT := by
    refine hv.trans (Finset.sum_le_sum fun x _ => Nat.mul_le_mul_right _ (by omega))
  obtain ⟨y, hy⟩ := pow_div_int (O := O) (K := K) hp hpO (Nat.cast_ne_zero.2 hp.ne_zero) hM0 hE
  refine ⟨y, ?_⟩
  rw [← hy]
  unfold zTen
  have h1 : (∏ x : TT × Bool, ((hhDegs TT aT bT x).factorial : K)) = (expFact μ : K) * (M : K) := by
    rw [← Nat.cast_mul, hM, Nat.cast_prod]
  have h2 : (expFact μ : K) ≠ 0 := by
    intro h0
    have : (∏ x : TT × Bool, ((hhDegs TT aT bT x).factorial : K)) = 0 := by rw [h1, h0, zero_mul]
    exact (Finset.prod_ne_zero_iff.2 fun x _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) this
  have h3 : (M : K) ≠ 0 := Nat.cast_ne_zero.2 hM0
  rw [h1]
  field_simp
end Formalism.MainNotions.ColumnSystems.Pf
