-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuDecomp.conj_mem_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:11:07.715325+00:00
-- url     : https://prove2.me/submissions/1249242d-a36b-4dc2-8dd9-496d9219546e

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_1f.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DecompositionOfIwasawaLeviCartan
import Theorems.hex_1e.hex_77.Thm_GlobalTheory_CompanionTheory_BmuDecomp_iso_mul
import Theorems.hex_e0.hex_e9.Thm_GlobalTheory_CompanionTheory_BmuDecomp_iso_inv
import Theorems.hex_c0.hex_78.Thm_GlobalTheory_CompanionTheory_BmuDecomp_fix_inv
import Theorems.hex_e7.hex_3d.Thm_GlobalTheory_CompanionTheory_BmuDecomp_hq_e
import Theorems.hex_81.hex_e6.Thm_GlobalTheory_CompanionTheory_BmuDecomp_hq_es
import Theorems.hex_75.hex_28.Thm_GlobalTheory_CompanionTheory_BmuDecomp_hpk_e
import Theorems.hex_7c.hex_8c.Thm_GlobalTheory_CompanionTheory_BmuDecomp_hpk_es
import Theorems.hex_db.hex_c9.Thm_GlobalTheory_CompanionTheory_BmuDecomp_block_of_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.Bmu
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuDecomp
variable {k r : ℕ}
namespace GlobalTheory.CompanionTheory.BmuDecomp
theorem _root_.solution {P Q m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hP : Pᴴ * Hpk k r * P = Hq k r) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hf : ∀ a : Fin r, P *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧ P *ᵥ bvec (esI k r a) = bvec (esI k r a))
    (hm : m ∈ Nq k r) : P * m * Q ∈ Nset k r := by
  have hQ := iso_inv hP hPQ
  have bP := block_of_fix hP (fun a => ⟨hpk_e a, hpk_es a⟩) (fun a => ⟨hq_e a, hq_es a⟩) hf
  have bQ := block_of_fix hQ (fun a => ⟨hq_e a, hq_es a⟩) (fun a => ⟨hpk_e a, hpk_es a⟩)
    (fun a => ⟨fix_inv hQP (hf a).1, fix_inv hQP (hf a).2⟩)
  obtain ⟨hm0, hm1, hm2⟩ := hm
  have key : ∀ i j, (P * m * Q) i j = (if i = j then 1 else 0) + ∑ p, ∑ l, P i l * (m - 1) l p * Q p j := by
    intro i j
    have : P * m * Q = 1 + P * (m - 1) * Q := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ]; abel
    rw [this, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
  refine ⟨iso_mul (iso_mul hP hm0) hQ, fun a i hi => ?_, fun i j hj1 hj2 hi => ?_⟩
  · rw [key, Finset.sum_eq_zero, add_zero]
    intro p _
    refine Finset.sum_eq_zero fun l _ => ?_
    have ha := a.isLt
    by_cases hp : p = eI k r a
    · subst hp
      by_cases hl : a.val ≤ l.val
      · rw [Matrix.sub_apply, hm1 a l hl, Matrix.one_apply]; simp
      · have : i ≠ l := by rintro rfl; exact hl hi
        rw [(bP l (Or.inl (by omega)) i).1, if_neg this]; simp
    · rw [(bQ (eI k r a) (Or.inl ha) p).1, if_neg hp]; simp
  · rw [key, Finset.sum_eq_zero, add_zero]
    intro p _
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hp : p.val < r ∨ r + k < p.val
    · have : j ≠ p := by rintro rfl; omega
      rw [(bQ p hp j).2, if_neg this]; simp
    · by_cases hl : r ≤ l.val
      · rw [Matrix.sub_apply, hm2 l p (by omega) (by omega) hl, Matrix.one_apply]; simp
      · have : i ≠ l := by rintro rfl; exact hl hi
        rw [(bP l (Or.inl (by omega)) i).1, if_neg this]; simp
end GlobalTheory.CompanionTheory.BmuDecomp
