-- Prove2me | solution 1 for GlobalTheory.LzExist.lab_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:31:58.130916+00:00
-- url     : https://prove2.me/submissions/7c19b96e-e921-462e-8795-0c313c8f1f4f

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_45.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteGroupDataSeriesIdempotentsLabelSums
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.LzExist
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace GlobalTheory.LzExist
theorem _root_.solution {ι : Type} {S : Finset A} (hS : IsDecomp S) (hP : IsPrim S) (e : ι → A)
    (he_idem : ∀ i, e i * e i = e i) (he_c : ∀ i z, e i * z = z * e i)
    (he_o : ∀ i j, i ≠ j → e i * e j = 0) (T : Finset ι) (hT : ∑ i ∈ T, e i = 1) {t : A} (ht : t ∈ S) :
    ∃ i ∈ T, e i * t = t ∧ ∀ j, j ≠ i → e j * t = 0 := by
  have key : ∀ j, e j * t = 0 ∨ e j * t = t := by
    intro j
    refine hP t ht _ ?_ ?_ ?_
    · rw [mul_assoc, ← mul_assoc t, hS.2.1 t ht (e j), mul_assoc, hS.1 t ht, ← mul_assoc, he_idem]
    · intro z
      rw [mul_assoc, hS.2.1 t ht z, ← mul_assoc, he_c j z, mul_assoc]
    · rw [mul_assoc, hS.1 t ht]
  have hsum : ∑ j ∈ T, e j * t = t := by rw [← Finset.sum_mul, hT, one_mul]
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ hS.2.2.1 t ht)
  have hit : e i * t = t := (key i).resolve_left hne
  refine ⟨i, hi, hit, fun j hji => (key j).resolve_right fun hjt => hS.2.2.1 t ht ?_⟩
  have h0 : (e j * t) * (e i * t) = 0 := by
    rw [mul_assoc, ← mul_assoc t, hS.2.1 t ht (e i), mul_assoc, ← mul_assoc (e j), he_o j i hji,
      zero_mul]
  rw [hjt, hit, hS.1 t ht] at h0
  exact h0
end GlobalTheory.LzExist
