-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.exists_least_prime_detIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:21:24.898158+00:00
-- url     : https://prove2.me/submissions/6e0ab862-6ce5-431c-b39e-fd9003871473

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_f8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DetLocus
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetKerLe
import Definitions.hex_ae.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetKerPrime
import Definitions.hex_ac.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetKerIndep
import Definitions.hex_20.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetField
import Definitions.hex_26.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetMin
import Theorems.hex_4f.hex_f2.Thm_UpperTheory_V_AlgebraTools_CotInd_comp
import Theorems.hex_81.hex_81.Thm_UpperTheory_V_AlgebraTools_exists_kernel_vector
import Theorems.hex_a0.hex_d0.Thm_UpperTheory_V_AlgebraTools_genKer_eq
import Theorems.hex_d7.hex_98.Thm_UpperTheory_V_AlgebraTools_genKer_isPrime
import Theorems.hex_b2.hex_95.Thm_UpperTheory_V_AlgebraTools_genKer_le_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution :
    ∀ (P : Type) [CommRing P] [IsRegularLocalRing P] (ι : Type) [Fintype ι] [DecidableEq ι] (z : Matrix ι ι P) (m : ι → P),
      CotInd P (Sum.elim (fun ij : ι × ι => z ij.1 ij.2) m) → Nonempty ι →
      ∃ K : Ideal P, K.IsPrime ∧ detIdeal z m ≤ K ∧ ∀ Q : Ideal P, Q.IsPrime → detIdeal z m ≤ Q → K ≤ Q := by
  intro P _ _ ι _ _ z m h hι
  obtain ⟨c0⟩ := id hι
  refine ⟨genKer z m c0, (genKer_isPrime P ι z m h c0).1, (genKer_isPrime P ι z m h c0).2, ?_⟩
  intro Q hQ hle
  let f : P →+* FractionRing (P ⧸ Q) :=
    (algebraMap (P ⧸ Q) (FractionRing (P ⧸ Q))).comp (Ideal.Quotient.mk Q)
  have hf : ∀ x, f x = 0 ↔ x ∈ Q := by
    intro x
    simp only [f, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective (P ⧸ Q) (FractionRing (P ⧸ Q))),
      Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have h1 : (z.map f).mulVec (fun j => f (m j)) = 0 := by
    funext i
    have hi : z.mulVec m i ∈ Q :=
      hle (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    have h2 := (hf _).2 hi
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using h2
  have h2 : (z.map f).det = 0 := by
    have hi : z.det ∈ Q := hle (Ideal.mem_sup_right (Ideal.subset_span rfl))
    have h3 := (hf _).2 hi
    rw [RingHom.map_det] at h3
    exact h3
  obtain ⟨c, l, hc, hl, hz, hm⟩ := exists_kernel_vector _ V ι (z.map f) (fun j => f (m j)) h1 h2
  haveI : IsLocalRing V.toSubring := inferInstanceAs (IsLocalRing V)
  have hk := genKer_le_ker P ι z m h c V.toSubring (f.codRestrict V.toSubring hV)
    (fun j => ⟨l j, hl j⟩) (Subtype.ext hc) (by
      funext i
      apply Subtype.ext
      have h4 := congrFun hz i
      simpa [Matrix.mulVec, dotProduct] using h4) (fun j => Subtype.ext (hm j))
  rw [genKer_eq P ι z m h c0 c]
  intro x hx
  have h5 := hk hx
  rw [RingHom.mem_ker] at h5
  exact (hf x).1 (congrArg Subtype.val h5)
end UpperTheory.V.AlgebraTools
