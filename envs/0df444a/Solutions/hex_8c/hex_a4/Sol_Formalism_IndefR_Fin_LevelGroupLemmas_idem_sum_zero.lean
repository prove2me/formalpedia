-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.idem_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:56:57.377808+00:00
-- url     : https://prove2.me/submissions/cdeb4ee9-99c6-4e02-b998-931256aafe7c

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {K R ι : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R] (s : Finset ι) (p : ι → R)
    (hp : ∀ i ∈ s, IsIdempotentElem (p i)) (h : ∑ i ∈ s, p i = 0) : ∀ i ∈ s, p i = 0 := by
  classical
  suffices H : ∀ (t : Finset ι) (q : ι → R), (∀ i ∈ t, IsIdempotentElem (q i)) → ∑ i ∈ t, q i = 0 →
      ∀ i ∈ t, q i = 0 from H s p hp h
  intro t
  induction t using Finset.strongInduction with
  | H t ih =>
    intro q hq hsum
    have hle : ∀ j ∈ t, ∀ k ∈ t, j ≠ k → q j = q k * q j := by
      intro j hj k hk hjk
      have e1 : q k * q k = q k := (hq k hk).eq
      have hid : ∀ j' ∈ t.erase k, IsIdempotentElem ((1 - q k) * q j') := by
        intro j' hj'
        have e2 : q j' * q j' = q j' := (hq j' (Finset.mem_of_mem_erase hj')).eq
        show ((1 - q k) * q j') * ((1 - q k) * q j') = (1 - q k) * q j'
        linear_combination (1 - q k) ^ 2 * e2 + q j' * e1
      have hs2 : ∑ j' ∈ t.erase k, (1 - q k) * q j' = 0 := by
        rw [← Finset.mul_sum]
        have h2 := Finset.add_sum_erase t q hk
        rw [hsum] at h2
        linear_combination (1 - q k) * h2 + e1
      have := ih (t.erase k) (Finset.erase_ssubset hk) (fun j' => (1 - q k) * q j') hid hs2 j
        (Finset.mem_erase.mpr ⟨hjk, hj⟩)
      linear_combination this
    intro i hi
    have heq : ∀ j ∈ t, q j = q i := by
      intro j hj
      by_cases hji : j = i
      · rw [hji]
      · rw [hle j hj i hi hji, mul_comm, ← hle i hi j hj (Ne.symm hji)]
    have hsum' : ∑ j ∈ t, q j = (t.card : R) * q i := by
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at hsum'
    have hc : (t.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i, hi⟩)
    have hu : algebraMap K R (t.card : K)⁻¹ * (t.card : R) = 1 := by
      rw [← map_natCast (algebraMap K R), ← map_mul, inv_mul_cancel₀ hc, map_one]
    calc q i = algebraMap K R (t.card : K)⁻¹ * ((t.card : R) * q i) := by rw [← mul_assoc, hu, one_mul]
      _ = 0 := by rw [← hsum', mul_zero]
end Formalism.IndefR.Fin.LevelGroupLemmas
