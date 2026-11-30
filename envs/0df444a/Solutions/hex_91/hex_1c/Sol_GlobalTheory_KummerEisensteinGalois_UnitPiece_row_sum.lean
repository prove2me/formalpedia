-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UnitPiece.row_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:47:33.049563+00:00
-- url     : https://prove2.me/submissions/1bf91189-7de8-4693-af44-6dc032ff7380

import Mathlib
import Definitions.hex_f5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharDoubleSumPrimePowEvalStatement
import Definitions.hex_df.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefPosEqZero
import Theorems.hex_e2.hex_ce.Thm_GlobalTheory_KummerEisensteinGalois_UnitPiece_coefPos_eq
import Theorems.hex_78.hex_4a.Thm_GlobalTheory_KummerEisensteinGalois_UnitPiece_dvd_val_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece
variable {K : Type} [Field K] [CharZero K]
namespace GlobalTheory.KummerEisensteinGalois.UnitPiece
theorem _root_.solution (p m N j : ℕ) [NeZero p] (hm : 1 ≤ m) (hN : 0 < N) (ζ : K) (s : ZMod (p ^ m) → ℤ)
    (Φ : ZMod (p ^ m) → ZMod (p ^ m) → K) (n : ℕ) :
    ∑ u ∈ primeTo p m, ∑ a : ZMod (p ^ m), Φ u a * coefPos j (N * p ^ m) ζ (N * u.val) (s a) (N * n) =
    ∑ q ∈ (n : ℤ).divisorsAntidiag, if ¬ (p : ℤ) ∣ q.1 then
      (q.2.sign : K) * ((q.1 : K) / (p : K) ^ m) ^ (j - 1) *
        ∑ a : ZMod (p ^ m), Φ (q.1 : ZMod (p ^ m)) a * ζ ^ (s a * q.2) else 0 := by
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNK : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ∀ u : ZMod (p ^ m),
      ∑ a : ZMod (p ^ m), Φ u a * coefPos j (N * p ^ m) ζ (N * u.val) (s a) (N * n) =
      ∑ q ∈ ((N * n : ℕ) : ℤ).divisorsAntidiag, if q.1 ≡ N * u.val [ZMOD (N * p ^ m : ℕ)] then
        (q.2.sign : K) * ((q.1 : K) / (N * p ^ m : ℕ)) ^ (j - 1) *
          ∑ a : ZMod (p ^ m), Φ u a * ζ ^ (s a * q.2) else 0 := by
    intro u
    simp_rw [coefPos_eq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    split_ifs
    · exact sum_congr rfl fun a _ => by ring
    · simp
  rw [sum_congr rfl fun u _ => e u, ← sum_product', ← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun q _ => ((q.1 : ZMod (p ^ m)), ((N : ℤ) * q.1, q.2))) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq, hp⟩ := mem_filter.mp hq
    obtain ⟨h1, h2⟩ := Int.mem_divisorsAntidiag.mp hq
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, Int.mem_divisorsAntidiag.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · simpa [primeTo, dvd_val_iff p m hm] using hp
    · push_cast; rw [← h1]; ring
    · push_cast; exact mul_ne_zero hN' h2
    · simp only [ZMod.val_intCast]
      rw [Nat.cast_mul]
      exact (Int.mod_modEq _ _).symm.mul_left'
  · intro q _ q' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hN' h.2.1) h.2.2
  · rintro ⟨u, A, d⟩ hw
    obtain ⟨hw, hA⟩ := mem_filter.mp hw
    obtain ⟨hu, hq⟩ := mem_product.mp hw
    obtain ⟨h1, h2⟩ := Int.mem_divisorsAntidiag.mp hq
    simp only at h1 hA hu
    obtain ⟨c, hc⟩ := hA.dvd
    have hA' : A = N * (u.val - (p ^ m : ℕ) * c) := by push_cast at hc ⊢; linear_combination -hc
    have hcast : (((u.val : ℤ) - (p ^ m : ℕ) * c : ℤ) : ZMod (p ^ m)) = u := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
    refine ⟨((u.val : ℤ) - (p ^ m : ℕ) * c, d), mem_filter.mpr ⟨Int.mem_divisorsAntidiag.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · apply mul_left_cancel₀ hN'
      rw [← mul_assoc, ← hA', h1]; push_cast; ring
    · intro h; apply h2; push_cast; rw [h, mul_zero]
    · rw [← dvd_val_iff p m hm, hcast]
      exact (mem_filter.mp hu).2
    · simp only [hcast, ← hA']
  · intro q _
    simp only
    congr 3
    push_cast
    field_simp
end GlobalTheory.KummerEisensteinGalois.UnitPiece
