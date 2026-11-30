-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.caseC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:47:17.990312+00:00
-- url     : https://prove2.me/submissions/ba9e060a-dcc5-42af-bada-7bf266f302e0

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Theorems.hex_60.hex_e1.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution {O K : Type*} [CommRing O] [Field K] [Algebra O K] (l : ℕ) [Fact l.Prime] (δ : O)
    (hδ : δ ^ 2 ∣ (l : O)) (hun : ∀ m : ℕ, ¬ l ∣ m → IsUnit (m : O)) (x : K) (b B : ℕ) (hB : 1 ≤ B)
    (hBb : B ≤ b) (o : O)
    (ho : algebraMap O K o = x * (b.choose (B - 1) : K) * (algebraMap O K δ) ^ (b - (B - 1)))
    (y : ℕ) (hy : b - B + 1 + 2 * padicValNat l (b.choose (B - 1)) ≤ 2 * y) :
    ∃ o : O, algebraMap O K o = (l : K) ^ y * x := by
  obtain ⟨c, hc⟩ : ∃ c, c = b.choose (B - 1) := ⟨_, rfl⟩
  rw [← hc] at ho hy
  have hc0 : c ≠ 0 := by rw [hc]; exact (Nat.choose_pos (by omega)).ne'
  obtain ⟨c', hc'⟩ := (pow_padicValNat_dvd : l ^ padicValNat l c ∣ c)
  have hnd : ¬ l ∣ c' := by
    rintro ⟨d, rfl⟩
    have hd : l ^ (padicValNat l c + 1) ∣ l ^ padicValNat l c * (l * d) := ⟨d, by ring⟩
    rw [← hc'] at hd
    exact pow_succ_padicValNat_not_dvd (p := l) hc0 hd
  generalize hv : padicValNat l c = v at hc' hy
  obtain ⟨r, hr⟩ := hδ
  have hu := hun c' hnd
  refine ⟨o * ↑hu.unit⁻¹ * δ ^ (2 * (y - v) - (b - (B - 1))) * r ^ (y - v), ?_⟩
  have hlK : (l : K) = algebraMap O K δ ^ 2 * algebraMap O K r := by
    rw [← map_natCast (algebraMap O K) l, hr, map_mul, map_pow]
  have hcK : (c : K) = (l : K) ^ v * (c' : K) := by rw [hc']; push_cast; ring
  have hinv : algebraMap O K (↑hu.unit⁻¹ : O) * (c' : K) = 1 := by
    rw [← map_natCast (algebraMap O K) c', ← map_mul, hu.val_inv_mul, map_one]
  have h2 : 2 * (y - v) = (b - (B - 1)) + (2 * (y - v) - (b - (B - 1))) := by omega
  have hy2 : y = v + (y - v) := by omega
  rw [map_mul, map_mul, map_mul, ho, map_pow, map_pow, hcK]
  calc _ = x * (l : K) ^ v * (algebraMap O K (↑hu.unit⁻¹ : O) * (c' : K))
        * (algebraMap O K δ ^ (b - (B - 1)) * algebraMap O K δ ^ (2 * (y - v) - (b - (B - 1))))
        * algebraMap O K r ^ (y - v) := by ring
    _ = x * (l : K) ^ v * (algebraMap O K δ ^ 2 * algebraMap O K r) ^ (y - v) := by
        rw [hinv, ← pow_add, ← h2, pow_mul, mul_pow]
        ring
    _ = (l : K) ^ y * x := by
        rw [← hlK, mul_assoc, ← pow_add, ← hy2, mul_comm]
end Formalism.MainNotions.N.Ln34.LevelExpansions
