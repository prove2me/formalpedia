-- Prove2me | solution 1 for GlobalTheory.StdScaleLat.lnGrP_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:16:31.505007+00:00
-- url     : https://prove2.me/submissions/35dc0b92-ca30-4a0b-bc4a-e3807d374a51

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_de.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledStandardLatticePadicSum
import Theorems.hex_f7.hex_55.Thm_GlobalTheory_StdScaleLat_norm_le_one_of_isIntegral_int
import Theorems.hex_bb.hex_a0.Thm_GlobalTheory_StdScaleLat_mem_span_scaled
import Theorems.hex_6c.hex_1a.Thm_GlobalTheory_StdScaleLat_log_inv_norm_natCast
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdScaleLat
namespace GlobalTheory.StdScaleLat
theorem _root_.solution (K : Type) [Field K] [NumberField K] (g p : ℕ) [Fact p.Prime] (D : ℕ) (hD : 0 < D)
    (j : K →+* ℂ_[p]) (k : Fin g) :
    lnGrP p j (Submodule.span (𝓞 K) (Set.range fun i : Fin g => (D : K) • (Pi.single i 1 : Fin g → K))) k =
      (padicValNat p D : ℝ) * Real.log p := by
  rw [← log_inv_norm_natCast p D hD]
  unfold lnGrP
  congr 1
  have hD0 : (D : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨fun i => j (((D : K) • (Pi.single k 1 : Fin g → K)) i), ?_, ?_, ?_, ?_⟩
    · simpa using hD0
    · intro i hi
      simp [Pi.single_apply, (ne_of_gt hi)]
    · refine ⟨1, fun _ => 1, fun _ => (D : K) • (Pi.single k 1 : Fin g → K), fun _ => by simp,
        fun _ => Submodule.subset_span ⟨k, rfl⟩, ?_⟩
      ext i; simp
    · simp
  · rintro r ⟨c, hck, -, ⟨n, a, v, ha, hv, rfl⟩, rfl⟩
    have hle : ‖(∑ m, a m • fun i => j (v m i)) k‖ ≤ ‖(D : ℂ_[p])‖ := by
      rw [Finset.sum_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun m _ => ?_
      obtain ⟨x, hx⟩ := mem_span_scaled D (v m) (hv m) k
      have hjx : ‖j (x : K)‖ ≤ 1 :=
        @norm_le_one_of_isIntegral_int ℂ_[p] _ _ (Ring.toIntAlgebra _) _ (map_isIntegral_int j x.isIntegral_coe)
      simp only [Pi.smul_apply, smul_eq_mul, hx, map_mul, map_natCast, norm_mul]
      calc ‖a m‖ * (‖(D : ℂ_[p])‖ * ‖j (x : K)‖) ≤ 1 * (‖(D : ℂ_[p])‖ * 1) := by
            gcongr
            · exact ha m
      _ = ‖(D : ℂ_[p])‖ := by ring
    exact inv_anti₀ (norm_pos_iff.2 hck) hle
end GlobalTheory.StdScaleLat
