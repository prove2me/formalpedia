-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.exists_smul_mem_locAt_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:50:30.015587+00:00
-- url     : https://prove2.me/submissions/3e9905a4-ec5e-4896-a047-531c15dc7b64

import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_28.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeLocalization
import Theorems.hex_36.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_exists_mul_le_one
import Theorems.hex_d7.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt_frame
import Theorems.hex_f1.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_int_le_one
import Theorems.hex_cb.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_mul_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution {v w : FinitePlace L} (hvw : w ≠ v)
    {T : Matrix (Fin n) (Fin n) L} (hT : T.det ≠ 0) (x : Fin n → L) :
    ∃ t : 𝓞 L, t ∉ v.maximalIdeal.asIdeal ∧ t • x ∈ locAt w (frame T) := by
  classical
  choose s hs hs' using fun i => exists_mul_le_one hvw ((T⁻¹ *ᵥ x) i)
  refine ⟨∏ i, s i, fun h => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := v.maximalIdeal.isPrime)).1 h
    exact hs i hi
  · refine mem_locAt_frame.2 ⟨((∏ i, s i : 𝓞 L) : L) • (T⁻¹ *ᵥ x), fun i => ?_, ?_⟩
    · have e : (((∏ i, s i : 𝓞 L) : L) • (T⁻¹ *ᵥ x)) i =
          ((∏ j ∈ Finset.univ.erase i, s j : 𝓞 L) : L) * ((s i : L) * (T⁻¹ *ᵥ x) i) := by
        rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [e]
      exact place_mul_le_one w (place_int_le_one w _) (hs' i)
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hT),
        Matrix.one_mulVec]
      funext i
      simp [Algebra.smul_def]
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
