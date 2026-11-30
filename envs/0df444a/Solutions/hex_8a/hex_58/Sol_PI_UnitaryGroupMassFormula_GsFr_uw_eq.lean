-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.uw_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:40:46.226231+00:00
-- url     : https://prove2.me/submissions/c2a8e1ae-33d7-4361-8318-e5674b4d71e8

import Definitions.hex_26.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfIso
import Definitions.hex_0a.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PGsWitt
import Definitions.hex_dc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermXGen
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {nu : Fin (2 * r + k + 1) → ℂ} {U0 : Set (Fin (2 * r + k + 1) → ℂ)}
    (hnu : nu ∈ Wsp k r z) (hnu1 : herm (Hpk k r) nu nu = 1)
    (hU0 : ∀ u, u ∈ U0 ↔ u ∈ Wsp k r z ∧ herm (Hpk k r) u nu = 0)
    {h α : B.Mat k r} (hh : h ∈ UWset k r z) (hα : α ∈ UWset k r z)
    (hU : ∀ u ∈ U0, h *ᵥ u = α *ᵥ u) (hn : h *ᵥ nu = α *ᵥ nu) : h = α := by
  obtain ⟨hzW, hTz⟩ := hz
  have hzz : herm (Hpk k r) z z ≠ 0 := by
    intro h0
    unfold Formalism.QuantumDeterminants.Tz at hTz
    rw [h0] at hTz
    simp at hTz
  have hlin_sub : ∀ a b w, herm (Hpk k r) (a - b) w = herm (Hpk k r) a w - herm (Hpk k r) b w := by
    intro a b w
    simp [herm, Matrix.mulVec_sub, dotProduct_sub]
  have hlin_smul : ∀ (c : ℂ) a w, herm (Hpk k r) (c • a) w = c * herm (Hpk k r) a w := by
    intro c a w
    simp [herm, Matrix.mulVec_smul, dotProduct_smul]
  have hW : ∀ v, inWb k r v → h *ᵥ v = α *ᵥ v := by
    intro v hv
    obtain ⟨d, hd⟩ : ∃ d, d = herm (Hpk k r) v z / herm (Hpk k r) z z := ⟨_, rfl⟩
    have hv'W : inWb k r (v - d • z) := fun i hi => by simp [hv i hi, hzW i hi]
    have hv'z : herm (Hpk k r) (v - d • z) z = 0 := by
      rw [hlin_sub, hlin_smul, hd, div_mul_cancel₀ _ hzz, sub_self]
    obtain ⟨c, hc⟩ : ∃ c, c = herm (Hpk k r) (v - d • z) nu := ⟨_, rfl⟩
    have hu : (v - d • z) - c • nu ∈ U0 := by
      rw [hU0]
      refine ⟨⟨fun i hi => by simp [hv'W i hi, hnu.1 i hi], ?_⟩, ?_⟩
      · rw [hlin_sub, hlin_smul, hv'z, hnu.2, mul_zero, sub_zero]
      · rw [hlin_sub, hlin_smul, hnu1, mul_one, hc, sub_self]
    have hv_dec : v = ((v - d • z) - c • nu) + c • nu + d • z := by abel
    rw [hv_dec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hU _ hu, hn, hh.2.2,
      hα.2.2]
  have hcol : ∀ j : Fin (2 * r + k + 1), h *ᵥ Pi.single j 1 = α *ᵥ Pi.single j 1 := by
    intro j
    by_cases hj1 : j.val < r
    · have e : (Pi.single j (1 : ℂ) : Fin (2 * r + k + 1) → ℂ) = bvec (eI k r ⟨j.val, hj1⟩) := by
        show Pi.single j 1 = Pi.single (eI k r ⟨j.val, hj1⟩) 1
        congr 1
      rw [e, (hh.2.1 _).1, (hα.2.1 _).1]
    · by_cases hj2 : r + k < j.val
      · have hlt := j.isLt
        have e : (Pi.single j (1 : ℂ) : Fin (2 * r + k + 1) → ℂ) =
            bvec (esI k r ⟨2 * r + k - j.val, by omega⟩) := by
          show Pi.single j 1 = Pi.single (esI k r ⟨2 * r + k - j.val, by omega⟩) 1
          congr 1
          exact Fin.ext (by simp only [esI]; omega)
        rw [e, (hh.2.1 _).2, (hα.2.1 _).2]
      · apply hW
        intro i hi
        have hne : i ≠ j := by
          intro hij
          subst hij
          omega
        simp [Pi.single_apply, hne]
  ext i j
  have h1 := congrFun (hcol j) i
  simpa [Matrix.mulVec_single_one] using h1
end PI.UnitaryGroupMassFormula.GsFr
