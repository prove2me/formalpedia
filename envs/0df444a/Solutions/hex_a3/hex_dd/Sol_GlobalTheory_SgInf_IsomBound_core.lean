-- Prove2me | solution 1 for GlobalTheory.SgInf.IsomBound.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:59:01.321128+00:00
-- url     : https://prove2.me/submissions/55b34bbb-8cfe-4c67-b444-69df97fd187a

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
import Theorems.hex_64.hex_90.Thm_GlobalTheory_SgInf_IsomBound_eucl_add_le
import Theorems.hex_80.hex_e4.Thm_GlobalTheory_SgInf_IsomBound_eucl_sub_le
import Theorems.hex_ce.hex_7e.Thm_GlobalTheory_SgInf_IsomBound_mul_fam
import Theorems.hex_0d.hex_1c.Thm_GlobalTheory_SgInf_IsomBound_herm_re_le
import Theorems.hex_4e.hex_a8.Thm_GlobalTheory_SgInf_IsomBound_eucl_proj_le
import Theorems.hex_4d.hex_77.Thm_GlobalTheory_SgInf_IsomBound_herm_sub_proj
import Theorems.hex_c3.hex_79.Thm_GlobalTheory_SgInf_IsomBound_sq_le_compl
import Theorems.hex_b9.hex_8f.Thm_GlobalTheory_SgInf_IsomBound_det_isUnit_of_herm
import Theorems.hex_4b.hex_09.Thm_GlobalTheory_SgInf_IsomBound_herm_mulVec_mulVec
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_SgInf_FrameBound_eucl_nonneg
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]
variable [DecidableEq ι]
namespace GlobalTheory.SgInf.IsomBound
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) (hH2 : H * H = 1)
    (b : ι → Fin n → ℂ) (Ti : Matrix ι ι ℂ) (hTi : gram H b * Ti = 1)
    (hpos : ∀ y, (∀ i, herm H y (b i) = 0) → 0 ≤ (herm H y y).re)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ i, eucl (b i) ≤ M)
    (s : Matrix (Fin n) (Fin n) ℂ) (hs : sᴴ * H * s = H)
    (β : ℝ) (hβ1 : 1 ≤ β) (hβ : ∀ i, eucl (s *ᵥ b i) ≤ β) (u : Fin n → ℂ) :
    eucl (s *ᵥ u) ≤ ((∑ i, ∑ j, ‖Ti i j‖) * M + (1 + ∑ i, ∑ j, ‖Ti i j‖) *
      (1 + (∑ i, ∑ j, ‖Ti i j‖) * M ^ 2)) * β ^ 2 * eucl u := by
  have hH' : Hᴴ * H = 1 := by rw [hH, hH2]
  set N := ∑ i, ∑ j, ‖Ti i j‖ with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ1
  set b' : ι → Fin n → ℂ := fun i => s *ᵥ b i with hb'
  have hiso : ∀ x y, herm H (s *ᵥ x) (s *ᵥ y) = herm H x y := herm_mulVec_mulVec hs
  have hgram : gram H b' = gram H b := by ext m i; exact hiso _ _
  have hdet := det_isUnit_of_herm hH2 hs
  have hpos' : ∀ y, (∀ i, herm H y (b' i) = 0) → 0 ≤ (herm H y y).re := fun y hy => by
    have e : y = s *ᵥ (s⁻¹ *ᵥ y) := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    have := hpos (s⁻¹ *ᵥ y) fun i => by rw [← hiso, ← e]; exact hy i
    rwa [← hiso, ← e] at this
  set y := u - proj H b Ti u with hy
  have hyb : ∀ i, herm H y (b i) = 0 := herm_sub_proj hTi u
  have hv : ∀ i, herm H (s *ᵥ y) (b' i) = 0 := fun i => by
    show herm H (s *ᵥ y) (s *ᵥ b i) = 0
    rw [hiso]; exact hyb i
  have esplit : s *ᵥ u = s *ᵥ proj H b Ti u + s *ᵥ y := by rw [hy, mulVec_sub, add_sub_cancel]
  have h1 : eucl (s *ᵥ proj H b Ti u) ≤ β * (N * (M * eucl u)) := by
    rw [proj, mulVec_mulVec, mul_fam]
    exact eucl_proj_le hH' b b' Ti M β hβ0 hM hβ u
  have hy2 : eucl y ≤ (1 + N * M ^ 2) * eucl u := by
    refine (eucl_sub_le _ _).trans ?_
    have := eucl_proj_le hH' b b Ti M M hM0 hM hM u
    rw [proj]
    have e : M * (N * (M * eucl u)) = N * M ^ 2 * eucl u := by ring
    linarith
  have h2 := sq_le_compl hH hH2 b' Ti (hgram ▸ hTi) hpos' β hβ0 hβ (s *ᵥ y) hv
  rw [hiso] at h2
  have h3 : (herm H y y).re ≤ eucl y ^ 2 := herm_re_le hH' y
  have hA : 0 ≤ 1 + N * β ^ 2 := add_nonneg zero_le_one (mul_nonneg hN0 (sq_nonneg _))
  have hB : 0 ≤ 1 + N * M ^ 2 := add_nonneg zero_le_one (mul_nonneg hN0 (sq_nonneg _))
  have h4 : eucl (s *ᵥ y) ^ 2 ≤ ((1 + N * β ^ 2) * ((1 + N * M ^ 2) * eucl u)) ^ 2 := by
    calc eucl (s *ᵥ y) ^ 2 ≤ (1 + N * β ^ 2) ^ 2 * (herm H y y).re := h2
      _ ≤ (1 + N * β ^ 2) ^ 2 * eucl y ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ ≤ (1 + N * β ^ 2) ^ 2 * ((1 + N * M ^ 2) * eucl u) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (eucl_nonneg _) hy2 2) (sq_nonneg _)
      _ = _ := by ring
  have h5 : eucl (s *ᵥ y) ≤ (1 + N * β ^ 2) * ((1 + N * M ^ 2) * eucl u) :=
    (pow_le_pow_iff_left₀ (eucl_nonneg _) (mul_nonneg hA (mul_nonneg hB (eucl_nonneg _))) two_ne_zero).1 h4
  rw [esplit]
  refine (eucl_add_le _ _).trans ?_
  have hu0 := eucl_nonneg u
  have hb2 : β ≤ β ^ 2 := by nlinarith
  have hb3 : 1 + N * β ^ 2 ≤ (1 + N) * β ^ 2 := by nlinarith
  have e1 : β * (N * (M * eucl u)) ≤ β ^ 2 * (N * (M * eucl u)) :=
    mul_le_mul_of_nonneg_right hb2 (mul_nonneg hN0 (mul_nonneg hM0 hu0))
  have e2 : (1 + N * β ^ 2) * ((1 + N * M ^ 2) * eucl u) ≤ ((1 + N) * β ^ 2) * ((1 + N * M ^ 2) * eucl u) :=
    mul_le_mul_of_nonneg_right hb3 (mul_nonneg hB hu0)
  have e3 : β ^ 2 * (N * (M * eucl u)) + ((1 + N) * β ^ 2) * ((1 + N * M ^ 2) * eucl u) =
      (N * M + (1 + N) * (1 + N * M ^ 2)) * β ^ 2 * eucl u := by ring
  linarith
end GlobalTheory.SgInf.IsomBound
