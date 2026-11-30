-- Prove2me | solution 1 for GlobalTheory.SUVol.TamModel.sEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:00:25.093257+00:00
-- url     : https://prove2.me/submissions/60c22645-faba-4dee-9070-6e8f718e5a39

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_39.hex_b7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PosOfTorusNoLe
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
import Theorems.hex_63.hex_2b.Thm_GlobalTheory_UCls_Model_isKM_inv
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_UCls_Model_isUA_inv
import Theorems.hex_92.hex_fb.Thm_GlobalTheory_UCls_Model_one_tmul_injective
import Theorems.hex_ca.hex_0e.Thm_GlobalTheory_UCls_Model_ratM_det
import Theorems.hex_fc.hex_86.Thm_GlobalTheory_UCls_Model_ratM_mul
import Theorems.hex_e0.hex_8c.Thm_GlobalTheory_UCls_Model_ratM_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.TamModel
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.UCls.Model GlobalTheory.SUVol
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Up.Definite
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.SUVol.TamModel
theorem _root_.solution {G : Matrix (Fin r) (Fin r) E} {L : Set (Fin r → E)} {M : ℕ} {a b}
    (h : SEquiv G L M a b) : SEquiv G L M b a := by
  obtain ⟨γ, hγ, k, hk, hkd, rfl⟩ := h
  have hd1 : γ.det = 1 := by
    have h1 := hγ.2
    rw [ratM_det] at h1
    exact one_tmul_injective (F := maximalRealSubfield E) h1
  have hd : IsUnit γ.det := hd1 ▸ isUnit_one
  have hi : ratM (maximalRealSubfield E) γ⁻¹ * ratM (maximalRealSubfield E) γ = 1 := by
    rw [← SUVol.ratM_mul, nonsing_inv_mul γ hd, SUVol.ratM_one]
  refine ⟨γ⁻¹, ⟨by rw [← inv_eq_left_inv hi]; exact isUA_inv _ G hγ.1, ?_⟩, k⁻¹, isKM_inv _ G L M hk, ?_, ?_⟩
  · have := congrArg det hi
    rwa [det_mul, hγ.2, mul_one, det_one] at this
  · have := congrArg det (nonsing_inv_mul k hk.1.1)
    rwa [det_mul, hkd, mul_one, det_one] at this
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv k hk.1.1, Matrix.mul_one, ← Matrix.mul_assoc, hi,
      Matrix.one_mul]
end GlobalTheory.SUVol.TamModel
