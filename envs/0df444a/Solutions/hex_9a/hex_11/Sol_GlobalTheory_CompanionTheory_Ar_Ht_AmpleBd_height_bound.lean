-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd.height_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:28:27.431269+00:00
-- url     : https://prove2.me/submissions/637daf0a-8848-4793-927f-3b1814405b3d

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBoundStatement
import Definitions.hex_13.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNormStatement
import Definitions.hex_53.hex_25.Def_ReciprocityTheory_SemistableReduction_LogNormCoeffSubLeBlockSphereLogMean
import Definitions.hex_e9.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBounds
import Theorems.hex_24.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_sumHt_nonneg
import Theorems.hex_ba.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_abs_lineHt_le
import Theorems.hex_62.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_sumHt_le
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
namespace GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (d : ℕ), IsArithVar (mCoordIdeal y) d → Birational y → ∀ A : HermLine ι, IsSmoothHerm A → AmpleQ y A.a → (∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], ∀ w ∈ ptsOver L (mCoordIdeal y), -C ≤ lineHt A L w) ∧ ∀ B : HermLine ι, IsSmoothHerm B → ∃ n C : ℝ, 0 ≤ n ∧ ∀ (L : Type) [Field L] [NumberField L], ∀ w ∈ ptsOver L (mCoordIdeal y), |lineHt B L w| ≤ n * lineHt A L w + C := by
  intro K _ ι _ Ω _ y d hv hb A hA ha
  obtain ⟨m, C, hC0, hC⟩ := sumHt_le hv hb A hA ha
  obtain ⟨nA, CA, hnA, hCA, hAle⟩ := abs_lineHt_le A hA
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hsum : ∀ (L : Type) [Field L] [NumberField L], ∀ w ∈ ptsOver L (mCoordIdeal y), sumHt L w ≤ C := by
      intro L _ _ w hw
      simpa using hC L w hw
    refine ⟨⟨nA * C + CA, fun L _ _ w hw => ?_⟩, fun B hB => ?_⟩
    · have h1 := hAle L w hw.1
      have h2 := mul_le_mul_of_nonneg_left (hsum L w hw) hnA
      linarith [neg_abs_le (lineHt A L w)]
    · obtain ⟨n, CB, hn, hCB, hBle⟩ := abs_lineHt_le B hB
      refine ⟨0, n * C + CB, le_rfl, fun L _ _ w hw => ?_⟩
      have h1 := hBle L w hw.1
      have h2 := mul_le_mul_of_nonneg_left (hsum L w hw) hn
      linarith
  · have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    refine ⟨⟨C / m, fun L _ _ w hw => ?_⟩, fun B hB => ?_⟩
    · have h1 := hC L w hw
      have h2 := sumHt_nonneg w hw.1
      rw [neg_le_iff_add_nonneg, ← mul_le_mul_iff_right₀ hmr]
      have h3 : (m : ℝ) * (lineHt A L w + C / m) = m * lineHt A L w + C := by
        field_simp
      rw [mul_zero, h3]
      linarith
    · obtain ⟨n, CB, hn, hCB, hBle⟩ := abs_lineHt_le B hB
      refine ⟨n * m, n * C + CB, mul_nonneg hn hmr.le, fun L _ _ w hw => ?_⟩
      have h1 := hBle L w hw.1
      have h2 := mul_le_mul_of_nonneg_left (hC L w hw) hn
      nlinarith [h1, h2]
end GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
