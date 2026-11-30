-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.positiveRealPartJointInverseClockExponentV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T04:59:29.430566+00:00
-- url     : https://prove2.me/submissions/f3ed9d1d-05be-4737-9f1f-1c041e4bfe65

import Mathlib
import Theorems.hex_11.hex_88.Thm_Kyprianou_Ch06_Bridges_positiveComplexInverseClockTimeExponentV2
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A positive real time discount keeps the complex joint exponent in the open right half-plane. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (p : Real) (hp : 0 < p) (alpha beta k0 kb : Complex)
    (ha : 0 ≤ alpha.re) (hb : 0 ≤ beta.re)
    (hK0 : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:Complex) else Complex.exp (-(p:Complex)*↑((tau.untopD 0:NNReal):Real)) ∂P) =
      Complex.exp (-↑(s:Real)*k0))
    (hKB : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:Complex) else Complex.exp (-((p:Complex)+alpha)*↑((tau.untopD 0:NNReal):Real) -
          beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P) =
      Complex.exp (-↑(s:Real)*kb)) :
    0 < kb.re := by
  have hmono := hL.2.2.2.1.mono (fun _ hw => hw.2.1)
  obtain ⟨hk0,hkpos⟩ := Bridges.positiveComplexInverseClockTimeExponentV2 P L hmono p hp k0 hK0
  let f (w : Omega) : Complex := let tau := inverseLocalTime L 1 w
    if tau = ⊤ then 0 else Complex.exp (-((p:Complex)+alpha)*↑((tau.untopD 0:NNReal):Real) -
      beta*↑(runningMaximum X (tau.untopD 0) w))
  let g (w : Omega) : Real := let tau := inverseLocalTime L 1 w
    if tau = ⊤ then 0 else Real.exp (-p*((tau.untopD 0:NNReal):Real))
  have hf : (∫ w, f w ∂P) = Complex.exp (-kb) := by simpa [f] using hKB 1
  have hgC : (∫ w, (g w:Complex) ∂P) = Complex.exp (-k0) := by
    have hk := hK0 1
    simp only [NNReal.coe_one,Complex.ofReal_one,neg_mul,one_mul] at hk
    rw [← hk]
    apply integral_congr_ae
    filter_upwards with w
    dsimp [g]
    split_ifs <;> simp [Complex.ofReal_exp]
  have hg : (∫ w, g w ∂P) = Real.exp (-k0.re) := by
    have hi : (∫ w, (g w:Complex) ∂P) = Complex.ofReal (∫ w, g w ∂P) := integral_ofReal
    rw [hi,hk0,← Complex.ofReal_neg,← Complex.ofReal_exp] at hgC
    exact Complex.ofReal_injective hgC
  have hfi : Integrable f P := by
    by_contra hn
    rw [integral_undef hn] at hf
    exact Complex.exp_ne_zero _ hf.symm
  have hgi : Integrable g P := by
    by_contra hn
    rw [integral_undef hn] at hg
    exact (Real.exp_pos _).ne' hg.symm
  have hbound : ∀ᵐ w ∂P, ‖f w‖ ≤ g w := by
    filter_upwards [Bridges.genericCadlag P X hX.2.2.2.2,hX.2.1] with w hc hz
    dsimp [f,g]
    split_ifs with ht
    · simp
    · rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hbd := Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun s => X s w) hc 1
        ((inverseLocalTime L 1 w).untopD 0)
      have hn : 0 ≤ runningMaximum X ((inverseLocalTime L 1 w).untopD 0) w := by
        rw [runningMaximum,← hz]
        exact le_csSup (by simpa using hbd) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
      simp [Complex.sub_re,Complex.mul_re]
      linarith [mul_nonneg ha (NNReal.coe_nonneg ((inverseLocalTime L 1 w).untopD 0)),mul_nonneg hb hn]
  have h := (norm_integral_le_integral_norm f).trans (integral_mono_ae hfi.norm hgi hbound)
  rw [hf,hg,Complex.norm_exp,Complex.neg_re,Real.exp_le_exp] at h
  linarith
