-- Prove2me | solution 1 for YangMills.SpectralAudit.PvmBridge.unboundedIntegral_eq_of_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:52:44.060673+00:00
-- url     : https://prove2.me/submissions/1de1e521-3572-464c-b2a0-0097120acf91

import Definitions.hex_64.hex_07.Def_Spectral_PVM_Unbounded
import Theorems.hex_cc.hex_22.Thm_PVM_integral_sub

open MeasureTheory Set Filter Function Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Bounded spectral integration respects almost-everywhere equality of the
integrand for the scalar measure of the vector on which it acts. -/
private theorem bounded_integral_congr_of_ae_eq [CompleteSpace E]
    (E_pvm : PVM E) (f g : ℝ → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hbddf : ∃ C, ∀ r, ‖f r‖ ≤ C) (hbddg : ∃ C, ∀ r, ‖g r‖ ≤ C)
    (x : E) (hfg : f =ᵐ[E_pvm.scalarMeasure x] g) :
    E_pvm.integral f hf hbddf x = E_pvm.integral g hg hbddg x := by
  obtain ⟨C, hC⟩ := hbddf
  obtain ⟨D, hD⟩ := hbddg
  have hbddsub : ∃ B, ∀ r, ‖(f - g) r‖ ≤ B := by
    refine ⟨C + D, fun r => ?_⟩
    change ‖f r - g r‖ ≤ C + D
    exact (norm_sub_le _ _).trans (add_le_add (hC r) (hD r))
  have hzero : (∫⁻ r, ‖(f - g) r‖₊ ^ 2 ∂(E_pvm.scalarMeasure x)) = 0 := by
    calc
      _ = ∫⁻ _r, (0 : ENNReal) ∂(E_pvm.scalarMeasure x) := by
        apply lintegral_congr_ae
        filter_upwards [hfg] with r hr
        simp [Pi.sub_apply, hr]
      _ = 0 := lintegral_zero
  have hnorm_sq := E_pvm.ofReal_norm_sq_integral (f - g) (hf.sub hg) hbddsub x
  have hsquare : ‖E_pvm.integral (f - g) (hf.sub hg) hbddsub x‖ ^ 2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    exact ENNReal.ofReal_eq_zero.mp (hnorm_sq.trans hzero)
  have hzero_operator : E_pvm.integral (f - g) (hf.sub hg) hbddsub x = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsquare)
  rw [E_pvm.integral_sub f g hf hg ⟨C, hC⟩ ⟨D, hD⟩ hbddsub] at hzero_operator
  exact sub_eq_zero.mp hzero_operator


/-- Almost-everywhere equality identifies two unbounded spectral integrals.
The second vector may be in the square-integrable domain of either integrand;
such membership has the same scalar second-moment criterion. -/
theorem solution [CompleteSpace E]
    (E_pvm : PVM E) (f g : ℝ → ℂ) (hf : Measurable f) (hg : Measurable g)
    (x : E) (hxf : x ∈ (E_pvm.unboundedIntegral f hf).domain)
    (hxg : x ∈ (E_pvm.unboundedIntegral g hg).domain)
    (hfg : f =ᵐ[E_pvm.scalarMeasure x] g) :
    E_pvm.unboundedIntegral f hf ⟨x, hxf⟩ =
      E_pvm.unboundedIntegral g hg ⟨x, hxg⟩ := by
  change Filter.limUnder atTop (fun n : ℕ =>
      E_pvm.integral (PVM.spectralTruncation f n)
        (PVM.spectralTruncation_measurable f hf n) ⟨n, PVM.norm_spectralTruncation_le f n⟩ x) =
    Filter.limUnder atTop (fun n : ℕ =>
      E_pvm.integral (PVM.spectralTruncation g n)
        (PVM.spectralTruncation_measurable g hg n) ⟨n, PVM.norm_spectralTruncation_le g n⟩ x)
  apply congrArg (fun u : ℕ → E => Filter.limUnder atTop u)
  funext n
  apply bounded_integral_congr_of_ae_eq E_pvm
  filter_upwards [hfg] with r hr
  simp only [PVM.spectralTruncation, hr]


