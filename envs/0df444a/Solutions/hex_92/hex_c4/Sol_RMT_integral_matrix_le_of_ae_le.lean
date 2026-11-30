-- Prove2me | solution 1 for RMT.integral_matrix_le_of_ae_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:17.048146+00:00
-- url     : https://prove2.me/submissions/75b9ec71-d916-4e27-a96f-220cb76e5047

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_90.hex_d1.Thm_Matrix_integral_posSemidef_of_ae


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n : ℕ} {μ : Measure Ω}
    {A B : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA_int : Integrable A μ) (hB_int : Integrable B μ)
    (hle : ∀ᵐ ω ∂μ, A ω ≤ B ω) :
    (∫ ω, A ω ∂μ) ≤ ∫ ω, B ω ∂μ := by
  rw [Matrix.le_iff]
  have hdiff_int : Integrable (fun ω => B ω - A ω) μ := hB_int.sub hA_int
  have hdiff_psd : ∀ᵐ ω ∂μ, (B ω - A ω).PosSemidef :=
    hle.mono fun _ hω => Matrix.le_iff.mp hω
  have hpsd := Matrix.integral_posSemidef_of_ae hdiff_int hdiff_psd
  rwa [integral_sub hB_int hA_int] at hpsd
end RMT
