-- Prove2me | solution 1 for CVQKD.Operator.truncatedDomain_subset_matrixBall
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:26.539349+00:00
-- url     : https://prove2.me/submissions/3919ca09-586b-4983-9727-53b301a5cd92

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution {η : ℝ} (hη : η < 1) :
    truncatedDomain η ⊆ matrixBall := by
  intro A hA
  have hpos : (((1 - η : ℝ) : ℂ) • (1 : ParameterMatrix)).PosDef :=
    Matrix.PosDef.one.smul (show (0 : ℂ) < ((1-η:ℝ):ℂ) by exact_mod_cast sub_pos.mpr hη)
  have hp := hpos.add_posSemidef hA
  change (1 - A * A.conjTranspose).PosDef
  convert hp using 1
  simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  abel
