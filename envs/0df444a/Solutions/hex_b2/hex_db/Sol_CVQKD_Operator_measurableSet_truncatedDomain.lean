-- Prove2me | solution 1 for CVQKD.Operator.measurableSet_truncatedDomain
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:45.51371+00:00
-- url     : https://prove2.me/submissions/41bd8324-87f9-4ff3-82ea-743cc717869a

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Theorems.hex_38.hex_6a.Thm_HermitianMat_Matrix_PosSemiDef_isClosed

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem isClosed_truncatedDomain (η : ℝ) : IsClosed (truncatedDomain η) := by
  exact HermitianMat.Matrix.PosSemiDef_isClosed.preimage (continuous_const.sub
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose))
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (η : ℝ) : MeasurableSet (truncatedDomain η) :=
  (isClosed_truncatedDomain η).measurableSet
