-- Prove2me | solution 1 for CVQKD.Components.displacedThermalOperator_eigen
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:40.554018+00:00
-- url     : https://prove2.me/submissions/148787f5-384d-4a33-bbd0-7cec6a00e3a6

import Definitions.hex_2a.hex_2f.Def_CVQKD_Components_OneModeDisplacedThermal
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_7b.hex_8b.Thm_CVQKD_Components_thermalOperator_eigen

noncomputable section

section
/-! The full off-diagonal kernel and eigenvectors of the constructed displaced
thermal operator. Identification with the actual conditional state is separate. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem displacedThermalOperator_apply (r : ℝ) (m : ℂ) (x : Space (Fin 1)) :
    operator (displacedThermalOperator r m) x =
      displacement m (operator (thermalOperator r) ((displacement m).symm x)) := by
  rw [displacedThermalOperator, sandwichMap_operator, sandwich]
  change (displacement m : Space (Fin 1) →L[ℂ] Space (Fin 1))
    (operator (thermalOperator r)
      ((displacement m : Space (Fin 1) →L[ℂ] Space (Fin 1)).adjoint x)) = _
  rw [(displacement m).adjoint_eq_symm]
  rfl
end CVQKD.Components
end

/-! The full off-diagonal kernel and eigenvectors of the constructed displaced
thermal operator. Identification with the actual conditional state is separate. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m : ℂ) (k : ℕ) : operator (displacedThermalOperator r m) (displacement m (oneModeBasis k)) =
      (thermalWeight r k : ℂ) • displacement m (oneModeBasis k) := by
  rw [displacedThermalOperator_apply, (displacement m).symm_apply_apply,
    thermalOperator_eigen hr0 hr1, map_smul]
