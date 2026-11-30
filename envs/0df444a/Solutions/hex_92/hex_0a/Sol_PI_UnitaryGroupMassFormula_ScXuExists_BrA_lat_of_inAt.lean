-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScXuExists.BrA.lat_of_inAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:07:15.406102+00:00
-- url     : https://prove2.me/submissions/606bfd5e-b0b9-4dfe-b69c-20e77e656658

import Definitions.hex_9c.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_SecondCoordinateVectorMemSpan
import Definitions.hex_42.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_LocalDataSatisfyLinearHypotheses
import Theorems.hex_83.hex_cf.Thm_P2M_PI_UnitaryGroupMassFormula_ScXuExists_vecV_smul__5475ffa01793
import Theorems.hex_a4.hex_df.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_cancel_nat
import Theorems.hex_69.hex_07.Thm_PI_UnitaryGroupMassFormula_ScXuExists_Gl_not_mem_of_coprime
import Theorems.hex_e8.hex_d3.Thm_PI_UnitaryGroupMassFormula_ScXuExists_Gl_val_nat
import Theorems.hex_30.hex_82.Thm_PI_UnitaryGroupMassFormula_ScXuExists_psiV_natCast
import Theorems.hex_82.hex_94.Thm_PI_UnitaryGroupMassFormula_ScXuExists_vecV_mL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScXuExists PI.UnitaryGroupMassFormula.ScXuExists.BrA
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix PI.UnitaryGroupMassFormula.AdIndexEq PI.UnitaryGroupMassFormula.ScXuExists
open scoped TensorProduct
open Formalism.MainNotions.S PI.ScRefExists
namespace PI.UnitaryGroupMassFormula.ScXuExists.BrA
theorem _root_.solution (I : AutInst) (v : HeightOneSpectrum (𝓞 I.F)) {g : ℕ} (hv : (g : 𝓞 I.F) ∈ v.asIdeal)
    (x : VA I) (hx : InAt I g 1 x) :
    PI.FinKW.vecV I v x ∈ Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E)) := by
  obtain ⟨c, hc, hcx⟩ := hx
  obtain ⟨w, hw, hweq⟩ := vecV_mL I v 1 _ hcx
  have hval := Gl.val_nat I.F v c (Gl.not_mem_of_coprime v hc hv)
  apply PI.UnitaryGroupMassFormula.AdIndexEq.cancel_nat v hval
  have h1 : c • PI.FinKW.vecV I v x = w := by
    rw [← Nat.cast_smul_eq_nsmul (RV I v), ← psiV_natCast I v c, ← vecV_smul', hweq, Nat.cast_one, one_smul]
  rw [h1]
  exact hw
end PI.UnitaryGroupMassFormula.ScXuExists.BrA
