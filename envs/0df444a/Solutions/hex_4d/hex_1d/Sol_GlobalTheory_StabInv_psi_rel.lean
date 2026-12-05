-- Prove2me | solution 1 for GlobalTheory.StabInv.psi_rel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:49:57.945567+00:00
-- url     : https://prove2.me/submissions/153d4db1-dba5-4b66-97a6-de62b5e62fbd

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Definitions.hex_23.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRelAtPt
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_65.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellRep
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UMatMulLoc
import Theorems.hex_ff.hex_8f.Thm_P2M_PI_AmpRootCommon_pt__invol_817c08619e32
import Theorems.hex_bc.hex_72.Thm_P2M_PI_AmpRootCommon_pt__ne_1da47916dca9
import Theorems.hex_4f.hex_8f.Thm_PI_AmpRelAtPt_ell_eq
import Theorems.hex_66.hex_9c.Thm_PI_AmpRootCommon_flagMat_diag
import Theorems.hex_ba.hex_93.Thm_PI_AmpRootCommon_flagMat_upper
import Theorems.hex_5c.hex_32.Thm_PI_AmpRootCommon_flag_rel
import Theorems.hex_c9.hex_ca.Thm_PI_AmpRootCommon_pt_adj
import Theorems.hex_f2.hex_6a.Thm_PI_AmpRootCommon_sum_super
import Theorems.hex_7f.hex_2d.Thm_PI_AmpRootCommon_zhat_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StabInv
open Formalism.QuantumDeterminants PI.AmpRootCommon PI.AmpRelAtPt
variable {k r : ℕ}
theorem solution (z z' : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hz' : inWb k r z') (c : ℂ) (hc : star c = c)
    (p : Point ℂ (r + 1)) (g₀ : MatKR k r) (hg : g₀ ∈ UH (Hpk k r)) (hZ : ZhatO k r z z' g₀ = ptMat p)
    (a : MatKR k r) (ha : a ∈ RStab k r g₀) : psi k r z c a = psi k r z' c (g₀⁻¹ * a * g₀) := by
  have ha' : a ∈ Nset k r ∧ g₀⁻¹ * a * g₀ ∈ Nset k r := ha
  have hsum := sum_super (ptσ_invol p) (zhat_pt hZ) (ptζ_ne p) (fun i i1 h => pt_adj p i i1 h)
    (flagMat_upper (z := z) ha'.1) (flagMat_diag ha'.1) (flagMat_upper (z := z') ha'.2)
    (flagMat_diag ha'.2) (flag_rel hz hz' hg ha)
  have hell : ell k r z' (g₀⁻¹ * a * g₀) = star (ell k r z a) := by
    rw [ell_eq, ell_eq, hsum]
  have hcim : c.im = 0 := Complex.conj_eq_iff_im.mp hc
  have hre : (c * star (ell k r z a)).re = (c * ell k r z a).re := by
    simp [Complex.mul_re, hcim]
  simp only [Formalism.QuantumDeterminants.psi, hell, hre]
