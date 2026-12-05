-- Prove2me | solution 1 for GlobalTheory.Unfold.InnerLoc.phiG_surj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:14:32.110622+00:00
-- url     : https://prove2.me/submissions/a5252f5e-17e0-48e8-8721-5fc98ee06399

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
import Theorems.hex_85.hex_15.Thm_GlobalTheory_Unfold_InnerLoc_phiG_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.InnerLoc
variable {D : D7}
theorem solution {T : D.host.E} (G : LFlag (VS D) D.R.rS T) : LinearMap.range (phiG G) = ⊤ := by
  by_contra hne
  obtain ⟨μ, hμ0, hμ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set m : Fin D.R.rS → D.host.E := fun a => μ (fun j => if a = j then 1 else 0) with hm
  have key : ∀ x, (VS D).hT (∑ a, star (m a) • G.fl.e a) x = 0 := by
    intro x
    have h1 := hμ (LinearMap.mem_range_self (phiG G) x)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ μ] at h1
    rw [map_sum, LinearMap.sum_apply, ← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, star_star, smul_eq_mul, smul_eq_mul,
      phiG_apply, mul_comm]
  have h0 := (VS D).nondeg.1 _ key
  have hc := Fintype.linearIndependent_iff.1 G.fl.e_indep _ h0
  apply hμ0
  apply LinearMap.ext
  intro v
  rw [LinearMap.pi_apply_eq_sum_univ μ v, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have : m a = 0 := star_eq_zero.1 (hc a)
  rw [hm] at this
  simp only at this
  rw [this, smul_zero]
