-- Prove2me | solution 1 for GlobalTheory.VacCyclic.mem_of_heis_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:09:12.327831+00:00
-- url     : https://prove2.me/submissions/88e84a25-f98d-4834-a2fa-fe92d1ad0049

import Mathlib
import Definitions.hex_f2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsAreGridArrows
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_8d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumMemSpanHeisenbergTranslatesOfNeZero
import Theorems.hex_0a.hex_4f.Thm_GlobalTheory_VacCyclic_psi_ne_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_25.hex_00.Thm_GlobalTheory_IsSaturatedSubmodule_smul_mem_iff
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_62.hex_d9.Thm_GlobalTheory_OrientedHeis_heisO_zero
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacCyclic
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.VacCyclic
theorem _root_.solution {W : Submodule ℂ (WO S T → ℂ)} {f₀ : WO S T → ℂ} {a : WO S T}
    (h : heisO ψ S T (-a) (heisO ψ S T a f₀) ∈ W) : f₀ ∈ W := by
  rw [GlobalTheory.LatVac.heisO_heisO, neg_add_cancel, GlobalTheory.LatVac.heisO_zero] at h
  exact (W.smul_mem_iff (psi_ne_zero ψ _)).1 h
end GlobalTheory.VacCyclic
