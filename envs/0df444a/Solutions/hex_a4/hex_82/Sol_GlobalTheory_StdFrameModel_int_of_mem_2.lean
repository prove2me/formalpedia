-- Prove2me | solution 2 for GlobalTheory.StdFrameModel.int_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:45:31.521165+00:00
-- url     : https://prove2.me/submissions/c9e17285-f550-47e8-ba94-66a877ec1880

import Mathlib
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Definitions.hex_51.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
import Theorems.hex_01.hex_2a.Thm_GlobalTheory_StdFrameModel_mem_std_lattice_iff_integral_coords
import Theorems.hex_9c.hex_90.Thm_GlobalTheory_StdFrameModel_tmul_mem
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.principalLevelFrame GlobalTheory.StdFrame
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.StdFrameModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.StdFrame.instCMHostS
variable {D : D7}
namespace GlobalTheory.StdFrameModel
theorem _root_.solution {V : HSp D} (h : OrthFrame V) {y : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E}
    (hy : y ∈ latHat D.host.F D.host.E (L0c D V)) (i : Fin V.rank) : sw D (y i) ∈ ReciprocityTheory.Aut.ALint D.host.E := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, x, hx, rfl⟩ := hy
    obtain ⟨o, ho⟩ := Submodule.mem_one.1 ((mem_std_lattice_iff_integral_coords h x).1 hx i)
    have := tmul_mem o ha
    rw [show (o : D.host.E) = x i from ho] at this
    exact this
  | zero => rw [Pi.zero_apply, RingEquiv.map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [Pi.add_apply, RingEquiv.map_add]; exact add_mem hy hz
  | neg y _ hy => rw [Pi.neg_apply, RingEquiv.map_neg]; exact neg_mem hy
end GlobalTheory.StdFrameModel
