-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsWt.PJ_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:31:42.683475+00:00
-- url     : https://prove2.me/submissions/4d875b76-0171-43fe-b3df-1f33e31f3021

import Mathlib
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_88.hex_86.Thm_GlobalTheory_UnipotentUpperMul_isUniUp_mul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MonoidAlgebra Matrix
namespace Formalism.L2.SG.Pf.AllRowsWt
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
section Tor
variable {g : ℕ} [Fact g.Prime] {N : ℕ} (kk s : ℕ) (c : ZMod g)
end Tor
section Conj
variable {g : ℕ} [Fact g.Prime] {N : ℕ} (kk s : ℕ) (c : ZMod g) (hc : c ≠ 0)
include hc
end Conj
section SA
variable {g : ℕ} [Fact g.Prime] {N kk s : ℕ}
private theorem PJ_mul_of_PJ_of_PJ (u v : GL (Fin N) (ZMod g)) (hu : PJ kk s (u : Matrix (Fin N) (Fin N) (ZMod g)))
    (hv : PJ kk s (v : Matrix (Fin N) (Fin N) (ZMod g))) :
    PJ kk s ((u * v : GL (Fin N) (ZMod g)) : Matrix (Fin N) (Fin N) (ZMod g)) := by
  rw [Units.val_mul]
  refine ⟨AllRowsOf.isUniUp_mul hu.1 hv.1, fun a ha hb => ?_⟩
  rw [AllRowsOf.entN_mul_add hu.1 hv.1 hb (fun j hj1 hj2 => hv.2 j (by omega) hj2), hu.2 a ha hb,
    hv.2 a ha hb, add_zero]
end SA
section Wt
variable {g : ℕ} [Fact g.Prime] {N kk s : ℕ}
end Wt
end Formalism.L2.SG.Pf.AllRowsWt
end
end

set_option autoImplicit false
noncomputable section
open MonoidAlgebra Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsWt
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {g : ℕ} [Fact g.Prime] {N kk s : ℕ}
namespace Formalism.L2.SG.Pf.AllRowsWt
theorem _root_.solution (v : GL (Fin N) (ZMod g)) (h : PJ kk s (v : Matrix (Fin N) (Fin N) (ZMod g))) (n : ℕ) :
    PJ kk s ((v ^ n : GL (Fin N) (ZMod g)) : Matrix (Fin N) (Fin N) (ZMod g)) := by
  induction n with
  | zero =>
    rw [pow_zero, Units.val_one]
    refine ⟨fun a b => ⟨fun hab => ?_, fun hab => ?_⟩, fun a ha hb => AllRowsOf.entN_one_ne' (by omega)⟩
    · exact Matrix.one_apply_ne (ne_of_gt hab)
    · rw [hab, Matrix.one_apply_eq]
  | succ n ih =>
    rw [pow_succ]
    exact PJ_mul_of_PJ_of_PJ _ _ ih h
end Formalism.L2.SG.Pf.AllRowsWt
