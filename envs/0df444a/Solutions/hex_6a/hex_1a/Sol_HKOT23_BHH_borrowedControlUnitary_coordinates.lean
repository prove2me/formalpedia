-- Prove2me | solution 1 for HKOT23.BHH.borrowedControlUnitary_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:47.895247+00:00
-- url     : https://prove2.me/submissions/a3f134a3-3dd4-475e-8b62-dbe35cdef84a

import Definitions.hex_d1.hex_3f.Def_HKOT23Verified_HKOT23BarencoRegisterCoordinates
import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives

namespace HKOT23.BHH





theorem barencoRegisterEquiv_symm_inl (n : ℕ) (r : Qubits n) (t : Bool) :
    (barencoRegisterEquiv n).symm (r,Sum.inl t)=Fin.cons t (Fin.cons false r) := rfl

theorem barencoRegisterEquiv_symm_inr (n : ℕ) (r : Qubits n) (t : Bool) :
    (barencoRegisterEquiv n).symm (r,Sum.inr t)=Fin.cons t (Fin.cons true r) := rfl

theorem twoHead_rest_iff {n : ℕ} (x y : Qubits (n+2)) :
    (∀ a : Fin (n+2),a ≠ 1 → a ≠ 0 → x a=y a) ↔ Fin.tail (Fin.tail x)=Fin.tail (Fin.tail y) := by
  constructor
  · intro h
    funext a
    exact h a.succ.succ (by intro h; have := congrArg Fin.val h; simp at this)
      (by intro h; have := congrArg Fin.val h; simp at this)
  · intro h a
    refine Fin.cases ?_ (fun a => ?_) a
    · intro _ h0
      exact False.elim (h0 rfl)
    · refine Fin.cases ?_ (fun a => ?_) a
      · intro h1 _
        exact False.elim (h1 rfl)
      · intro _ _
        exact congrFun h a















end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (n : ℕ) (V : Matrix.unitaryGroup Bool ℂ) :
    (HKOT23.BHH.borrowedControlUnitary n V).val.submatrix (HKOT23.BHH.barencoRegisterEquiv n).symm
      (HKOT23.BHH.barencoRegisterEquiv n).symm=
      HKOT23.BHH.blockDiagonalMatrix (fun _ : Qubits n => Matrix.fromBlocks (1:Matrix Bool Bool ℂ) 0 0 V.val) := by
  classical
  ext ⟨r,s⟩ ⟨r',s'⟩
  change embedOp (ctrlGate1App V.val V.property (1:Fin (n+2)) 0 (Fin.zero_ne_one' (n := n+1)).symm).gate.mat
    (ctrlGate1App V.val V.property (1:Fin (n+2)) 0 (Fin.zero_ne_one' (n := n+1)).symm).wires
      ((HKOT23.BHH.barencoRegisterEquiv n).symm (r,s)) ((HKOT23.BHH.barencoRegisterEquiv n).symm (r',s'))=_
  dsimp only [ctrlGate1App]
  rw [embedOp_gate2App_entry]
  simp only [HKOT23.BHH.twoHead_rest_iff]
  cases s <;> cases s' <;>
    simp [HKOT23.BHH.barencoRegisterEquiv_symm_inl,HKOT23.BHH.barencoRegisterEquiv_symm_inr,controlled,
      HKOT23.BHH.blockDiagonalMatrix,Matrix.fromBlocks,Matrix.one_apply]
