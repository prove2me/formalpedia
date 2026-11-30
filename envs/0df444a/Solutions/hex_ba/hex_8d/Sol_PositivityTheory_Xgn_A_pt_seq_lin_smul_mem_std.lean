-- Prove2me | solution 1 for PositivityTheory.Xgn.A_pt_seq_lin.smul_mem_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:24:39.532745+00:00
-- url     : https://prove2.me/submissions/f7f79473-e789-451e-946e-4ca86232899b

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_01.hex_9e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPtSeqLin
import Theorems.hex_ba.hex_20.Thm_PositivityTheory_Xgn_A_pt_seq_lin_mem_std
import Theorems.hex_10.hex_8d.Thm_PositivityTheory_Xgn_A_pt_seq_lin_mem_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pt_seq_lin
variable {o C : Type} [CommRing o] [Field C] [Algebra o C]
namespace PositivityTheory.Xgn.A_pt_seq_lin
theorem _root_.solution (R : Subalgebra o C) {m : ℕ} (L : AddSubgroup (Fin m → C)) (w : C)
    (h : mulLat w (stdLat R _) ≤ L) (v : Fin m → C) (hv : v ∈ dotDual R L) :
    w • v ∈ stdLat R (Fin m) := by
  rw [mem_std]
  intro i
  have he : (Pi.single i (1 : C) : Fin m → C) ∈ stdLat R (Fin m) := by
    rw [mem_std]
    intro j
    rw [Pi.single_apply]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  have hwe : w • (Pi.single i (1 : C) : Fin m → C) ∈ L :=
    h (AddSubgroup.mem_map_of_mem (DistribMulAction.toAddMonoidHom (Fin m → C) w) he)
  have hd := (mem_dual R L v).1 hv _ hwe
  have heq : (w • (Pi.single i (1 : C) : Fin m → C)) ⬝ᵥ v = w * v i := by
    rw [smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
  rw [heq] at hd
  simpa [Pi.smul_apply, smul_eq_mul] using hd
end PositivityTheory.Xgn.A_pt_seq_lin
