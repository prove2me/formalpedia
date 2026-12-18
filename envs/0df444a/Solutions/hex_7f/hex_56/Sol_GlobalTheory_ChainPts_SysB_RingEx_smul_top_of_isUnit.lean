-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.RingEx.smul_top_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T00:58:18.124591+00:00
-- url     : https://prove2.me/submissions/cef54862-b3a5-4b7e-82fe-9d983b0258c6

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_90.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycPerfd
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDualAndRangeDualMapBaseChange
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyRChainOfIsUnit
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct
open scoped Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingEx
open GlobalTheory.PDivGroup GlobalTheory.RingChain GlobalTheory.PerfdLat GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
namespace GlobalTheory.ChainPts.SysB.RingEx
theorem _root_.solution {A X : Type} [CommRing A] [AddCommGroup X] [Module A X] {a : A} (ha : IsUnit a) :
    a • (⊤ : Submodule A X) = ⊤ := by
  obtain ⟨u, rfl⟩ := ha
  refine eq_top_iff.2 fun x _ => (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨(↑u⁻¹ : A) • x, trivial, ?_⟩
  rw [smul_smul, Units.mul_inv, one_smul]
end GlobalTheory.ChainPts.SysB.RingEx
