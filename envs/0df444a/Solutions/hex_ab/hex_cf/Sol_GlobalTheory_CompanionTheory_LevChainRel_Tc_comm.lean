-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevChainRel.Tc_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:40:22.810698+00:00
-- url     : https://prove2.me/submissions/841b4a91-7dc7-4562-aa8c-a5529312e0e2

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
import Theorems.hex_5e.hex_a4.Thm_GlobalTheory_CompanionTheory_LevChainRel_adLL_comm
import Theorems.hex_83.hex_d3.Thm_GlobalTheory_CompanionTheory_LevChainRel_liftL_mul
import Theorems.hex_65.hex_c1.Thm_GlobalTheory_CompanionTheory_LevChainRel_liftL_sub
import Theorems.hex_bd.hex_d6.Thm_GlobalTheory_CompanionTheory_LevChainRel_liftL_zero
import Theorems.hex_7d.hex_12.Thm_GlobalTheory_CompanionTheory_LevChainRel_liftL_commute_adLL
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_CompanionTheory_LevChainRel_comm_kk
import Theorems.hex_03.hex_ae.Thm_GlobalTheory_CompanionTheory_LevChainRel_xS_comm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.LevChainRel
theorem _root_.solution {lev : Fin n → ℕ} (hm : Monotone lev) {E1 E2 : Fin n → Fin n → Module.End ℂ V} (h : IsPairA E1 E2)
    (s t : Bool) {a b c d : Fin n} (hab : lev a = lev b) (hcd : lev c = lev d) :
    Tc lev E1 E2 s a b * Tc lev E1 E2 t c d - Tc lev E1 E2 t c d * Tc lev E1 E2 s a b =
      (if b = c then Tc lev E1 E2 (xor s t) a d else 0) - (if d = a then Tc lev E1 E2 (xor s t) c b else 0) := by
  unfold GlobalTheory.CompanionTheory.LevChainRel.Tc
  rw [GlobalTheory.CompanionTheory.LevChainRel.comm_kk
      (GlobalTheory.CompanionTheory.LevChainRel.liftL_commute_adLL (GlobalTheory.CompanionTheory.LevChainRel.xS E1 E2 s a b) lev t c d).eq
      (GlobalTheory.CompanionTheory.LevChainRel.liftL_commute_adLL (GlobalTheory.CompanionTheory.LevChainRel.xS E1 E2 t c d) lev s a b).eq,
    ← GlobalTheory.CompanionTheory.LevChainRel.liftL_mul, ← GlobalTheory.CompanionTheory.LevChainRel.liftL_mul, ← GlobalTheory.CompanionTheory.LevChainRel.liftL_sub,
    GlobalTheory.CompanionTheory.LevChainRel.xS_comm h, GlobalTheory.CompanionTheory.LevChainRel.adLL_comm hm s t hab hcd,
    GlobalTheory.CompanionTheory.LevChainRel.liftL_sub]
  split_ifs <;> (try rw [GlobalTheory.CompanionTheory.LevChainRel.liftL_zero]) <;> abel
end GlobalTheory.CompanionTheory.LevChainRel
