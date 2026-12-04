-- Prove2me | solution 1 for GlobalTheory.KappaPowMod.kappa_pow_mod1All
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:57:20.823328+00:00
-- url     : https://prove2.me/submissions/96453d5d-1fa1-4d6b-ac1f-985138d48f50

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_a7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaProductPowAlgebraicModulusOneAll
import Theorems.hex_47.hex_12.Thm_GlobalTheory_KappaPowMod_algebraicModulusOneAll_one
import Theorems.hex_f2.hex_f1.Thm_GlobalTheory_KappaPowMod_algebraicModulusOneAll_mul
import Theorems.hex_b7.hex_de.Thm_GlobalTheory_KappaPowMod_algebraicModulusOneAll_pow
import Theorems.hex_71.hex_d0.Thm_GlobalTheory_KappaPowMod_algebraicModulusOneAll_zpow
import Theorems.hex_ec.hex_ff.Thm_GlobalTheory_KappaPowMod_splitPrime_rootChoice_algebraicModulusOneAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
noncomputable section
open GlobalTheory GlobalTheory.KappaPowMod
namespace GlobalTheory.KappaPowMod
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (m : ℕ),
    StandardLatticesGL3.Mod1All (B.kappa ^ m) := by
  intro D cc δ B m
  refine algebraicModulusOneAll_pow ?_ m
  show StandardLatticesGL3.Mod1All (∏ᶠ p : {p : ℕ // p.Prime ∧ SplitK D p}, B.kc.rt p ^ (-(B.kc.yP p)))
  exact finprod_induction StandardLatticesGL3.Mod1All algebraicModulusOneAll_one (fun _ _ => algebraicModulusOneAll_mul)
    fun p => algebraicModulusOneAll_zpow (splitPrime_rootChoice_algebraicModulusOneAll B.kc p p.2.1 p.2.2) _
end GlobalTheory.KappaPowMod
