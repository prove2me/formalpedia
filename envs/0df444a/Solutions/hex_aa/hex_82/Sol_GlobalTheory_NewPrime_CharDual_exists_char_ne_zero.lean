-- Prove2me | solution 1 for GlobalTheory.NewPrime.CharDual.exists_char_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:03:58.657957+00:00
-- url     : https://prove2.me/submissions/1e7adcc5-cbd9-4112-8f50-da55bac790a5

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_9f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerfectPairingFiniteModuleRowsCriterion
import Theorems.hex_d1.hex_8d.Thm_GlobalTheory_ZModPerp_exists_dual_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun
  GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.CharDual
namespace GlobalTheory.NewPrime.CharDual
theorem _root_.solution (n : ℕ) (hn : n ≠ 0) {G : Type} [AddCommGroup G]
    (hG : ∀ g : G, n • g = 0) {g : G} (hg : g ≠ 0) : ∃ φ : G →+ ZMod n, φ g ≠ 0 := by
  haveI : NeZero n := ⟨hn⟩
  letI : Module (ZMod n) G := AddCommGroup.zmodModule hG
  obtain ⟨f, hf⟩ := GlobalTheory.ZModPerp.exists_dual_ne_zero (n := n) hg
  exact ⟨f.toAddMonoidHom, hf⟩
end GlobalTheory.NewPrime.CharDual
