-- Prove2me | solution 3 for GlobalTheory.NewPrime.CharDual.charModule_smul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:04.516881+00:00
-- url     : https://prove2.me/submissions/32034521-6315-491d-9ad9-3efaeb3d1a57

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_9f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerfectPairingFiniteModuleRowsCriterion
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
variable (A : Type) [CommRing A] (n : ℕ)
theorem solution (a : A) (φ : A →+ ZMod n) (b : A) :
    (@HSMul.hSMul A (A →+ ZMod n) (A →+ ZMod n)
      (@instHSMul A (A →+ ZMod n) (charModule A n).toSMul) a φ) b = φ (a * b) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold HSMul.hSMul; try unfold ZMod; try unfold instHSMul; first | rfl | simp_all | ring | omega | grind | aesop)
