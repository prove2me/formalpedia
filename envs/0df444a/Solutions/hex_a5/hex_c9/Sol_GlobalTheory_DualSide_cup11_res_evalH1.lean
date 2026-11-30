-- Prove2me | solution 1 for GlobalTheory.DualSide.cup11_res_evalH1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:54:52.657945+00:00
-- url     : https://prove2.me/submissions/0618f23c-69f8-4f06-84e4-8033f0fce8f1

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Theorems.hex_c2.hex_d1.Thm_GlobalTheory_DualSide_cupH11_anticomm
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.DualSide
variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ] {M : Type*} [AddCommGroup M] [Module R M]
variable [TopologicalSpace R] [DiscreteTopology R] [TopologicalSpace M] [DiscreteTopology M]
variable {D : Type*} [Group D] [TopologicalSpace D]
namespace GlobalTheory.DualSide
theorem _root_.solution [TopologicalSpace Γ] (χ : Γ →* Rˣ) (rho : Representation R Γ M)
    (φ : D →* Γ) (hφ : Continuous φ) (h : ContAction (rho.comp φ))
    (h' : ContAction ((twDual χ rho).comp φ)) (x : H1 rho) (y : H1 ((twDual χ rho).comp φ)) :
    cupH1H1TwistedDual χ (twDual χ rho) φ h' (resH1 (twDual χ (twDual χ rho)) φ hφ (evalH1 χ rho x)) y =
      -cupH1H1TwistedDual χ rho φ h y (resH1 rho φ hφ x) := by
  have e := cupH11_anticomm ((twDual χ rho).comp φ) (rho.comp φ) ((charRep χ).comp φ) evalPair.flip
    continuous_of_discreteTopology (fun g y x => evalPair_equiv χ rho (φ g) x y)
    continuous_of_discreteTopology (fun g x y => evalPair_equiv χ rho (φ g) x y) h' h y
    (resH1 rho φ hφ x)
  refine Eq.trans ?_ e
  induction x using Submodule.Quotient.induction_on with | H x =>
  induction y using Submodule.Quotient.induction_on with | H y =>
  rfl
end GlobalTheory.DualSide
