-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.finite_twisted_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:38.52721+00:00
-- url     : https://prove2.me/submissions/a64c14f8-8f7c-48a3-9c36-96c54170eb2f

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_8d.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LimitOfFinite
import Definitions.hex_ae.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsCauchyLimit
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Twist_isFiniteQC_twist
import Theorems.hex_2a.hex_18.Thm_GlobalTheory_restrictGlobal_top
import Theorems.hex_6e.hex_34.Thm_P2M_UpperTheory_Reformulated_B_LimitOfFinite_exists_limit_of_finite__77fbe7ded2da
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution {A : Type} [CommRing A] [IsNoetherianRing A] {X : Scheme.{0}}
    [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X)
    (hH : GlobalTheory.IsAmpleLB H) {P : X.Modules} (hP : IsCoherent P) (n : ℤ)
    [Module A Γ(GlobalTheory.twistZ P H n, ⊤)]
    (hs : ∀ (a : A) (x : Γ(GlobalTheory.twistZ P H n, ⊤)), a • x = algebraMap A Γ(X, ⊤) a • x) :
    Module.Finite A Γ(GlobalTheory.twistZ P H n, ⊤) := by
  haveI : GlobalTheory.QCoh.IsFiniteQC P := ⟨hP.1, hP.2⟩
  haveI : GlobalTheory.QCoh.IsFiniteQC (GlobalTheory.twistZ P H n) :=
    GlobalTheory.Twist.isFiniteQC_twist (F := P) (GlobalTheory.Twist.isLB_lbZPow hH.isLB n)
  have h0 : Module.Finite A (GlobalTheory.coh (GlobalTheory.twistZ P H n) 0) :=
    GlobalTheory.IsAmpleLB.finite_coh (R := A) (f := X ↘ Spec (.of A)) (fun _ => rfl) _ hH 0
  exact Module.Finite.equiv ((GlobalTheory.cohOn.zeroEquiv A (GlobalTheory.twistZ P H n) ⊤).trans
    (GlobalTheory.sectionsOn.equivOfSMul A (GlobalTheory.twistZ P H n) ⊤ fun a x => by
      rw [hs, GlobalTheory.restrictGlobal_top]))
end GlobalTheory.CompanionTheory.GE
