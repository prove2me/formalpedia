-- Prove2me | solution 1 for GlobalTheory.GalLift.hypConj_of_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:33:12.479221+00:00
-- url     : https://prove2.me/submissions/a360d72e-41f7-42f1-9f0c-3bb91123fbb1

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_cb.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAdjointScalarParts
import Definitions.hex_87.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CircleEqOneIffOfConj
import Theorems.hex_de.hex_ae.Thm_GlobalTheory_GalLift_circle_eq_one_iff_of_conj
import Theorems.hex_9b.hex_a0.Thm_GlobalTheory_GalLift_logHookSum_of_bijective
import Theorems.hex_42.hex_8f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaAdjointScalarOnComponents_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GalLift
namespace GlobalTheory.GalLift
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), R.Char F → ∀ (i : Fin D.R.m), ∀ (σ : D.what₂.LL →+* ℂ), Function.Bijective (lab (D := D) σ) → (∀ ρ, labE σ (lab σ ρ) = tauE D ρ) → logHookSum i (lab σ) = logHookSum i id ∧ ∀ (μ' η' : (AE D)ˣ →* Circle), ChiAt R i σ μ' → IsEtaConj σ R.eta η' → ResEta D η' 1 → (∀ ρ, HasInfExp D η' ρ (1 / 2)) → HypConj R i σ μ' η' := by
  intro D G _ _ Pl0 T0 A Ks _ _ _ R F hC i σ hb hat
  refine ⟨logHookSum_of_bijective i _ hb, fun μ' η' hμ hη hres hinf => ?_⟩
  exact
    { vpos := hC.models.vpos i
      sig := fun ρ => D.sp.W_sigval _ (Nat.le_add_left _ _) i.2 _
      lab_bij := hb
      lab_at := hat
      par := fun ρ => if_pos (hat ρ)
      gap := fun ρ n hn => GlobalTheory.IndefiniteRowSideFullHecke.ThetaAdjointScalarOnComponents.gap (D.hc (lab σ ρ)) i hn
      mu_res := ⟨hres.1, fun η _ a => (hμ.2.1 a).trans (pow_zero _).symm⟩
      mu_inf := hμ.2.2.1
      mu_cond := fun x hx => (hμ.2.2.2.1 x hx.1).elim fun y hy =>
        circle_eq_one_iff_of_conj D.what₂.embLL σ _ _ y hy.1 hy.2
      eta_res := hres
      eta_unr := hη.2.1
      eta_inf := hinf }
end GlobalTheory.GalLift
