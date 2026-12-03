-- Prove2me | solution 1 for Formalism.MainNotions.N.KLift.liftCol_eve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:53:33.521532+00:00
-- url     : https://prove2.me/submissions/1dbb261c-c7f3-4f72-be10-8ad04978a45e

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
import Theorems.hex_f0.hex_78.Thm_Formalism_MainNotions_N_KLift_mkK_inj
import Theorems.hex_c2.hex_8e.Thm_Formalism_MainNotions_N_KLift_mkK_span
import Theorems.hex_18.hex_1d.Thm_Formalism_MainNotions_N_KLift_lift_integral_column
import Theorems.hex_bd.hex_b8.Thm_Formalism_MainNotions_N_KHf_liftK_equiv
import Theorems.hex_5d.hex_e5.Thm_Formalism_MainNotions_N_KHf_liftK_mkK
import Theorems.hex_81.hex_28.Thm_Formalism_MainNotions_N_KHf_locRep_mkK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r' : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
namespace Formalism.MainNotions.N.KLift
theorem _root_.solution (eR : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (hA : TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc eR) (hG : K.SelfGood i)
    {Pe L V : Type} [AddCommGroup Pe] [Module R' Pe] [Module (D.nd.O i) Pe] [SMulCommClass R' (D.nd.O i) Pe]
    [Module.Finite (D.nd.O i) Pe] [Module.Free (D.nd.O i) Pe]
    [AddCommGroup L] [Module R' L] [Module (D.nd.O i) L] [SMulCommClass R' (D.nd.O i) L]
    [Module.Finite (D.nd.O i) L] [Module.Free (D.nd.O i) L]
    [AddCommGroup V] [Module R' V] [Module (D.nd.O i) V] [Module (FractionRing (D.nd.O i)) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V] [SMulCommClass R' (FractionRing (D.nd.O i)) V]
    (ince : Pe →ₗ[R'] R') (v₁ : L) (eve : Pe →ₗ[D.nd.O i] L) (heve : ∀ a, eve a = ince a • v₁)
    (hevs : Function.Surjective eve)
    (iL : L →ₗ[D.nd.O i] V) (hiL : Function.Injective iL) (hiLeq : ∀ (a : R') m, iL (a • m) = a • iL m)
    (hspL : ∀ v : V, ∃ c : D.nd.O i, c ≠ 0 ∧ ∃ m, iL m = c • v)
    (hemb : ∀ l, EmbAt i dc r (hnCol i dc l)
      (locRep (resRep (uRep (D.nd.O i) (M := Pe) r' χ) (Γn i dc (K.colIdx i dc l)))))
    (hMs : ∀ l, MsCont i dc r (hnCol i dc l)) :
    LiftCol i dc (Hfe₁ i dc r' χ) (Ff i dc r' χ iL)
      (fun l => Formalism.RepresentationBoundsCohomology.JL.mapH1 _ _ eve (Formalism.RepresentationBoundsCohomology.JL.ev_equiv r' χ (Γn i dc (K.colIdx i dc l)) ince v₁ eve heve))
      (fun n => eR (K.plOf i dc n)) := by
  haveI := smulComm_O i (A := R') (V := V)
  intro l
  have hQ : ∀ (γ : ↥(Γn i dc (K.colIdx i dc l))) m,
      iL (resRep (uRep (D.nd.O i) (M := L) r' χ) (Γn i dc (K.colIdx i dc l)) γ m) =
        resRep (uRep (D.nd.O i) (M := V) r' χ) (Γn i dc (K.colIdx i dc l)) γ (iL m) :=
    fun γ m => hiLeq _ m
  have hev := Formalism.RepresentationBoundsCohomology.JL.ev_equiv r' χ (Γn i dc (K.colIdx i dc l)) ince v₁ eve heve
  exact lift_integral_column i dc r eR hA hG (hnCol i dc l) (hcCol i dc l)
    (ρVP := locRep (resRep (uRep (D.nd.O i) (M := Pe) r' χ) (Γn i dc (K.colIdx i dc l))))
    (ρVQ := resRep (uRep (D.nd.O i) (M := V) r' χ) (Γn i dc (K.colIdx i dc l)))
    (jP := mkK) (jQ := iL) mkK_inj hiL (fun γ m => (locRep_mkK _ γ m).symm) hQ mkK_span hspL
    (f0 := liftK (iL ∘ₗ eve))
    (liftK_equiv _ _ (iL ∘ₗ eve) (fun γ m => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hev, hQ]))
    (fun m => liftK_mkK _ m) hev hevs (hemb l) (hMs l)
end Formalism.MainNotions.N.KLift
