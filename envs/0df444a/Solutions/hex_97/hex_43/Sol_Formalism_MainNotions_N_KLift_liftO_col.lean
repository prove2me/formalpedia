-- Prove2me | solution 1 for Formalism.MainNotions.N.KLift.liftO_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:49:40.556152+00:00
-- url     : https://prove2.me/submissions/cb8f9a4d-3a5d-487f-a56f-71ba85cef6ea

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
import Theorems.hex_16.hex_c9.Thm_Formalism_MainNotions_N_KLift_liftO_of_liftAt
import Theorems.hex_c4.hex_ed.Thm_Formalism_MainNotions_N_KLift_finite_classes_local_eq
import Theorems.hex_d9.hex_c6.Thm_Formalism_MainNotions_N_KLift_heO_br
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p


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
namespace Formalism.MainNotions.N.KLift
theorem _root_.solution (eR : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (hA : TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc eR) (hG : K.SelfGood i)
    {n : ℕ} (hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)) (hc : K.plOf i dc n ∈ dc.col)
    {P Q VP VQ : Type} [AddCommGroup P] [Module (D.nd.O i) P] [AddCommGroup Q] [Module (D.nd.O i) Q]
    [AddCommGroup VP] [Module (FractionRing (D.nd.O i)) VP] [Module (D.nd.O i) VP]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) VP]
    [AddCommGroup VQ] [Module (FractionRing (D.nd.O i)) VQ] [Module (D.nd.O i) VQ]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) VQ]
    [Module.Finite (D.nd.O i) P] [Module.Free (D.nd.O i) P] [Module.Finite (D.nd.O i) Q] [Module.Free (D.nd.O i) Q]
    {ρP : Representation (D.nd.O i) ↥(Γn i dc n) P} {ρQ : Representation (D.nd.O i) ↥(Γn i dc n) Q}
    {ρVP : Representation (D.nd.O i) ↥(Γn i dc n) VP} {ρVQ : Representation (D.nd.O i) ↥(Γn i dc n) VQ}
    {jP : P →ₗ[D.nd.O i] VP} {jQ : Q →ₗ[D.nd.O i] VQ}
    (hjP : Function.Injective jP) (hjQ : Function.Injective jQ)
    (hjeqP : ∀ γ m, jP (ρP γ m) = ρVP γ (jP m)) (hjeqQ : ∀ γ m, jQ (ρQ γ m) = ρVQ γ (jQ m))
    (hspP : ∀ v : VP, ∃ c : D.nd.O i, c ≠ 0 ∧ ∃ m, jP m = c • v)
    (hspQ : ∀ v : VQ, ∃ c : D.nd.O i, c ≠ 0 ∧ ∃ m, jQ m = c • v)
    {ev : P →ₗ[D.nd.O i] Q} {f0 : VP →ₗ[D.nd.O i] VQ}
    (hf0 : ∀ γ v, f0 (ρVP γ v) = ρVQ γ (f0 v)) (hcomm : ∀ m, f0 (jP m) = jQ (ev m))
    (hev : IsEquivMap ρP ρQ ev) (hevs : Function.Surjective ev)
    (hcP : ∀ x, Continuous fun g => repL (eK (D.nbr i _ hn)) ρVP (Br.iota D.nbr i _ hn) g x)
    (hsP : Formalism.MainNotions.N.IsSubquotOfSums (repL (eK (D.nbr i _ hn)) ρVP (Br.iota D.nbr i _ hn))
      (fun x : D.nd.X i => ⇑(TruncatedSeriesCountingIdentities.locC (TruncatedSeriesCountingIdentities.CoefExt.self i _ hn) (rTwO D.nd i r x)))) :
    Formalism.RepresentationBoundsCohomology.JL.LiftO (D.nd.l i) (finiteClassesCocyclesMap i dc n ρVP ρP jP) (finiteClassesCocyclesMap i dc n ρVQ ρQ jQ)
      (Formalism.RepresentationBoundsCohomology.JL.mapH1 ρP ρQ ev hev) (eR (K.plOf i dc n)) := by
  rw [finite_classes_local_eq i dc hn, finite_classes_local_eq i dc hn]
  have hbij : Function.Bijective (Br.iota D.nbr i _ hn) := (D.nbr i _ hn).e.symm.bijective
  exact liftO_of_liftAt (Br.PD D.loc D.nbr i _ hn) (Br.iota D.nbr i _ hn) (heO_br i dc hn)
    hjP hjQ hjeqP hjeqQ hspP hspQ hf0 hcomm (D.nd.l i) (Br.PD_p D.loc D.nbr i _ hn) hbij hev hevs _ _
    (hA _ hn hc (TruncatedSeriesCountingIdentities.CoefExt.self i _ hn) (hG _ hn)) hcP hsP
end Formalism.MainNotions.N.KLift
