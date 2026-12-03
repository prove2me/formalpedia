-- Prove2me | solution 1 for Formalism.MainNotions.N.K.QS.no_fixed_vector_off_z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:44:37.894256+00:00
-- url     : https://prove2.me/submissions/a39ea6f3-c46c-4b02-b93e-8996fca0ce29

import Definitions.hex_a6.hex_e2.Def_Formalism_AdmissibleDesigns_InertiaActsTrivially
import Definitions.hex_cc.hex_01.Def_Formalism_AdmissibleDesigns_CharacterTrivialWhereLattice
import Theorems.hex_f0.hex_ca.Thm_Formalism_MainNotions_N_K_QS_act_eval
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_93.hex_0d.Thm_Formalism_MainNotions_N_Inst_exists_nonfixed_twisted_vector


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
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.QS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
namespace Formalism.MainNotions.N.K.QS
theorem _root_.solution (hE : Ev r π Dd) (hG6 : TruncatedSeriesCountingIdentities.admG6 i r) : NoFixedVectorOffZ i Dd := by
  intro x' hx η _ hη
  obtain ⟨g, hg⟩ := Inst.exists_nonfixed_twisted_vector (N := D.nd) (r := r) hG6 (Dd.p x') hx η hη
  refine ⟨g, fun h => hg ?_⟩
  have h2 : ((((((Dd.χ g)⁻¹ : Dd.T'ˣ) : Dd.T') • Dd.r g) • η : EvalSp (D.nd.O i) (Fin D.R.nV) Dd.R' x') :
      Fin D.R.nV → FractionRing (D.nd.O i)) = (η : Fin D.R.nV → FractionRing (D.nd.O i)) := h
  rw [act_eval, hE.smul_eval, hE.r_eval] at h2
  have hi : ((((Dd.χ g)⁻¹ : Dd.T'ˣ) : Dd.T') : Dd.X' → D.nd.O i) x' =
      (((D.nd.chi i 1 g)⁻¹ : (D.nd.O i)ˣ) : D.nd.O i) := by
    rw [← map_inv, hE.chi_eval, map_inv]
  rw [hi] at h2
  have e : ((algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) (((D.nd.chi i 1 g)⁻¹ : (D.nd.O i)ˣ) : D.nd.O i)) •
      (rO D.nd i r (Dd.p x') g).map (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)))).mulVec
        (η : Fin D.R.nV → FractionRing (D.nd.O i)) =
      (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) (((D.nd.chi i 1 g)⁻¹ : (D.nd.O i)ˣ) : D.nd.O i)) •
      ((rO D.nd i r (Dd.p x') g).map (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)))).mulVec
        (η : Fin D.R.nV → FractionRing (D.nd.O i)) := by
    first
    | exact Matrix.smul_mulVec_assoc _ _ _
    | exact Matrix.smul_mulVec _ _ _
  exact e.symm.trans h2
end Formalism.MainNotions.N.K.QS
