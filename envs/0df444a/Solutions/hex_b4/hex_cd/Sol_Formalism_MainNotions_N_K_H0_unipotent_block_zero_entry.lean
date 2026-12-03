-- Prove2me | solution 1 for Formalism.MainNotions.N.K.H0.unipotent_block_zero_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:49:25.976524+00:00
-- url     : https://prove2.me/submissions/b9632cd3-60ae-4005-b2af-ea391d1b05cc

import Definitions.hex_8e.hex_ff.Def_Formalism_AdmissibleDesigns_H1MapMemLcH1
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Definitions.hex_0f.hex_1d.Def_Formalism_AdmissibleDesigns_KernelLengthHigherColumns
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_15.hex_fb.Thm_Formalism_MainNotions_N_K_ShaT_evS_of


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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.H0
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.NG Formalism.BasicNotions Formalism.RepresentationBoundsCohomology.FIN
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
variable {i r ρ π g0 eB e₁ s Dd}
namespace Formalism.MainNotions.N.K.H0
theorem _root_.solution (hD : RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0 eB e₁ s Dd)
    (hN : RepresentationBoundsCohomology.NormAt D.nd r ρ π) (g : GE D.nd) (a b : Fin D.R.r) :
    Dd.ρk 0 (uElt Dd.r Dd.χ g) (e0 a) (e0 b) = WpO D.nd i ρ π g a b := by
  have hE := ShaT.evS_of hD
  rw [← hE.ρk_eval]
  show Dd.ρπ (uElt Dd.r Dd.χ g) (Fin.castAdd D.R.t a) (Fin.castAdd D.R.t b) = _
  apply IsFractionRing.injective (D.nd.O i) (FractionRing (D.nd.O i))
  have h := congrFun (congrFun (hE.ρπ_eval (uElt Dd.r Dd.χ g)) (Fin.castAdd D.R.t a)) (Fin.castAdd D.R.t b)
  refine Eq.trans h ?_
  rw [uElt, hE.smul_eval, hE.r_eval, hE.pπ, ← map_inv, hE.chi_eval, map_inv]
  show algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) _ *
    algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) (rO D.nd i r π g (Fin.castAdd D.R.t a) (Fin.castAdd D.R.t b)) = _
  rw [hN.2.2 g a b, ← map_mul]
  rfl
end Formalism.MainNotions.N.K.H0
