-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Bk.psiB_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T19:01:14.27687+00:00
-- url     : https://prove2.me/submissions/1de8828e-2611-40b8-926c-59be7c75cf42

import Definitions.hex_5a.hex_30.Def_Formalism_AdmissibleDesigns_BkLocCol
import Definitions.hex_c6.hex_fc.Def_Formalism_AdmissibleDesigns_InvariantsMapEquivariant
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_5e.hex_39.Def_Formalism_AdmissibleDesigns_ToH1Cocycles
import Theorems.hex_4a.hex_7b.Thm_Formalism_MainNotions_N_K_H0_kogEq_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Bk
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N
  Formalism.MainNotions.N.K Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N.KHf Formalism.RepresentationBoundsCohomology.SF Formalism.MainNotions.N.K.Sel
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.MainNotions.N.K.Bk
theorem _root_.solution {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (v : VB i Dd) :
    Br.phi (D.nbr i w hw) D.R.r (phi0 i Dd (qB i Dd v)) = Submodule.Quotient.mk (psiB i Dd hw v) := by
  have h1 : phi0 i Dd (qB i Dd v) =
      (Submodule.Quotient.mk (fun a => v (H0.e0 a)) : KOG (D.nd.O i) D.R.r) := by
    show (H0.kogEq D.R.r).symm (fun a => (qB i Dd v) (H0.e0 a)) = _
    apply (H0.kogEq D.R.r).injective
    rw [LinearEquiv.apply_symm_apply, H0.kogEq_apply, H0.kogTo_mk]
    rfl
  rw [h1]
  rfl
end Formalism.MainNotions.N.K.Bk
