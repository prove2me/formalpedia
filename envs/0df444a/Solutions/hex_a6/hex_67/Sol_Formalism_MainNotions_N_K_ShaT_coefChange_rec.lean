-- Prove2me | solution 1 for Formalism.MainNotions.N.K.ShaT.coefChange_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:54:46.130908+00:00
-- url     : https://prove2.me/submissions/da27a111-cd02-43f3-9363-3647a5928106

import Definitions.hex_fd.hex_47.Def_Formalism_AdmissibleDesigns_SelmerMatchFinal
import Definitions.hex_3e.hex_99.Def_Formalism_AdmissibleDesigns_H1MapMemLocallyConstant
import Definitions.hex_92.hex_ff.Def_Formalism_AdmissibleDesigns_CoefChangeRec
import Theorems.hex_20.hex_ab.Thm_Formalism_MainNotions_N_K_CoefT_coefChange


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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
namespace Formalism.MainNotions.N.K.ShaT
theorem _root_.solution : CoefChange (D.nd.l i) (D.nd.O i) :=
  CoefT.coefChange _ _
end Formalism.MainNotions.N.K.ShaT
