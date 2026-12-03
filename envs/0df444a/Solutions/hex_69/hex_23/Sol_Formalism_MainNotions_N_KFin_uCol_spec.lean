-- Prove2me | solution 1 for Formalism.MainNotions.N.KFin.uCol_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:43:20.974975+00:00
-- url     : https://prove2.me/submissions/c499d9aa-5204-4d72-8143-68ec1b6fb7d0

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum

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
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.RepresentationBoundsCohomology.FIN ReciprocityTheory.Gal
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (δO : D.nd.O i)
namespace Formalism.MainNotions.N.KFin
theorem _root_.solution (l : K.Col i dc) (hU : UnrHom i dc l) :
    UnrAdm i dc l (uCol i dc l) ∧ ∃ g, uCol i dc l g = 1 := by
  have e : uCol i dc l = hU.choose := dif_pos hU
  rw [e]
  exact hU.choose_spec
end Formalism.MainNotions.N.KFin
