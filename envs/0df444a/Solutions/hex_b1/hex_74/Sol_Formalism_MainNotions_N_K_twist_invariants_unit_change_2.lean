-- Prove2me | solution 2 for Formalism.MainNotions.N.K.twist_invariants_unit_change
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:32:45.236413+00:00
-- url     : https://prove2.me/submissions/db1312fe-107e-41ed-a7e4-becb289d6161

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Theorems.hex_a6.hex_3e.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_h0W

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
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc
theorem solution (w : HeightOneSpectrum (𝓞 D.host.E)) :
    Br.h0W i w ρ π = qU (eON i).toNat (twistInvariantsLength i ρ π w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
