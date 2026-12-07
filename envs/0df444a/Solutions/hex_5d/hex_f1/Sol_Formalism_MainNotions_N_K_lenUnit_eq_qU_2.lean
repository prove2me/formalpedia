-- Prove2me | solution 2 for Formalism.MainNotions.N.K.lenUnit_eq_qU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:10:06.195475+00:00
-- url     : https://prove2.me/submissions/2c1b99d4-a209-4936-b87d-5cdcc1dd9d41

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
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
theorem solution (M : Type) [AddCommGroup M] [Module (D.nd.O i) M] :
    lenUnit (O := D.nd.O i) (D.nd.l i) M = qU (eON i).toNat (Module.length (D.nd.O i) M) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
