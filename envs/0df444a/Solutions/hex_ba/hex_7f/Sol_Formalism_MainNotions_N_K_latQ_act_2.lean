-- Prove2me | solution 2 for Formalism.MainNotions.N.K.latQ_act
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:40:52.869279+00:00
-- url     : https://prove2.me/submissions/1e22cec4-c30e-4858-a364-f4ff2a852a4a

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {n : Type} [Fintype n] [DecidableEq n]
theorem solution (ρ : A →ₐ[O] Matrix n n O) (x : A) (m : LatQ O n ρ.toRingHom) (i : n) :
    (x • m) i = ∑ j, ρ x i j • (m j : KO O) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
