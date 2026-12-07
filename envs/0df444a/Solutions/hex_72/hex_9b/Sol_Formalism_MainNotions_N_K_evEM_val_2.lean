-- Prove2me | solution 2 for Formalism.MainNotions.N.K.evEM_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:29:09.061727+00:00
-- url     : https://prove2.me/submissions/ca261708-d38f-4ddd-9be2-c730fa189925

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
  {m : Type} [Fintype m] [DecidableEq m]
theorem solution (ρ₁ : A →ₐ[O] Matrix m m O) (E : A) (δO : O) (hE : ρ₁ E = δO • (1 : Matrix m m O))
    (p : LeftId O E) : ((evEM ρ₁ E δO hE p : ↥(Ideal.span ({δO} : Set O))) : O) = (ρ₁ (incl O E p)).trace := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
