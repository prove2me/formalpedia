-- Prove2me | solution 1 for Formalism.MainNotions.N.K.evEM_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:43:41.572297+00:00
-- url     : https://prove2.me/submissions/ae242098-cf0f-4270-a1a3-217e2d50caab

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Theorems.hex_78.hex_b6.Thm_Formalism_MainNotions_N_K_act_trace
import Theorems.hex_72.hex_9b.Thm_Formalism_MainNotions_N_K_evEM_val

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
namespace Formalism.MainNotions.N.K
theorem _root_.solution (ρ₁ : A →ₐ[O] Matrix m m O) (h1 : Fintype.card m = 1) (E : A) (δO : O)
    (hE : ρ₁ E = δO • (1 : Matrix m m O)) (p : LeftId O E) (v : LatQ O m ρ₁.toRingHom) :
    incl O E p • v = ((evEM ρ₁ E δO hE p : ↥(Ideal.span ({δO} : Set O))) : O) • v := by
  rw [evEM_val]; exact act_trace ρ₁ h1 _ v
end Formalism.MainNotions.N.K
