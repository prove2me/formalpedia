-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.XXg_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:13:33.038355+00:00
-- url     : https://prove2.me/submissions/d9c6bd58-3de1-439f-8712-f27d06f83a14

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
import Theorems.hex_ee.hex_90.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_valS_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J] [NeZero r]
  (Dt : SignedChainData p O r J) {d : TL J Dt.nL r → ℕ} {th : ∀ j, Fin (Dt.nch j) → ℝ} {thL : ZMod J → Fin r → ℝ}
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution {F G : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)} (hF : XXg Dt d th thL F) (hG : XXg Dt d th thL G) :
    XXg Dt d th thL (F + G) := by
  refine ⟨Submodule.add_mem _ hF.1 hG.1, fun rho j i => ?_, fun j mm hm => ?_⟩
  · rw [Fdig_add]
    exact geZ_mono (mul_valS_add _ _ _ _) (geZ_min (hF.2.1 rho j i) (hG.2.1 rho j i))
  · exact geZ_mono (mul_valS_add _ _ _ _) (geZ_min (hF.2.2 j mm hm) (hG.2.2 j mm hm))
end Formalism.MainNotions.PairMembershipBlocks
