-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_smul_mul_loc_300077b5e7c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:19:30.95973+00:00
-- url     : https://prove2.me/submissions/b18d11d4-4494-4d5c-9eac-718e4b3b66f7

import Mathlib
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
theorem _root_.solution {T : Submonoid (MRingOver S ι)} (s : S)
    (x y : LocalizedModule T (MRingOver S ι ⧸ V)) : (s • x) * y = s • (x * y) := by
  induction x using LocalizedModule.induction_on with
  | h m t =>
    induction y using LocalizedModule.induction_on with
    | h m' t' =>
      rw [LocalizedModule.smul'_mk, LocalizedModule.mk_mul_mk, LocalizedModule.mk_mul_mk,
        LocalizedModule.smul'_mk, smul_mul_assoc]
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
