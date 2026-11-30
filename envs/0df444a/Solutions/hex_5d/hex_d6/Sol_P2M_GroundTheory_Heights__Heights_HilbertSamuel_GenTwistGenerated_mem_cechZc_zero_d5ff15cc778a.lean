-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mem_cechZc_zero_d5ff15cc778a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:21:38.620898+00:00
-- url     : https://prove2.me/submissions/d7281935-ec48-4964-b3c7-26c900a87e9d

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
theorem _root_.solution {c : K → ℤ} {z : KH.CechC S ι (MRingOver S ι ⧸ V) 0}
    (hz : ∀ J, z J ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S J.1) c)
    (hd : KH.cechD S ι (MRingOver S ι ⧸ V) 0 z = 0) : z ∈ KH.cechZc ι (KH.quotPart S V) c 0 :=
  ⟨Submodule.mem_pi.mpr fun J _ => hz J, LinearMap.mem_ker.mpr hd⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
