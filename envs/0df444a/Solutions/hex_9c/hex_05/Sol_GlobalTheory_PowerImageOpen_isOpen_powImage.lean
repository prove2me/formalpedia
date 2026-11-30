-- Prove2me | solution 1 for GlobalTheory.PowerImageOpen.isOpen_powImage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:46:16.379689+00:00
-- url     : https://prove2.me/submissions/3c8c88d5-8d5a-4f60-988d-c6146f263718

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_a2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfBounded
import Theorems.hex_f8.hex_8e.Thm_P2M_GlobalTheory_PowerImageOpen_natCast_ne_zero__7331ba4e400a
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
open GlobalTheory GlobalTheory.PowerImageOpen
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]
namespace GlobalTheory.PowerImageOpen
theorem _root_.solution [IsTopologicalRing LL] (ho : IsOpen (Set.range (algebraMap O LL))) (n : ℕ) :
    IsOpen (powImage l LL O n) := by
  have hc : ((l : LL) ^ n) ≠ 0 := pow_ne_zero _ (natCast_ne_zero' (l := l) (LL := LL))
  exact (Homeomorph.mulLeft₀ _ hc).isOpenMap _ ho
end GlobalTheory.PowerImageOpen
