-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechBc_le_cechZc_214f8b96612b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:38.957016+00:00
-- url     : https://prove2.me/submissions/27f4ca43-49e0-49e7-99ed-6b4f1718f5c0

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M N : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup N] [Module (MRingOver S ι) N] [Module S N]
  [IsScalarTower S (MRingOver S ι) N]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
theorem _root_.solution (hSq : KH.CechDSqStatement) (hDeg : KH.CechDDegStatement)
    (𝓜 : (K → ℤ) → Submodule S M) (c : K → ℤ) : ∀ n : ℕ, KH.cechBc ι 𝓜 c n ≤ KH.cechZc ι 𝓜 c n
  | 0 => bot_le
  | n + 1 => by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hDeg S K ι M 𝓜 c n y hy, LinearMap.mem_ker.mpr ?_⟩
    exact LinearMap.congr_fun (hSq S K ι M n) y
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
