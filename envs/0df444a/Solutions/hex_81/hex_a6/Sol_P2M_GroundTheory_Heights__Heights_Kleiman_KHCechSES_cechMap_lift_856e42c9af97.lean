-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_lift_856e42c9af97
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:49:28.362139+00:00
-- url     : https://prove2.me/submissions/6b80b376-cd17-4821-8ccf-a69c62818528

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_48.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_mem_cechCc_iff_5ec4e663baee
import Theorems.hex_8f.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_locPart_lift_f571db165c18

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
theorem _root_.solution {𝓜 : (K → ℤ) → Submodule S M} {𝓝 : (K → ℤ) → Submodule S N}
    (h𝓜 : KH.IsMGraded S ι 𝓜) (h𝓝 : KH.IsMGraded S ι 𝓝) {f : M →ₗ[MRingOver S ι] N}
    (hf : KH.IsMGradedMap S ι 𝓜 𝓝 f) (hs : Function.Surjective f) {c : K → ℤ} {n : ℕ}
    {x : KH.CechC S ι N n} (hx : x ∈ KH.cechCc ι 𝓝 c n) :
    ∃ y ∈ KH.cechCc ι 𝓜 c n, KH.cechMap S ι f n y = x := by
  have := fun I : KH.Cell K ι n => locPart_lift h𝓜 h𝓝 hf hs (mem_cechCc_iff.mp hx I)
  choose y hy hyx using this
  exact ⟨y, mem_cechCc_iff.mpr hy, funext hyx⟩
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
