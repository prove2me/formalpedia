-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_exact_9781d4892fd1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:46:37.52213+00:00
-- url     : https://prove2.me/submissions/79df16f3-9c67-46c9-b55d-e7102265de8a

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_48.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_mem_cechCc_iff_5ec4e663baee
import Theorems.hex_fb.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_locPart_exact_72383524c6f8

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
variable {M' M M'' : Type} [AddCommGroup M'] [Module (MRingOver S ι) M'] [Module S M']
  [IsScalarTower S (MRingOver S ι) M'] [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup M''] [Module (MRingOver S ι) M''] [Module S M'']
  [IsScalarTower S (MRingOver S ι) M'']
  {𝓜' : (K → ℤ) → Submodule S M'} {𝓜 : (K → ℤ) → Submodule S M} {𝓜'' : (K → ℤ) → Submodule S M''}
  {g : M' →ₗ[MRingOver S ι] M} {h : M →ₗ[MRingOver S ι] M''}
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
theorem _root_.solution (h𝓜' : KH.IsMGraded S ι 𝓜') (h𝓜 : KH.IsMGraded S ι 𝓜)
    (hg : KH.IsMGradedMap S ι 𝓜' 𝓜 g) (hinj : Function.Injective g)
    (hex : LinearMap.range g = LinearMap.ker h) {c : K → ℤ} {n : ℕ} {x : KH.CechC S ι M n}
    (hx : x ∈ KH.cechCc ι 𝓜 c n) (h0 : KH.cechMap S ι h n x = 0) :
    ∃ y ∈ KH.cechCc ι 𝓜' c n, KH.cechMap S ι g n y = x := by
  have := fun I : KH.Cell K ι n =>
    locPart_exact h𝓜' h𝓜 hg hinj hex (mem_cechCc_iff.mp hx I) (congrFun h0 I)
  choose y hy hyx using this
  exact ⟨y, mem_cechCc_iff.mpr hy, funext hyx⟩
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
