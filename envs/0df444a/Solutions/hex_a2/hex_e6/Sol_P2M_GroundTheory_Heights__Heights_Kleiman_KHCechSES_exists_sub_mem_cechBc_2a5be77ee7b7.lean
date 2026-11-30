-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_sub_mem_cechBc_2a5be77ee7b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:13:36.255199+00:00
-- url     : https://prove2.me/submissions/99c2818c-e50c-4a81-8e1e-7269f5c5101c

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_ee.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_injective_b309a64d4e2e
import Theorems.hex_50.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechBc_le_cechZc_214f8b96612b
import Theorems.hex_6f.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_exact_9781d4892fd1
import Theorems.hex_20.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechBc_lift_b5a4c5de70bc
import Theorems.hex_57.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechD_cechMap_6ce5ab914b62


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
theorem _root_.solution (hSq : KH.CechDSqStatement) (hDeg : KH.CechDDegStatement)
    (h𝓜' : KH.IsMGraded S ι 𝓜') (h𝓜 : KH.IsMGraded S ι 𝓜) (h𝓜'' : KH.IsMGraded S ι 𝓜'')
    (hg : KH.IsMGradedMap S ι 𝓜' 𝓜 g) (hh : KH.IsMGradedMap S ι 𝓜 𝓜'' h) (hinj : Function.Injective g)
    (hsurj : Function.Surjective h) (hex : LinearMap.range g = LinearMap.ker h) {c : K → ℤ} {n : ℕ}
    {z : KH.CechC S ι M n} (hz : z ∈ KH.cechZc ι 𝓜 c n) (hzb : KH.cechMap S ι h n z ∈ KH.cechBc ι 𝓜'' c n) :
    ∃ z' ∈ KH.cechZc ι 𝓜' c n, z - KH.cechMap S ι g n z' ∈ KH.cechBc ι 𝓜 c n := by
  obtain ⟨hzC, hzD⟩ := hz
  obtain ⟨b, hb, hbz⟩ := cechBc_lift h𝓜 h𝓜'' hh hsurj hzb
  obtain ⟨hbC, hbD⟩ := cechBc_le_cechZc hSq hDeg 𝓜 c n hb
  obtain ⟨w, hw, hwz⟩ := cechMap_exact h𝓜' h𝓜 hg hinj hex (x := z - b) (sub_mem hzC hbC)
    (by rw [map_sub, hbz, sub_self])
  have hDz : KH.cechD S ι M n z = 0 := hzD
  have hDb : KH.cechD S ι M n b = 0 := hbD
  refine ⟨w, ⟨hw, LinearMap.mem_ker.mpr (cechMap_injective hinj (n + 1) ?_)⟩, ?_⟩
  · rw [← KHTheoremS.cechD_cechMap, hwz, map_sub, hDz, hDb, sub_zero, map_zero]
  · rw [hwz, sub_sub_cancel]
    exact hb
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
