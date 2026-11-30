-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_lift_cocycle_01598203e9af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:57:21.173608+00:00
-- url     : https://prove2.me/submissions/881312a6-7039-4164-b571-7ddf44f4a92e

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_ee.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_injective_b309a64d4e2e
import Theorems.hex_81.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_lift_856e42c9af97
import Theorems.hex_6f.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_exact_9781d4892fd1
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
    {z'' : KH.CechC S ι M'' n} (hz'' : z'' ∈ KH.cechZc ι 𝓜'' c n) :
    ∃ y ∈ KH.cechCc ι 𝓜 c n, ∃ w ∈ KH.cechZc ι 𝓜' c (n + 1),
      KH.cechD S ι M n y = KH.cechMap S ι g (n + 1) w ∧ KH.cechMap S ι h n y = z'' := by
  obtain ⟨hzC, hzD⟩ := hz''
  obtain ⟨y, hy, rfl⟩ := cechMap_lift h𝓜 h𝓜'' hh hsurj hzC
  have hDy := hDeg S K ι M 𝓜 c n y hy
  obtain ⟨w, hw, hwy⟩ := cechMap_exact h𝓜' h𝓜 hg hinj hex hDy
    (by rw [← KHTheoremS.cechD_cechMap]; exact hzD)
  refine ⟨y, hy, w, ⟨hw, LinearMap.mem_ker.mpr (cechMap_injective hinj (n + 1 + 1) ?_)⟩, hwy.symm, rfl⟩
  rw [← KHTheoremS.cechD_cechMap, hwy, map_zero]
  exact LinearMap.congr_fun (hSq S K ι M n) y
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
