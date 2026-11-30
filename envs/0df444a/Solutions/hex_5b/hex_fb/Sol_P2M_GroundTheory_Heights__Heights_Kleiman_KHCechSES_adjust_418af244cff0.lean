-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_adjust_418af244cff0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:38:52.02701+00:00
-- url     : https://prove2.me/submissions/121f857e-9b15-4a1d-86ae-4f17a7b582fc

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_b1.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_comp_eq_zero_13a4340ef3f2
import Theorems.hex_95.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechMapDeg_full_9d784ee30066
import Theorems.hex_3c.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechTop_full_a79b334ef4b9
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
theorem _root_.solution (hg : KH.IsMGradedMap S ι 𝓜' 𝓜 g)
    (hex : LinearMap.range g = LinearMap.ker h) {c : K → ℤ} {n : ℕ} {y : KH.CechC S ι M n}
    (hy : y ∈ KH.cechCc ι 𝓜 c n) {w : KH.CechC S ι M' (n + 1)}
    (hyw : KH.cechD S ι M n y = KH.cechMap S ι g (n + 1) w) {v : KH.CechC S ι M' n}
    (hv : v ∈ KH.cechCc ι 𝓜' c n) (hvw : KH.cechD S ι M' n v = w) :
    y - KH.cechMap S ι g n v ∈ KH.cechZc ι 𝓜 c n ∧
      KH.cechMap S ι h n (y - KH.cechMap S ι g n v) = KH.cechMap S ι h n y := by
  refine ⟨⟨sub_mem hy ((KHCechMapDeg.full S K ι M' M 𝓜' 𝓜 g c n hg).1 v hv), LinearMap.mem_ker.mpr ?_⟩, ?_⟩
  · rw [map_sub, KHTheoremS.cechD_cechMap, hvw, hyw, sub_self]
  · rw [map_sub, cechMap_comp_eq_zero hex, sub_zero]
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
