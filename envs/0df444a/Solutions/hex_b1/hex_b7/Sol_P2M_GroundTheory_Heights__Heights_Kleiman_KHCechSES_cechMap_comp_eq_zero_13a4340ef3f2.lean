-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_comp_eq_zero_13a4340ef3f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:31:37.734671+00:00
-- url     : https://prove2.me/submissions/b9f4549d-6b0c-41f3-b079-24db1ddffd2a

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_af.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechMap_apply_dbb990e40b5a
import Theorems.hex_d9.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_lmap_mk_06922a78fda8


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
theorem _root_.solution (hex : LinearMap.range g = LinearMap.ker h) (n : ℕ) (x : KH.CechC S ι M' n) :
    KH.cechMap S ι h n (KH.cechMap S ι g n x) = 0 := by
  funext I
  rw [KHTheoremS.cechMap_apply, KHTheoremS.cechMap_apply, Pi.zero_apply]
  induction x I using LocalizedModule.induction_on with
  | h m t =>
    have hgm : h (g m) = 0 := by
      rw [← LinearMap.mem_ker, ← hex]
      exact LinearMap.mem_range_self g m
    rw [KHTheoremS.lmap_mk, KHTheoremS.lmap_mk, hgm, LocalizedModule.zero_mk]
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
