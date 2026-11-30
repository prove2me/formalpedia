-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_locPart_lift_f571db165c18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:31:41.558444+00:00
-- url     : https://prove2.me/submissions/de044d76-e56c-408b-8319-f6d1055c8a12

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_e3.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenSESStep_locPart_normal_f08e45df3bf5
import Theorems.hex_a2.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenSESStep_mk_mem_locPart_8ee0fd2ff896
import Theorems.hex_c3.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mk_mem_locPart_d3ad6ec39814
import Theorems.hex_3e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_exists_mem_of_surjective_8f7039c32edb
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
variable {M N : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup N] [Module (MRingOver S ι) N] [Module S N]
  [IsScalarTower S (MRingOver S ι) N]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
theorem _root_.solution {𝓜 : (K → ℤ) → Submodule S M} {𝓝 : (K → ℤ) → Submodule S N}
    (h𝓜 : KH.IsMGraded S ι 𝓜) (h𝓝 : KH.IsMGraded S ι 𝓝) {f : M →ₗ[MRingOver S ι] N}
    (hf : KH.IsMGradedMap S ι 𝓜 𝓝 f) (hs : Function.Surjective f) {T : Submonoid (MRingOver S ι)} {c : K → ℤ}
    {x : LocalizedModule T N} (hx : x ∈ KH.locPart ι 𝓝 T c) :
    ∃ y ∈ KH.locPart ι 𝓜 T c, KHTheoremS.lmap T f y = x := by
  obtain ⟨m, t, a, ht, hm, rfl⟩ := GenSESStep.locPart_normal h𝓝 hx
  obtain ⟨y, hy, rfl⟩ := KHTheoremS.exists_mem_of_surjective h𝓜 h𝓝 hf hs hm
  exact ⟨_, GenSESStep.mk_mem_locPart y t a ht hy, KHTheoremS.lmap_mk f y t⟩
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
