-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.UnitProductCombination.nonzero_of_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:20:53.398539+00:00
-- url     : https://prove2.me/submissions/c0e85d69-9426-40f3-ab0e-201323054259

import Mathlib
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.UnitProductCombination
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {H : LB M.Z}
namespace PositivityTheory.UnitarySelfGeneration.UnitProductCombination
theorem _root_.solution {e : H.ι → Ω} {J : Type} {s : J → H.Sec} {t : J → Ω} (hv : ∀ k, M.HasVal e (s k) (t k))
    (hs : ⨆ k, nonzeroLocus (s k) = ⊤) {n : ℕ} (γ : Fin n → J)
    (hc : ∀ j, ∃ a : Fin n → o, t j = ∑ k, algebraMap o Ω (a k) * t (γ k)) :
    ⨆ k, nonzeroLocus (s (γ k)) = ⊤ := top_unique fun z _ => by
  have hm : z ∈ ⨆ k, nonzeroLocus (s k) := by rw [hs]; trivial
  obtain ⟨j, hk⟩ := Opens.mem_iSup.1 hm
  obtain ⟨l, hl⟩ := Opens.mem_iSup.1 hk
  have hzl : z ∈ H.U l := M.Z.basicOpen_le _ hl
  have hu := (isUnit_valF_iff hzl _).2 hl
  obtain ⟨a, ha⟩ := hc j
  have e0 : (⟨valF M.pt (H.U l) ((s j).f l), valF_mem_O hzl _⟩ : M.O z) =
      ∑ k, algebraMap o (M.O z) (a k) * ⟨valF M.pt (H.U l) ((s (γ k)).f l), valF_mem_O hzl _⟩ := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finset_sum]
    simp only [MulMemClass.coe_mul, SubalgebraClass.coe_algebraMap, hv _ l ⟨z, hzl⟩]
    rw [ha, Finset.sum_div]
    simp only [mul_div_assoc]
  rw [e0] at hu
  obtain ⟨k, -, hk⟩ := IsLocalRing.exists_of_isUnit_sum hu
  exact Opens.mem_iSup.2 ⟨k, Opens.mem_iSup.2 ⟨l, (isUnit_valF_iff hzl _).1 (isUnit_of_mul_isUnit_right hk)⟩⟩
end PositivityTheory.UnitarySelfGeneration.UnitProductCombination
