-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.UnitProductCombination.exists_genTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:44:15.262964+00:00
-- url     : https://prove2.me/submissions/1898b0a0-3838-4bee-90ca-7ac9ae4cfee9

import Mathlib
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero
import Theorems.hex_05.hex_a3.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_valF_compat
import Theorems.hex_7b.hex_40.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_valF_unit_ne_zero
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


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
theorem _root_.solution {W : Type} (s : W → H.Sec) (t : W → Ω)
    (hr : ∀ w w' i, (H.U i : Set M.Z).Nonempty →
      t w * valF M.pt (H.U i) ((s w').f i) = t w' * valF M.pt (H.U i) ((s w).f i))
    (hb : ⨆ w, nonzeroLocus (s w) = ⊤) (ht : ∃ w, t w ≠ 0) :
    ∃ e : H.ι → Ω, M.GenTriv H e ∧ ∀ w, M.HasVal e (s w) (t w) := by
  classical
  have hm : genericPoint M.Z ∈ ⨆ w, nonzeroLocus (s w) := by rw [hb]; trivial
  obtain ⟨w₀, hk⟩ := Opens.mem_iSup.1 hm
  obtain ⟨l, hl⟩ := Opens.mem_iSup.1 hk
  have hzl : genericPoint M.Z ∈ H.U l := M.Z.basicOpen_le _ hl
  have h0 : valF M.pt (H.U l) ((s w₀).f l) ≠ 0 := ((isUnit_O_iff _).1 ((isUnit_valF_iff hzl _).2 hl)).1
  have h1 : ∀ i, (H.U i : Set M.Z).Nonempty → valF M.pt (H.U i) ((s w₀).f i) ≠ 0 := fun i hi => by
    have h := M.nonempty_inf hi ⟨_, hzl⟩
    rw [valF_compat (s w₀) h]
    exact mul_ne_zero (valF_unit_ne_zero h _) h0
  have ht0 : t w₀ ≠ 0 := fun h => by
    obtain ⟨w, hw⟩ := ht
    have := hr w w₀ l ⟨_, hzl⟩
    rw [h, zero_mul] at this
    exact mul_ne_zero hw h0 this
  refine ⟨fun i => if (H.U i : Set M.Z).Nonempty then t w₀ / valF M.pt (H.U i) ((s w₀).f i) else 1,
    ⟨fun i => ?_, fun i j h => ?_⟩, fun w i hi => ?_⟩
  · split_ifs with hi
    · exact div_ne_zero ht0 (h1 i hi)
    · exact one_ne_zero
  · have hi : (H.U i : Set M.Z).Nonempty := h.mono fun _ hz => hz.1
    have hj : (H.U j : Set M.Z).Nonempty := h.mono fun _ hz => hz.2
    rw [if_pos hi, if_pos hj, valF_compat (s w₀) h]
    have := h1 j hj
    have := valF_unit_ne_zero h (H.g i j)
    field_simp
  · simp only [if_pos hi]
    have := h1 i hi
    have e := hr w w₀ i hi
    field_simp
    linear_combination -e
end PositivityTheory.UnitarySelfGeneration.UnitProductCombination
