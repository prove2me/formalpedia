-- Prove2me | solution 1 for GlobalTheory.SW.Lev.relIndex_idq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:01:39.176932+00:00
-- url     : https://prove2.me/submissions/226c7f8f-4245-497b-a870-67c00b2c1f28

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem
import Theorems.hex_91.hex_b7.Thm_GlobalTheory_SW_Lev_relIndex_eq
import Theorems.hex_c4.hex_d7.Thm_GlobalTheory_SW_Lev_smul_le_idq
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace GlobalTheory.SW.Lev
theorem _root_.solution {P Q : Ideal (𝓞 E)} {L L' : Lt E r} {s : 𝓞 E}
    (hs : IsCoprime (Ideal.span {s}) (P * Q)) (h : ∀ v ∈ L, s • v ∈ L') :
    (idq P Q L').toAddSubgroup.relIndex (idq P Q L).toAddSubgroup =
      L'.toAddSubgroup.relIndex L.toAddSubgroup := by
  obtain ⟨a, m, hm, e⟩ := cop_iff.1 hs.of_mul_right_left
  obtain ⟨a', m', hm', e'⟩ := cop_iff.1 hs.of_mul_right_right
  have h' {v} (hv : v ∈ P • L) : s • v ∈ P • L' := smul_map_mem LinearMap.id h hv
  have d (x : Fin r → E) : x = m • x + a • s • x := by
    rw [← mul_smul, ← add_smul, add_comm, e, one_smul]
  have d' (x : Fin r → E) : x = m' • x + a' • s • x := by
    rw [← mul_smul, ← add_smul, add_comm, e', one_smul]
  rw [relIndex_eq (C := (P • L).toAddSubgroup) (A := (idq P Q L).toAddSubgroup) (smul_le_idq _ _ _),
    relIndex_eq (C := (P • L).toAddSubgroup) (A := L.toAddSubgroup) Submodule.smul_le_right,
    ← AddSubgroup.inf_relIndex_right, ← AddSubgroup.inf_relIndex_right L'.toAddSubgroup]
  · congr 1
    ext x
    refine and_congr_left fun (hx : x ∈ P • L) => ⟨fun (H : x ∈ idq P Q L') => ?_, fun (H : x ∈ L') => ?_⟩
    · change x ∈ L'
      rw [d' x]
      exact Submodule.smul_le_right (add_mem (H _ hm') (Submodule.smul_mem _ _ (h' hx)))
    · refine smul_le_idq P Q L' ?_
      rw [d x]
      exact add_mem (Submodule.smul_mem_smul hm H) (Submodule.smul_mem _ _ (h' hx))
  · intro x (hx : x ∈ L)
    rw [d x]
    exact AddSubgroup.add_mem_sup (Submodule.smul_mem_smul hm hx)
      ⟨L'.smul_mem _ (h x hx), L.smul_mem _ (L.smul_mem _ hx)⟩
  · intro x (hx : x ∈ idq P Q L)
    rw [d' x]
    refine AddSubgroup.add_mem_sup (hx _ hm')
      ⟨(idq P Q L').smul_mem _ fun b hb => ?_, (idq P Q L).smul_mem _ ((idq P Q L).smul_mem _ hx)⟩
    rw [smul_comm]; exact h' (hx b hb)
end GlobalTheory.SW.Lev
