-- Prove2me | solution 1 for GlobalTheory.SW.Lev.mapL_mem_lats
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:00:40.292219+00:00
-- url     : https://prove2.me/submissions/5170d581-a776-4356-a67f-da351332ef34

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_be.hex_30.Thm_GlobalTheory_SW_Lev_cop_glue
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_SW_Lev_bar_bar
import Theorems.hex_7c.hex_b2.Thm_GlobalTheory_SW_Lev_cop_bar
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_SW_Lev_EF_smul
import Theorems.hex_84.hex_46.Thm_GlobalTheory_SW_Lev_mem_mapL
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_SW_Lev_isUn_inv
import Theorems.hex_74.hex_ab.Thm_GlobalTheory_SW_Lev_EF_lin
import Theorems.hex_15.hex_5e.Thm_GlobalTheory_SW_Lev_selfD_mapL
import Theorems.hex_f1.hex_48.Thm_GlobalTheory_SW_Lev_keeps
import Theorems.hex_db.hex_14.Thm_GlobalTheory_SW_Lev_mem_grp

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
variable (D : Level X)
variable {D}
namespace GlobalTheory.SW.Lev
theorem _root_.solution (hΛ : SelfD X X.Λ) {γ : GL (Fin r) E} (hγ : γ ∈ D.grp) {L : Lt E r}
    (hL : L ∈ D.lats) : mapL γ L ∈ D.lats := by
  obtain ⟨hu, k, -, h⟩ := (mem_grp γ).1 hγ
  obtain ⟨s, hs, h1, h2⟩ := keeps h
  obtain ⟨hL, t, ht, h3, h4⟩ := hL
  have h1' (v) (hv : v ∈ X.Λ) : bar s • lin γ v ∈ X.Λ := (hΛ.2 _).2 fun y hy => by
    rw [EF_smul, bar_bar, EF_lin hu, map_smul]
    exact (hΛ.2 _).1 hv _ (h2 y hy)
  have h2' (v) (hv : v ∈ X.Λ) : bar s • lin γ⁻¹ v ∈ X.Λ := (hΛ.2 _).2 fun y hy => by
    rw [EF_smul, bar_bar, EF_lin (isUn_inv hu), inv_inv, map_smul]
    exact (hΛ.2 _).1 hv _ (h1 y hy)
  obtain ⟨a, b, hab⟩ := cop_glue D.cop hs (cop_bar hs)
  have glue {w : Fin r → E} (H : s • w ∈ X.Λ) (H' : bar s • w ∈ X.Λ) :
      (a * s + b * bar s) • w ∈ X.Λ := by
    rw [add_smul, mul_smul, mul_smul]
    exact add_mem (X.Λ.smul_mem _ H) (X.Λ.smul_mem _ H')
  refine ⟨selfD_mapL hu hL, (a * s + b * bar s) * t, cop_mul hab ht, ?_, fun v hv => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    change _ • lin γ v ∈ _
    rw [mul_smul, ← map_smul]
    exact glue (h1 _ (h3 v hv)) (h1' _ (h3 v hv))
  · rw [mem_mapL, map_smul, mul_comm, mul_smul]
    exact h4 _ (glue (h2 v hv) (h2' v hv))
end GlobalTheory.SW.Lev
