-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.moved_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:16.66331+00:00
-- url     : https://prove2.me/submissions/ba271f64-0bbf-4c38-a19c-bfbf2b294709

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_90.hex_4a.Thm_GlobalTheory_Dict_SumFree_int_smul_tens
import Theorems.hex_34.hex_ef.Thm_GlobalTheory_Dict_SumFree_glue
import Theorems.hex_85.hex_23.Thm_GlobalTheory_Dict_SumFree_rows_loc
import Theorems.hex_1d.hex_14.Thm_GlobalTheory_Dict_SumFree_loc_tens
import Theorems.hex_29.hex_1e.Thm_GlobalTheory_Dict_SumFree_loc_smul
import Theorems.hex_e6.hex_6b.Thm_GlobalTheory_Dict_SumFree_cong_zero
import Theorems.hex_b1.hex_55.Thm_GlobalTheory_Dict_SumFree_lowD_row
import Theorems.hex_d6.hex_d5.Thm_GlobalTheory_Dict_SumFree_exists_cop
import Theorems.hex_10.hex_6d.Thm_P2M_GlobalTheory_Dict_SumFree_smul_quot__0b5b45673747
import Theorems.hex_96.hex_01.Thm_GlobalTheory_Dict_SumFree_move
import Theorems.hex_62.hex_6c.Thm_GlobalTheory_Dict_SumFree_smul_moved
import Theorems.hex_30.hex_b0.Thm_GlobalTheory_SW_Lev_loc_mono
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_SW_RecSum_cop_level
import Theorems.hex_da.hex_bc.Thm_GlobalTheory_SW_RecSum_cop_mul
import Theorems.hex_56.hex_29.Thm_GlobalTheory_SW_RecSum_near_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {D : SW.Level X} {M : ℕ} {𝔐 𝔍 𝔞 : Ideal (𝓞 E)} {α : 𝓞 E} {Λ Λ' Λ'' : Lt E n}
  {L N : Lt E r} {y : Matrix (Fin n) (Fin r) E}
variable (hM : (M : 𝓞 E) ∈ D.𝔪) (h𝔪 : D.𝔪 = 𝔐 * 𝔍) (hc : IsCoprime 𝔐 𝔍) (h0 : α ≠ 0)
  (hα : Ideal.span {α} = 𝔍 * 𝔞) (h𝔞 : IsCoprime 𝔞 (Ideal.span {(M : 𝓞 E)}))
  (hΛ : Λ ∈ Vset E n M) (hΛ' : Λ' ∈ Vset E n M) (hΛ'' : Λ'' ∈ Vset E n 1)
  (hm : Moves (lowD r n (cc (α : E) / (α : E))) Λ Λ'')
  (h1 : (𝔍 * conjI 𝔍) • Λ'' ≤ Λ') (h2 : (𝔍 * conjI 𝔍) • Λ' ≤ Λ'') (hL : L ∈ D.lats)
include hM h𝔪 h0 hα h𝔞 hΛ hΛ' hΛ'' hm h1 hL
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution (hy : y ∈ tens Λ ((Ideal.span {2} * conjI D.𝔪) • L))
    (hk : ∀ k : Fin n, r ≤ (k : ℕ) → Cong X D.𝔪 (y k) 0) :
    lowD r n (cc (α : E) / (α : E)) * y ∈ tens Λ' ((Ideal.span {2} * conjI D.𝔪) • L) ∧
      ∀ k : Fin n, r ≤ (k : ℕ) → Cong X 𝔐 ((lowD r n (cc (α : E) / (α : E)) * y) k) 0 := by
  have hJ : D.𝔪 ≤ 𝔍 := h𝔪 ▸ Ideal.mul_le_right
  obtain ⟨a, ha, ha'⟩ := exists_cop h𝔞
  have low : ∀ k : Fin n, r ≤ (k : ℕ) →
      (lowD r n (cc (α : E) / (α : E)) * y) k ∈ Lev.loc D.𝔪 (𝔐 • X.Λ) := fun k hk' => by
    obtain ⟨s, hs, h⟩ := cong_zero.1 (hk k hk')
    rw [lowD_row, if_neg (not_lt.2 hk')]
    refine ⟨a * s, cop_mul (ha' _ hM) hs, ?_⟩
    rw [h𝔪, mul_comm 𝔐, Submodule.mul_smul] at h
    rw [mul_smul, smul_comm s]
    exact smul_quot' h0 hα ha h
  refine ⟨?_, fun k hk' => ?_⟩
  · obtain ⟨s, hs, h⟩ := loc_tens (y := lowD r n (cc (α : E) / (α : E)) * y)
      (𝔟 := Ideal.span {2} * conjI D.𝔪) hΛ' hM (near_of_mem hL) fun k => by
        by_cases hk' : (k : ℕ) < r
        · rw [lowD_row, if_pos hk', one_smul]
          exact rows_loc hΛ hM (near_of_mem hL) hy k
        · exact loc_smul (cop_level D)
            (Lev.loc_mono Submodule.smul_le_right (low k (not_lt.1 hk')))
    exact glue hs h fun m hm' => int_smul_tens _
      (smul_moved (hJ hM) h0 hα h𝔞 hΛ hΛ' hΛ'' hm h1 m (hJ hm') _ (move hm hy))
  · obtain ⟨s, hs, h⟩ := low k hk'
    exact cong_zero.2 ⟨s, (h𝔪 ▸ hs).of_mul_right_left, h⟩
end GlobalTheory.Dict.SumFree
