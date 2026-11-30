-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.smul_moved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:11:51.18321+00:00
-- url     : https://prove2.me/submissions/1fde1cf3-6bda-488a-b6a5-677bef1d9f35

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_98.hex_61.Thm_GlobalTheory_Dict_SumFree_smul_tens
import Theorems.hex_49.hex_dd.Thm_GlobalTheory_Dict_SumFree_tens_shift
import Theorems.hex_90.hex_4a.Thm_GlobalTheory_Dict_SumFree_int_smul_tens
import Theorems.hex_34.hex_ef.Thm_GlobalTheory_Dict_SumFree_glue
import Theorems.hex_b1.hex_55.Thm_GlobalTheory_Dict_SumFree_lowD_row
import Theorems.hex_20.hex_2d.Thm_GlobalTheory_Dict_SumFree_nat_mem_conjI
import Theorems.hex_d6.hex_d5.Thm_GlobalTheory_Dict_SumFree_exists_cop
import Theorems.hex_ec.hex_21.Thm_GlobalTheory_Dict_SumFree_smul_quot
import Theorems.hex_bb.hex_83.Thm_P2M_GlobalTheory_Dict_SumFree_move__5066557b1290
import Theorems.hex_32.hex_9e.Thm_P2M_GlobalTheory_Dict_SumFree_move_move__e6689556b521
import Theorems.hex_9d.hex_5c.Thm_GlobalTheory_SW_Lev_O_smul
import Theorems.hex_da.hex_bc.Thm_GlobalTheory_SW_RecSum_cop_mul
import Theorems.hex_d7.hex_81.Thm_GlobalTheory_SW_RecSum_ctr_smul
import Theorems.hex_88.hex_78.Thm_GlobalTheory_SW_TensLat_mem_tens_iff
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4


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
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution (hM : (M : 𝓞 E) ∈ 𝔍) (h0 : α ≠ 0) (hα : Ideal.span {α} = 𝔍 * 𝔞)
    (h𝔞 : IsCoprime 𝔞 (Ideal.span {(M : 𝓞 E)})) (hΛ : Λ ∈ Vset E n M) (hΛ' : Λ' ∈ Vset E n M)
    {M'' : ℕ} (hΛ'' : Λ'' ∈ Vset E n M'') (hm : Moves (lowD r n (cc (α : E) / (α : E))) Λ Λ'')
    (h1 : (𝔍 * conjI 𝔍) • Λ'' ≤ Λ') :
    ∀ j ∈ 𝔍, ∀ z ∈ tens Λ'' N, (j : E) • z ∈ tens Λ' N := by
  intro j hj z hz
  have hM' := nat_mem_conjI hM
  obtain ⟨a, ha, ha'⟩ := exists_cop h𝔞
  obtain ⟨s, hs, h⟩ := what₂ (r := r) hΛ hM'
  obtain ⟨t, ht, h'⟩ := what₂ (r := r) hΛ' hM'
  refine glue (cop_mul ht (cop_mul (ha' _ hM') hs)) ?_ fun m hm => int_smul_tens _ ?_
  · rw [mem_tens_iff hΛ']
    intro w hw
    have h2 := (h' N (((a * s : 𝓞 E) : E) • (j : E) • z)).2 (fun k => ?_) w hw
    · rw [ctr_smul] at h2 ⊢
      rw [← Lev.O_smul] at h2 ⊢
      rwa [mul_smul]
    · have h3 := (h N _).1 (move' h0 hm hz) k
      change (a * s) • j • z k ∈ N
      rw [← move_move' h0 z, lowD_row]
      generalize (lowD r n ((α : E) / cc (α : E)) * z) k = u at h3
      split_ifs
      · rw [one_smul, mul_smul, smul_comm s j]
        exact N.smul_mem _ (N.smul_mem _ h3)
      · have := smul_quot h0 hα ha hj h3
        rwa [mul_smul, smul_comm j, smul_comm s, smul_comm s]
  · refine tens_shift h1 ?_
    rw [mul_comm, Submodule.mul_smul]
    exact smul_tens hΛ'' hm (smul_tens hΛ'' hj hz)
end GlobalTheory.Dict.SumFree
