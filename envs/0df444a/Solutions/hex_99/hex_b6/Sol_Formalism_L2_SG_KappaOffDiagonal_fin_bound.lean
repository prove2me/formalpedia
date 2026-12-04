-- Prove2me | solution 1 for Formalism.L2.SG.KappaOffDiagonal.fin_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:38:31.680647+00:00
-- url     : https://prove2.me/submissions/ad5d0b3e-e2cb-4038-b68b-4fd46eca3470

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_84.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanTermANonneg
import Theorems.hex_0b.hex_33.Thm_Formalism_L2_SG_KappaOffDiagonal_rank_bound
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt Formalism.MainNotions.KappaEndpoints
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace Formalism.L2.SG.KappaOffDiagonal
theorem _root_.solution {large₂ : SizeData₂ D} {Y : Full X} {u : D.what₂.Word} {CH Cs C Ch Cp Cc : ℝ}
    (hC : 0 ≤ C) (hCh : 0 ≤ Ch) (hCs : Cp + 4 ≤ Cs) (hK : 0 ≤ dpiC X u * massC Y u)
    (hIrr : ∀ t ∈ (Y.tO u u).degSet, ¬ t.relevant → (Y.tO u u).vec t = 0)
    (hJ : ∀ t ∈ relSet Y u, 1 ≤ jT t)
    (hType : TypeAt large₂ Y u CH Cs C Ch Cp)
    (hDel : ∀ t ∈ relSet Y u, 0 < k2Del D (jT t) (labT t) ∧
      k2Del D (jT t) (labT t) ≤ Hb large₂.sc.b C D.R.m D.R.f * k2S D (H1C large₂ CH) (jT t) (labT t) ^ 2)
    (hcos : ∀ j ∈ Finset.Icc 1 D.R.rS, ∀ T : Finset (ℕ → D.host.E),
      (∀ δ ∈ T, ∃ t ∈ relSet Y u, jT t = j ∧ labT t = δ) →
      ∑ δ ∈ T, k2S D (H1C large₂ CH) j δ ^ (-(3 * (D.R.rS : ℝ))) ≤ Hb large₂.sc.b Cc D.R.m D.R.f ^ (Cc * (D.R.rS : ℝ)))
    (S : Finset (GTu Y u × GTu Y u)) (hS : ∀ p ∈ S, p ∈ (Y.tO u u).allPairs (Y.tO u u).degSet) :
    ∑ p ∈ S, ‖(Y.tO u u).vec p.1‖ * ‖(Y.tO u u).vec p.2‖ ≤
      dpiC X u * massC Y u * (∑ j ∈ Finset.Icc 1 D.R.rS, k2A1 large₂ C Ch Cc j) ^ 2 := by
  have hne : ∀ p ∈ S, ‖(Y.tO u u).vec p.1‖ * ‖(Y.tO u u).vec p.2‖ ≠ 0 →
      p.1.relevant ∧ p.2.relevant := by
    intro p hp hF
    by_contra h
    apply hF
    rcases not_and_or.1 h with h1 | h1
    · rw [hIrr _ (hS p hp).1 h1, norm_zero, zero_mul]
    · rw [hIrr _ (hS p hp).2.1 h1, norm_zero, mul_zero]
  have hmap : ∀ p ∈ S.filter (fun p => p.1.relevant ∧ p.2.relevant),
      (jT p.1, jT p.2) ∈ Finset.Icc 1 D.R.rS ×ˢ Finset.Icc 1 D.R.rS := by
    intro p hp
    obtain ⟨hpS, h1, h2⟩ := Finset.mem_filter.1 hp
    have r1 : p.1 ∈ relSet Y u := Set.mem_inter (hS p hpS).1 h1
    have r2 : p.2 ∈ relSet Y u := Set.mem_inter (hS p hpS).2.1 h2
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hJ _ r1, ?_⟩, Finset.mem_Icc.2 ⟨hJ _ r2, ?_⟩⟩ <;>
      exact Nat.sub_le _ _
  rw [← Finset.sum_filter_of_ne hne, ← Finset.sum_fiberwise_of_maps_to hmap]
  calc _ ≤ ∑ l ∈ Finset.Icc 1 D.R.rS ×ˢ Finset.Icc 1 D.R.rS,
        dpiC X u * massC Y u * (k2A1 large₂ C Ch Cc l.1 * k2A1 large₂ C Ch Cc l.2) := by
        refine Finset.sum_le_sum fun l hl => rank_bound hC hCh hCs hK hType hDel hcos l.1
          (Finset.mem_product.1 hl).1 l.2 (Finset.mem_product.1 hl).2 _ fun p hp => ?_
        obtain ⟨hpF, hpl⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpS, h1, h2⟩ := Finset.mem_filter.1 hpF
        exact ⟨⟨Set.mem_inter (hS p hpS).1 h1, Set.mem_inter (hS p hpS).2.1 h2, (hS p hpS).2.2⟩,
          congrArg Prod.fst hpl, congrArg Prod.snd hpl⟩
    _ = dpiC X u * massC Y u * (∑ j ∈ Finset.Icc 1 D.R.rS, k2A1 large₂ C Ch Cc j) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_product, sq, Finset.sum_mul_sum]
end Formalism.L2.SG.KappaOffDiagonal
