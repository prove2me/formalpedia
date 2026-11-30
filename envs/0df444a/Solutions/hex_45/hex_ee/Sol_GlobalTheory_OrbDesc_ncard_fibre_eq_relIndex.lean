-- Prove2me | solution 1 for GlobalTheory.OrbDesc.ncard_fibre_eq_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:14.048047+00:00
-- url     : https://prove2.me/submissions/daef5ab7-1274-474b-b15a-57d8b87b9107

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_1a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemInterConjIff
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DsumEqZeroOfFibreSums
import Theorems.hex_52.hex_d6.Thm_GlobalTheory_OrbDesc_mem_locPart
import Theorems.hex_a6.hex_cb.Thm_GlobalTheory_OrbDesc_exists_mul_of_mem_sup
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc
variable {H : Type} [Group H]
namespace GlobalTheory.OrbDesc
theorem _root_.solution (T : Subgroup H) {L N : Subgroup H} (hLN : ∀ l ∈ L, ∀ n ∈ N, l * n * l⁻¹ ∈ N)
    {m y : H} (hy : m⁻¹ * y ∈ L ⊔ N) :
    {q : H ⧸ (N ⊓ L) | Quotient.out q ∈ N ∧ DoubleCoset.mk T L (m * Quotient.out q) = DoubleCoset.mk T L y}.ncard =
      (GlobalTheory.LKLoc.locPart T L y).relIndex (GlobalTheory.LKLoc.locPart T (L ⊔ N) y) := by
  set S := GlobalTheory.LKLoc.locPart T (L ⊔ N) y with hS
  have hstab : MulAction.stabilizer S ((y : H) : H ⧸ L) = (GlobalTheory.LKLoc.locPart T L y).subgroupOf S := by
    ext s
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, mem_locPart]
    change (((s : H) * y : H) : H ⧸ L) = _ ↔ _
    rw [eq_comm, QuotientGroup.eq, ← mul_assoc]
    exact ⟨fun h => ⟨(mem_locPart.1 s.2).1, h⟩, fun h => h.2⟩
  rw [Subgroup.relIndex, ← hstab, MulAction.index_stabilizer]
  refine Set.ncard_congr (fun q _ => ((m * Quotient.out q : H) : H ⧸ L)) ?_ ?_ ?_
  · rintro q ⟨hq, he⟩
    obtain ⟨t, ht, l, hl, h⟩ := (DoubleCoset.eq T L _ _).1 he.symm
    have hts : t ∈ S := by
      refine mem_locPart.2 ⟨ht, ?_⟩
      have : y⁻¹ * t * y = (m⁻¹ * y)⁻¹ * Quotient.out q * l⁻¹ := by
        calc y⁻¹ * t * y = y⁻¹ * (t * y * l) * l⁻¹ := by group
          _ = _ := by rw [← h]; group
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hy) (Subgroup.mem_sup_right hq))
        (Subgroup.inv_mem _ (Subgroup.mem_sup_left hl))
    refine ⟨⟨t, hts⟩, ?_⟩
    change ((t * y : H) : H ⧸ L) = _
    rw [h, QuotientGroup.eq]
    have : (t * y)⁻¹ * (t * y * l) = l := by group
    rwa [this]
  · rintro q q' ⟨hq, _⟩ ⟨hq', _⟩ he
    rw [QuotientGroup.eq] at he
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    refine ⟨N.mul_mem (N.inv_mem hq) hq', ?_⟩
    have : (m * Quotient.out q)⁻¹ * (m * Quotient.out q') = (Quotient.out q)⁻¹ * Quotient.out q' := by group
    rwa [this] at he
  · rintro _ ⟨s, rfl⟩
    obtain ⟨hsT, hs⟩ := mem_locPart.1 s.2
    obtain ⟨n, hn, l, hl, hnl⟩ := exists_mul_of_mem_sup hLN (Subgroup.mul_mem _ hy hs)
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul (N ⊓ L) n
    have hsy : (s : H) * y = m * n * l := by
      calc (s : H) * y = m * (m⁻¹ * y * (y⁻¹ * s * y)) := by group
        _ = _ := by rw [hnl]; group
    refine ⟨(n : H ⧸ (N ⊓ L)), ⟨?_, ?_⟩, ?_⟩
    · rw [hj]; exact N.mul_mem hn j.2.1
    · rw [hj, eq_comm, DoubleCoset.eq]
      refine ⟨s, hsT, l⁻¹ * j, L.mul_mem (L.inv_mem hl) j.2.2, ?_⟩
      rw [hsy]; group
    · change _ = (((s : H) * y : H) : H ⧸ L)
      rw [hj, hsy, QuotientGroup.eq]
      have : (m * (n * j))⁻¹ * (m * n * l) = (j : H)⁻¹ * l := by group
      rw [this]
      exact L.mul_mem (L.inv_mem j.2.2) hl
end GlobalTheory.OrbDesc
