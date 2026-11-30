-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.cpl_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:09:34.943841+00:00
-- url     : https://prove2.me/submissions/99a0ee6a-a69e-43fa-8b22-4ab11b33070a

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_d2.hex_99.Thm_GlobalTheory_CompanionTheory_LatCpl_exists_pi
import Theorems.hex_ce.hex_a8.Thm_GlobalTheory_CompanionTheory_LatCpl_cpl_of_adic
import Theorems.hex_af.hex_03.Thm_GlobalTheory_CompanionTheory_LatCpl_gA_succ
import Theorems.hex_44.hex_9b.Thm_GlobalTheory_CompanionTheory_LatCpl_exists_sub_mem
import Theorems.hex_1e.hex_ca.Thm_GlobalTheory_CompanionTheory_LatCpl_F_le
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCpl
open CrystallineSemistableComparison.Pb.Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
variable {f ξ l}
variable (f ξ l)
variable {f ξ l}
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {m : ℕ} (h : Hyp f ξ l m) {i : ℕ} (hi : i < m) (hN : Cpl l (F f ξ l M (i + 1))) :
    Cpl l (F f ξ l M i) := by
  haveI := h.dom
  obtain ⟨π, hs, hk⟩ := exists_pi ((F f ξ l M (i + 1)).addSubgroupOf (F f ξ l M i))
    (gF f ξ l M i) (Ideal.Quotient.mk (Ideal.span {ξ})).toAddMonoidHom Ideal.Quotient.mk_surjective
    (fun x => by
      obtain ⟨w, hw⟩ := exists_sub_mem M h hi x.2
      exact ⟨w, AddSubgroup.mem_addSubgroupOf.2 hw⟩)
    (fun w => by
      rw [AddSubgroup.mem_addSubgroupOf]
      refine (gA_succ M h hi w).trans ?_
      show _ ↔ Ideal.Quotient.mk _ w = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton])
  refine Cpl.ext (AddSubgroup.inclusion (F_le M)) π (AddSubgroup.inclusion_injective _) hs
    (fun x => ?_) (fun n q hq => ?_) hN (cpl_of_adic l h.cpl)
  · rw [hk, AddSubgroup.mem_addSubgroupOf]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
  · rw [nsmul_eq_mul] at hq
    exact (mul_eq_zero.1 hq).resolve_left (by
      rw [Nat.cast_pow]
      exact pow_ne_zero _ h.l0)
end GlobalTheory.CompanionTheory.LatCpl
