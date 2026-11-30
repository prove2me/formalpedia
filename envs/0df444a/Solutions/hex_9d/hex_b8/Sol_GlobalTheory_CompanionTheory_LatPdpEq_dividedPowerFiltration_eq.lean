-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatPdpEq.dividedPowerFiltration_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:09:38.754063+00:00
-- url     : https://prove2.me/submissions/a6b5ca36-96b9-4f55-ac0b-169f023af396

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_5c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerFiltrationSpanPow
import Definitions.hex_06.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeXiMulDpowSucc
import Definitions.hex_b1.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationComapSpanPow
import Theorems.hex_0d.hex_32.Thm_GlobalTheory_CompanionTheory_LatPdpEq_dpE_eq_zero
import Theorems.hex_a5.hex_b2.Thm_P2M_GlobalTheory_CompanionTheory_LatPdpEq___mem_7e1f0342407e
import Theorems.hex_51.hex_eb.Thm_GlobalTheory_CompanionTheory_LatPdpEq_dpA_mem_pdP
import Theorems.hex_d6.hex_d9.Thm_GlobalTheory_CompanionTheory_LatPdpEq_exists_rep_high
import Theorems.hex_ec.hex_d0.Thm_P2M_CrystallineSemistableComparison_Pb_Lat_____f16bd60a9c33
import Theorems.hex_82.hex_36.Thm_P2M_CrystallineSemistableComparison_Pb_Lat___dpA_837ee9b15a2f
import Theorems.hex_53.hex_e3.Thm_P2M_CrystallineSemistableComparison_Pb_Lat___ofW_7672a20b59cc
import Theorems.hex_ab.hex_7e.Thm_P2M_GlobalTheory_CompanionTheory_DPFiltration_pdP__B_ec9b6045b2bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatPdpEq
namespace GlobalTheory.CompanionTheory.LatPdpEq
theorem _root_.solution : ∀ {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ) (m : ℕ),
    Lat.Hyp f ξ l m → ∀ hc : Lat.DPClosed (Lat.ι f ξ l M) (Lat.γB f ξ), ∀ r : ℕ,
    pdP (Lat.γ f ξ l M hc) r = (Ideal.span {f ξ ^ r}).comap (Lat.ι f ξ l M) := by
  intro W B _ _ _ f ξ l M m h hc r
  have hl : l ≠ 0 := fun e => h.l0 (by simp [e])
  apply le_antisymm
  · intro x hx
    have hdp : IsDPMorphism (Lat.γ f ξ l M hc) (Lat.γB f ξ) (Lat.ι f ξ l M) :=
      ⟨Ideal.map_le_iff_le_comap.2 le_rfl, fun {n} a ha => (Lat.ι_γ f ξ l M hc ha).symm⟩
    have := dividedPowerFiltration_map hdp r hx
    rwa [GlobalTheory.CompanionTheory.DPFiltration.pdP_γB f ξ r] at this
  · intro x hx
    obtain ⟨c, e⟩ := exists_rep_high h hl (ι_mem f ξ l M x) hx (min r m) (by omega) (by omega)
    have hx' : x = ∑ i ∈ Finset.Ico (min r m) (m + 1), Lat.ofW f ξ l M (c i) * Lat.dpA f ξ l M i := by
      apply Lat.ι_injective f ξ l M
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Lat.ι_ofW, Lat.ι_dpA]
    rw [hx']
    refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    by_cases hir : r ≤ i
    · exact dpA_mem_pdP f ξ l M hl hc hir
    · have : Lat.dpA f ξ l M i = 0 := by
        apply Lat.ι_injective f ξ l M
        rw [Lat.ι_dpA, map_zero]
        exact dpE_eq_zero f ξ l M h.nil (by omega)
      rw [this]
      exact Ideal.zero_mem _
end GlobalTheory.CompanionTheory.LatPdpEq
