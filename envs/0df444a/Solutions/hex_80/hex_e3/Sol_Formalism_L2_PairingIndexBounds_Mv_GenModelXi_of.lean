-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Mv.GenModelXi_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:40:54.515811+00:00
-- url     : https://prove2.me/submissions/f6cfd8c1-316a-4067-a61e-828415a4b0b8

import Definitions.hex_99.hex_85.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_MovesU
import Definitions.hex_6e.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_GenModelXiOf
import Theorems.hex_6e.hex_82.Thm_Formalism_L2_PairingIndexBounds_Mv_fixed_of_good
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ab.hex_69.Thm_Formalism_L2_PairingIndexBounds_Mv_heisenberg_unitary_holds
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
namespace Formalism.L2.PairingIndexBounds.Mv
theorem _root_.solution (hXE : XiExists) (hMU : MovesU) (hExt : ExtendLin) : GenModelXi := by
  intro V _ _ H α Λ₀ M ι Λ Y vol hH θ hθ hfam
  classical
  refine hExt ℂ (M → ℂ) (V → ℂ) ι (fun i => Set.indicator (Y i) 1)
    (fun i => ((Real.sqrt (vol i) : ℝ) : ℂ) • inter H α Λ₀ (Λ i) θ) ?_
  intro s r hr
  obtain ⟨A, B, φ, hA, hB, g0, hs⟩ := hfam s
  obtain ⟨hbc, hheis⟩ := heisenberg_unitary_holds V H α A B hH hA hB
  obtain ⟨hfa, hfb⟩ := fixed_of_good H α A B Λ₀ g0 θ hθ
  obtain ⟨Xi, hXi, -⟩ := hXE ℂ A B (V → ℂ) (cU H A B) (wA H α A) (wB H α B) hbc hheis
    (Λ₀.addSubgroupOf A) θ hfa hfb
  obtain ⟨Xi', hXi'⟩ := LinearMap.exists_extend Xi
  have hterm : ∀ i ∈ s, ((Real.sqrt (vol i) : ℝ) : ℂ) • inter H α Λ₀ (Λ i) θ =
      Xi' (ind (((Λ i).addSubgroupOf A : AddSubgroup A) : Set A)) := by
    intro i hi
    obtain ⟨gi, hfin, hmem, hvol⟩ := hs i hi
    obtain ⟨h, hpos, heq⟩ := hMU V H α A B Λ₀ (Λ i) hH hA hB g0 gi hfin θ hθ Xi hXi
    have e1 : Xi' (ind (((Λ i).addSubgroupOf A : AddSubgroup A) : Set A)) = Xi ⟨_, h⟩ := by
      rw [← hXi']; rfl
    rw [e1, heq, hvol, smul_smul]
    have hs0 : Real.sqrt (volA A Λ₀ (Λ i)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs0, Complex.ofReal_one, one_smul]
  rw [Finset.sum_congr rfl fun i hi => by rw [hterm i hi]]
  simp_rw [← map_smul]
  rw [← map_sum]
  have hz : ∑ i ∈ s, r i • (ind (((Λ i).addSubgroupOf A : AddSubgroup A) : Set A) : A → ℂ) = 0 := by
    funext a
    have := congrFun hr (φ a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨-, -, hmem, -⟩ := hs i hi
    congr 1
    unfold ind
    simp only [SetLike.mem_coe, AddSubgroup.mem_addSubgroupOf, Set.indicator, Pi.one_apply]
    by_cases ha : (a : V) ∈ Λ i
    · rw [if_pos ha, if_pos ((hmem a).1 ha)]
    · rw [if_neg ha, if_neg (fun h => ha ((hmem a).2 h))]
  rw [hz, map_zero]
end Formalism.L2.PairingIndexBounds.Mv
