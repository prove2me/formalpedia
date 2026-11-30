-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.sinv_of_swt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:29:26.4263+00:00
-- url     : https://prove2.me/submissions/76730adf-1ca5-4375-959b-c24d01d28e4a

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
import Definitions.hex_e5.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SinvOfSwt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution (hC : SChain) (hP : SPsi) (hS : SStokes) (hG : AGood) (hW : SWt) : SInv := by
  intro L' _ _ N k ω hω
  refine ⟨hG hS L' N (k + 1) ω hω, ?_⟩
  intro hk n h z hz hpz
  obtain ⟨a, ha, hev⟩ := hW L' N k hk ω hω
  have hcz : IsCyc (cmap (stab (𝓞 L') n N h) (k + 1) z) := by
    unfold IsCyc at hz ⊢
    rw [hC.2.1, hz, map_zero]
  rw [hev _ hcz]
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨hb, hst, hps⟩ := ha j hj
  rw [hst n N h z hz]
  have e1 := hb _ _ (hP (𝓞 L') 1 n k (by omega) z hz hpz)
  rw [map_sub, map_smul, hps (1 + 1) n z (by norm_num) hz, hst n _ _ z hz, smul_eq_mul] at e1
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have h4 : (4 : ℝ) ≤ 2 ^ j := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj2
  push_cast at e1
  have hx : ((2 : ℝ) ^ j - 2) * a j n z = 0 := by
    norm_num at e1
    linarith
  exact (mul_eq_zero.mp hx).resolve_left (by linarith)
end PositivityTheory.KB.BlockInvariants
