-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Jid_smul_JHs_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:58:00.539282+00:00
-- url     : https://prove2.me/submissions/d4b2da5d-5857-4a8b-b580-d6ecae008df8

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Theorems.hex_a0.hex_4f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_sec_succ_mul_mem_Mon
import Theorems.hex_cb.hex_02.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_JHs
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (u : WeightFamilies.Wt D j) (a : ℕ) : Jid X la w • JHs X la w u a ≤ JHs X la w u (a + 1) := by
  rw [Submodule.smul_le]
  intro r hr x hx
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨i, rfl⟩ := hr
    obtain ⟨n, m, hm, rfl⟩ := (mem_JHs X la w).1 hx
    refine (mem_JHs X la w).2 ⟨n, sec X la w i.succ * m, sec_succ_mul_mem_Mon X la w u a n i hm, ?_⟩
    show frac X la w 1 (sec X la w i.succ) * _ = _
    rw [frac_mul, add_comm 1, add_assoc]
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add r r' _ _ h h' => rw [add_smul]; exact Submodule.add_mem _ h h'
  | smul c r _ h => rw [smul_assoc]; exact Submodule.smul_mem _ c h
end Formalism.MainNotions.Gaps.EtaleWeightGaps
