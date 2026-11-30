-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Jid_pow_smul_HK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:06:58.228012+00:00
-- url     : https://prove2.me/submissions/99c713ac-0f6a-4e7c-8001-58b1cc6a54e8

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Theorems.hex_45.hex_84.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_HK
import Theorems.hex_47.hex_3a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_Mon_zero
import Theorems.hex_cb.hex_02.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_JHs
import Theorems.hex_b9.hex_19.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Jid_smul_JHs_le
import Theorems.hex_6b.hex_fc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_prod_sfr
import Theorems.hex_0e.hex_3e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_prod_sfr_mem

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
theorem _root_.solution (u : WeightFamilies.Wt D j) (a : ℕ) : Jid X la w ^ a • HK X la w u = JHs X la w u a := by
  apply le_antisymm
  · induction a with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      intro x hx
      obtain ⟨k, g, hg, rfl⟩ := (mem_Hfr X la w).1 ((mem_HK X la w).1 hx)
      exact (mem_JHs X la w).2 ⟨k, g, mem_Mon_zero X la w hg, rfl⟩
    | succ a ih =>
      rw [pow_succ', Submodule.mul_smul]
      exact (Submodule.smul_mono le_rfl ih).trans (Jid_smul_JHs_le X la w u a)
  · intro x hx
    obtain ⟨n, m, hm, rfl⟩ := (mem_JHs X la w).1 hx
    have h : Mon X la w u a n ≤
        ((Jid X la w ^ a • HK X la w u).restrictScalars (Kp X la N)).comap (frac X la w (n + a)) := by
      refine iSup₂_le fun α hα => ?_
      rw [Submodule.map_le_iff_le_comap]
      intro v hv
      show frac X la w (n + a) (secPow X la w α * v) ∈ Jid X la w ^ a • HK X la w u
      have e : frac X la w (n + a) (secPow X la w α * v) =
          (∏ i, sfr X la w i.succ ^ α i : ↥(Frac0 X la w)) • frac X la w n v := by
        show _ = ((∏ i, sfr X la w i.succ ^ α i : ↥(Frac0 X la w)) : Lw X la w) * _
        rw [coe_prod_sfr, frac_mul, hα, add_comm]
      rw [e]
      exact Submodule.smul_mem_smul (hα ▸ prod_sfr_mem X la w α) (frac_mem_HK X la w hv)
    exact h hm
end Formalism.MainNotions.Gaps.EtaleWeightGaps
