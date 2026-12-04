-- Prove2me | solution 1 for Formalism.L2.Col.brp_index_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:22:23.433175+00:00
-- url     : https://prove2.me/submissions/58fa913a-cf7e-44dc-b70f-354fe20dd353

import Mathlib
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_5d.hex_83.Def_Formalism_MonomialMeanResidues_ZerosPerVariable
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Theorems.hex_72.hex_79.Thm_Formalism_L2_Col_brp_stdHL_frameOK
import Theorems.hex_1b.hex_39.Thm_Formalism_L2_Col_brp_rank_std
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_93.hex_5f.Thm_Formalism_L2_Col_isLattice_ne_bot
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_d9.hex_5c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_with_lattice_index


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (E : Type) [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable [IsTotallyComplex E]
namespace Formalism.L2.Col
theorem _root_.solution (L L' : Submodule (𝓞 E) (Fin n → E)) (hle : L ≤ L') (hL : Submodule.IsLattice E L)
    (hL' : Submodule.IsLattice E L') (hn : 0 < n) :
    (stdHL E L).mu = (stdHL E L').mu - 2 * Real.log (L.toAddSubgroup.relIndex L'.toAddSubgroup : ℝ) /
      ((Module.finrank ℚ E : ℝ) * (n : ℝ)) := by
  have : Nontrivial (Fin n → E) := Pi.nontrivial_at ⟨0, hn⟩
  have h := (with_lattice_index E (stdHL E L') L (brp_stdHL_frameOK E L') hL'.fg hle (isLattice_ne_bot hL)).2
    (by rw [show (withL (stdHL E L') L).rank = (stdHL E L).rank from rfl, brp_rank_std E L hL, brp_rank_std E L' hL'])
  rw [brp_rank_std E L' hL'] at h
  exact h
end Formalism.L2.Col
