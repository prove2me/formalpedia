-- Prove2me | solution 1 for Formalism.L2.DIV.map_mem_localized_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:55:15.070161+00:00
-- url     : https://prove2.me/submissions/e860c45b-77d6-4fbf-9071-fa5f4d8b49be

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_f2.hex_73.Thm_Formalism_L2_DIV_bc_coe_bcO
import Theorems.hex_89.hex_8a.Thm_Formalism_L2_DIV_bc_notMem
import Theorems.hex_98.hex_a2.Thm_Formalism_L2_DIV_lc_mem_locP
import Theorems.hex_a3.hex_db.Thm_Formalism_L2_DIV_lc_mem_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
namespace Formalism.L2.DIV
theorem _root_.solution (w' : HeightOneSpectrum (𝓞 K')) {x : K}
    (h : x ∈ Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal (1 : Submodule (𝓞 K) K)) :
    j x ∈ Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (1 : Submodule (𝓞 K') K') := by
  obtain ⟨s, hs, hsx⟩ := (lc_mem_locP _ _ _).1 h
  obtain ⟨r, hr⟩ := (lc_mem_one_iff _).1 hsx
  refine (lc_mem_locP _ _ _).2 ⟨bcO j s, bc_notMem j w' hs, (lc_mem_one_iff _).2 ⟨bcO j r, ?_⟩⟩
  rw [bc_coe_bcO, hr, Algebra.smul_def, Algebra.smul_def, map_mul, bc_coe_bcO]
end Formalism.L2.DIV
