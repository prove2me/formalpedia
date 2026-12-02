-- Prove2me | solution 1 for Formalism.L2.DIV.bc_map_mem_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:15:55.009276+00:00
-- url     : https://prove2.me/submissions/54ff4e93-37af-428c-af46-f6e2f528ee67

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_c3.hex_aa.Thm_Formalism_L2_DIV_bc_osmul_map_mem_iff
import Theorems.hex_ae.hex_ae.Thm_Formalism_L2_DIV_bc_map_mem
import Theorems.hex_89.hex_8a.Thm_Formalism_L2_DIV_bc_notMem
import Theorems.hex_98.hex_a2.Thm_Formalism_L2_DIV_lc_mem_locP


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
theorem _root_.solution {σ : Type} (w' : HeightOneSpectrum (𝓞 K')) {T : Submodule (𝓞 K) (MvPolynomial σ K)}
    {F : MvPolynomial σ K} (h : F ∈ Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal T) :
    MvPolynomial.map j F ∈ Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (bcPol j T) := by
  obtain ⟨s, hs, hsx⟩ := (lc_mem_locP _ _ _).1 h
  refine (lc_mem_locP _ _ _).2 ⟨bcO j s, bc_notMem j w' hs, ?_⟩
  exact (bc_osmul_map_mem_iff j _ s F).2 (bc_map_mem j hsx)
end Formalism.L2.DIV
