-- Prove2me | solution 1 for Formalism.L2.DIV.localized_baseChange_eq_of_localized_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:00.979371+00:00
-- url     : https://prove2.me/submissions/ada8f8b8-915c-4c71-9dbd-ee0362f30c26

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_44.hex_bb.Thm_Formalism_L2_DIV_bc_bcLat_le_locP
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP
import Theorems.hex_d8.hex_98.Thm_Formalism_L2_DIV_localization_mono
import Theorems.hex_3c.hex_86.Thm_Formalism_L2_DIV_localized_localized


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
theorem _root_.solution {n : ℕ} (w' : HeightOneSpectrum (𝓞 K')) {A A' : Submodule (𝓞 K) (Fin n → K)}
    (h : Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal A = Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal A') :
    Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (bcLat j A) = Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (bcLat j A') := by
  apply le_antisymm
  · rw [← localized_localized w' (bcLat j A')]
    exact localization_mono _ (bc_bcLat_le_locP j w' (h ▸ lc_le_locP _ A))
  · rw [← localized_localized w' (bcLat j A)]
    exact localization_mono _ (bc_bcLat_le_locP j w' (h ▸ lc_le_locP _ A'))
end Formalism.L2.DIV
