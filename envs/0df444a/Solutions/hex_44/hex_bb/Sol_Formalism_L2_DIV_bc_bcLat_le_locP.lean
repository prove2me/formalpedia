-- Prove2me | solution 1 for Formalism.L2.DIV.bc_bcLat_le_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:54:13.707435+00:00
-- url     : https://prove2.me/submissions/a6280ecc-5aea-4662-b6d3-dee5d386a4f9

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_5b.hex_13.Thm_Formalism_L2_DIV_bc_bcV_osmul
import Theorems.hex_85.hex_fa.Thm_Formalism_L2_DIV_bc_bcLat_eq
import Theorems.hex_20.hex_ff.Thm_Formalism_L2_DIV_bc_bcV_mem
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
theorem _root_.solution {n : ℕ} (w' : HeightOneSpectrum (𝓞 K')) {A A' : Submodule (𝓞 K) (Fin n → K)}
    (h : A ≤ Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal A') : bcLat j A ≤ Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (bcLat j A') := by
  rw [bc_bcLat_eq, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hsx⟩ := (lc_mem_locP _ _ _).1 (h hx)
  refine (lc_mem_locP _ _ _).2 ⟨bcO j s, bc_notMem j w' hs, ?_⟩
  rw [← bc_bcV_osmul]
  exact bc_bcV_mem j hsx
end Formalism.L2.DIV
