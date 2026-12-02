-- Prove2me | solution 1 for Formalism.L2.DIV.nb_at_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:03.882728+00:00
-- url     : https://prove2.me/submissions/9172eaa5-4974-4ce3-b0c5-29c959281ca8

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_8e.hex_99.Thm_Formalism_L2_DIV_nb_mem_locP
import Theorems.hex_f5.hex_08.Thm_Formalism_L2_DIV_smul_mem_locP_iff_of_notMem
import Theorems.hex_31.hex_95.Thm_Formalism_L2_DIV_nb_mem_at
import Theorems.hex_b9.hex_34.Thm_P2M_Formalism_L2_DIV_actP_smul__c5afa476f548
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
namespace Formalism.L2.DIV
theorem _root_.solution (lam : ι → DomWeight n) (T : Submodule (𝓞 K) (Pol K ι n))
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (w : HeightOneSpectrum (𝓞 K)) :
    Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nbAt lam T M w) = nbAt lam T M w := by
  refine le_antisymm ?_ (lc_le_locP w _)
  intro x hx
  obtain ⟨s, hs, hx⟩ := (nb_mem_locP w _ x).1 hx
  rw [nb_mem_at] at hx ⊢
  intro B hB
  have := hx B hB
  rwa [actP_smul₂, smul_mem_locP_iff_of_notMem w _ hs] at this
end Formalism.L2.DIV
