-- Prove2me | solution 1 for Formalism.L2.DIV.nb_sandwich_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:53:41.593048+00:00
-- url     : https://prove2.me/submissions/72b48466-bb46-4e00-83ec-9ae44d4459e6

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_f5.hex_20.Thm_Formalism_L2_DIV_lc_sandwich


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
theorem _root_.solution (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ τ, (∀ x ∈ M τ, d • x ∈ colLat (1 : GL (Fin n) K)) ∧
      (∀ x ∈ colLat (1 : GL (Fin n) K), d • x ∈ M τ) := by
  classical
  choose d hd0 hd1 hd2 using fun τ => lc_sandwich (M τ) (hM τ)
  refine ⟨∏ τ, d τ, Finset.prod_ne_zero_iff.mpr fun τ _ => hd0 τ, fun τ => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ τ), mul_smul]
    exact Submodule.smul_mem _ _ (hd1 τ x hx)
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ τ), mul_smul]
    exact Submodule.smul_mem _ _ (hd2 τ x hx)
end Formalism.L2.DIV
