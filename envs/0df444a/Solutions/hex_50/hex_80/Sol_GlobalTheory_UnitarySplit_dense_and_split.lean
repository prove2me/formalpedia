-- Prove2me | solution 1 for GlobalTheory.UnitarySplit.dense_and_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:55:52.897592+00:00
-- url     : https://prove2.me/submissions/e6fec24d-cca9-4a0b-9926-444ba477b8b9

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_41.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdelicExtensionOfAlgebraicWeightDefiniteUn
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
import Theorems.hex_a6.hex_59.Thm_GlobalTheory_UnitarySplit_continuous_finPart
import Theorems.hex_18.hex_fe.Thm_GlobalTheory_UnitarySplit_continuous_infPart
import Theorems.hex_05.hex_c5.Thm_GlobalTheory_UnitarySplit_finPart_mul_infPart
import Theorems.hex_97.hex_1c.Thm_GlobalTheory_UnitarySplit_finPart_fin
import Theorems.hex_a7.hex_61.Thm_GlobalTheory_UnitarySplit_infPart_inf
import Theorems.hex_6a.hex_07.Thm_GlobalTheory_UnitarySplit_finPart_inf
import Theorems.hex_be.hex_a5.Thm_GlobalTheory_UnitarySplit_infPart_fin
import Theorems.hex_2d.hex_33.Thm_GlobalTheory_UnitarySplit_dense_rat_inf
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_90.Thm_GlobalTheory_WeightRealExt_dense_rat_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.UnitarySplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.UnitarySplit
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), Dense ((ratU E n : Set (UA E n)) * (finU E n : Set (UA E n))) ∧ Dense {k : infU E n | ∃ γ ∈ ratU E n, cInf k.1 = cInf γ} ∧ (∀ k : infU E n, ∀ g ∈ finU E n, k.1 * g = g * k.1) ∧ ∃ (a : UA E n →* finU E n) (b : UA E n →* infU E n), Continuous a ∧ Continuous b ∧ (∀ x, x = (a x).1 * (b x).1) ∧ ∀ (g : finU E n) (k : infU E n), a (g.1 * k.1) = g ∧ b (g.1 * k.1) = k := by
  intro E _ _ _ n
  refine ⟨GlobalTheory.WeightRealExt.dense_rat_fin, dense_rat_inf, fun k g hg => (GlobalTheory.DefU.fin_mul_inf hg k.2).symm,
    finPart, infPart, continuous_finPart, continuous_infPart, finPart_mul_infPart, fun g k => ⟨?_, ?_⟩⟩
  · rw [map_mul, finPart_fin, finPart_inf, mul_one]
  · rw [map_mul, infPart_fin, infPart_inf, one_mul]
end GlobalTheory.UnitarySplit
