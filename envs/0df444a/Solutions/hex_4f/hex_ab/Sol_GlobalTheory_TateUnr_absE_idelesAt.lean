-- Prove2me | solution 1 for GlobalTheory.TateUnr.absE_idelesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:55.49762+00:00
-- url     : https://prove2.me/submissions/60bf1792-5e1a-43ca-af28-93d5775e53f1

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_36.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAbsNormProduct
import Theorems.hex_df.hex_eb.Thm_GlobalTheory_TateUnr_exists_unif_absE
import Theorems.hex_87.hex_7f.Thm_GlobalTheory_TateUnr_absE_locIdele_eq_zpow
import Theorems.hex_67.hex_2e.Thm_GlobalTheory_LFun_ideleAt_eq_prod_locIdele
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_PlaceAbove_absE_locIdele_of_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
noncomputable section
open GlobalTheory GlobalTheory.TateUnr
open GlobalTheory.PlaceAbove (absE_locIdele_of_unit)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TateUnr
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F)
    (l : idelesAt E (evFin F v)),
    ((absE F E l.1 : ℝ≥0) : ℝ) = ∏ w : aboveF (L := E) F v, ((Ideal.absNorm w.1.asIdeal : ℕ) : ℝ) ^ (-ordV v l w) := by
  intro F E _ _ _ _ _ v l
  have h1 : absE F E l.1 = ∏ w ∈ (Formalism.L2.Host.finite_aboveF (L := E) F v).toFinset.attach,
      absE F E (locIdele F w.1 (compW ((Formalism.L2.Host.finite_aboveF (L := E) F v).mem_toFinset.1 w.2) l)) := by
    conv_lhs => rw [← ideleAt_unitFin l.2]
    rw [GlobalTheory.LFun.ideleAt_eq_prod_locIdele, map_prod]
    rfl
  rw [h1, NNReal.coe_prod, Finset.prod_coe_sort_eq_attach]
  refine Finset.prod_congr rfl fun w _ => ?_
  obtain ⟨α, hα, hc⟩ := exists_unif_absE (F := F) w.1
  rw [absE_locIdele_eq_zpow w.1 α _ hα, NNReal.coe_zpow, hc, inv_zpow']
  rfl
end GlobalTheory.TateUnr
