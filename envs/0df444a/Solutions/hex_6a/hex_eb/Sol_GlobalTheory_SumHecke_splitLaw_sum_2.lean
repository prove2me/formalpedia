-- Prove2me | solution 2 for GlobalTheory.SumHecke.splitLaw_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:31:35.757035+00:00
-- url     : https://prove2.me/submissions/6f2cc295-9b1a-4d6c-951c-604fdfd50b28

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentComponentOfGroupElement
import Definitions.hex_f9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilOperatorIdempotentSumVacuumNormalisedSum
import Theorems.hex_07.hex_81.Thm_GlobalTheory_SumHecke_splitLaw_split
import Theorems.hex_d1.hex_7d.Thm_GlobalTheory_SumHecke_splitLaw_zero
import Theorems.hex_84.hex_e1.Thm_GlobalTheory_SumHecke_splitLaw_add
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SumHecke
open GlobalTheory.SplitScalar GlobalTheory.SplitHecke
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
namespace GlobalTheory.SumHecke
theorem _root_.solution (hW : IsWeilDatumO ψ S T χS χT om) {e : AE D} (he : GlobalTheory.PlaceModelSum.IsOrthSum e)
    (hec : e * cA D e = 0) : SplitLaw ψ χS χT om e := by
  classical
  obtain ⟨ι, P, es, h1, h2, rfl⟩ := he
  induction P using Finset.induction_on with
  | empty => exact splitLaw_zero
  | insert i P hi ih =>
    have h1' : ∀ j ∈ P, IsSplitIdem D (es j) := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have h2' : ∀ j ∈ P, ∀ k ∈ P, k ≠ j → es j * es k = 0 := fun j hj k hk =>
      h2 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have hi' := h1 i (Finset.mem_insert_self i P)
    have hb : (∑ j ∈ P, es j) * ∑ j ∈ P, es j = ∑ j ∈ P, es j :=
      GlobalTheory.PlaceModelSum.IsOrthSum.idem ⟨ι, P, es, h1', h2', rfl⟩
    have hab : es i * ∑ j ∈ P, es j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => h2 i (Finset.mem_insert_self i P) j (Finset.mem_insert_of_mem hj)
        fun h => hi (h ▸ hj)
    rw [Finset.sum_insert hi] at hec ⊢
    generalize (∑ j ∈ P, es j) = b at *
    have hb' : cA D b * cA D b = cA D b := by rw [← RingHom.map_mul, hb]
    have hab' : cA D (es i) * cA D b = 0 := by rw [← RingHom.map_mul, hab, RingHom.map_zero]
    rw [RingHom.map_add] at hec
    have hbc : b * cA D b = 0 := by
      have : b * cA D b = (b * (es i + b)) * (cA D b * (cA D (es i) + cA D b)) := by
        rw [mul_add, mul_add, mul_comm b (es i), hab, hb, mul_comm (cA D b) (cA D (es i)), hab', hb', zero_add, zero_add]
      rw [this, mul_mul_mul_comm, hec, mul_zero]
    have habc : es i * cA D b = 0 := by
      have : es i * cA D b = (es i * (es i + b)) * (cA D b * (cA D (es i) + cA D b)) := by
        rw [mul_add, mul_add, hab, hi'.1, mul_comm (cA D b) (cA D (es i)), hab', hb', zero_add, add_zero]
      rw [this, mul_mul_mul_comm, hec, mul_zero]
    exact splitLaw_add hW hi'.1 hb hi'.2.1 hbc hab habc (splitLaw_split hW hi') (ih h1' h2' hbc)
end GlobalTheory.SumHecke
