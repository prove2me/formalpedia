-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.ellA_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:07:26.703717+00:00
-- url     : https://prove2.me/submissions/eb3d5b32-e260-457b-9b9a-d3ca8fcff48f

import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_08.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_PsiGen
import Theorems.hex_c6.hex_d5.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mulVec_apply_of_row
import Theorems.hex_e4.hex_1c.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mul_apply_of_col
import Theorems.hex_61.hex_fb.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mul_apply_of_row
import Theorems.hex_94.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_block
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open Formalism.QuantumDeterminants.WeylGroupFacts
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
theorem _root_.solution {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {h m : Mat k r}
    (hh : h ∈ UWset k r z) (hm : m ∈ Nset k r) (a : Fin r) :
    Formalism.MainNotions.S.ellA k r z (h * m * h⁻¹) a = Formalism.MainNotions.S.ellA k r z m a := by
  have hb := uw_block hh
  have hb' := uw_block (uw_inv hh)
  have hz' : h⁻¹ *ᵥ z = z := (uw_inv hh).2.2
  have hrow : ∀ p, h (Formalism.QuantumDeterminants.eI k r a) p = if Formalism.QuantumDeterminants.eI k r a = p then 1 else 0 :=
    fun p => hb.2 _ p (Or.inl (show (Formalism.QuantumDeterminants.eI k r a).val < r from a.isLt))
  unfold Formalism.MainNotions.S.ellA
  split_ifs with h1
  · have hcol : ∀ q, h⁻¹ q (Formalism.QuantumDeterminants.eI k r ⟨a.val + 1, h1⟩) =
        if q = Formalism.QuantumDeterminants.eI k r ⟨a.val + 1, h1⟩ then 1 else 0 :=
      fun q => hb'.1 q _ (Or.inl (show (Formalism.QuantumDeterminants.eI k r ⟨a.val + 1, h1⟩).val < r from h1))
    rw [mul_apply_of_col _ _ _ hcol, mul_apply_of_row _ _ _ hrow]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_apply_of_row _ _ hrow, hz']
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
