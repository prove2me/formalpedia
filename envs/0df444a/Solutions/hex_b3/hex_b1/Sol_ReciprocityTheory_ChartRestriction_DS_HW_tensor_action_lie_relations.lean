-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.tensor_action_lie_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:49:09.283446+00:00
-- url     : https://prove2.me/submissions/cf99eef9-663a-45e8-8893-209644ebf0e6

import Definitions.hex_22.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_HighestWeightDifferencesNat
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
import Theorems.hex_e7.hex_68.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensor_action_mul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
section Shift
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
end Shift
section Dual
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Dual
section Tens
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]
private lemma tensAct_apply_eq_add_sum_smul (A : Fin n → Fin n → Module.End ℂ V) (D : Fin n → Fin n → Matrix ι ι ℂ)
    (a b : Fin n) (x : PiLp 2 (fun _ : ι => V)) (i : ι) :
    tensAct A D a b x i = A a b (x i) + ∑ j, D a b i j • x j := by
  simp [tensAct, LinearMap.pi_apply]
end Tens
end ReciprocityTheory.ChartRestriction.DS.HW
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution [DecidableEq ι] {A : Fin n → Fin n → Module.End ℂ V} {D : Fin n → Fin n → Matrix ι ι ℂ}
    (hA : Formalism.REAL.KRel ε A) (hD : Formalism.REAL.KRel ε D) : Formalism.REAL.KRel ε (tensAct A D) := by
  intro a b c d hab hcd
  refine LinearMap.ext fun x => PiLp.ext fun i => ?_
  have key : tensAct A D a b (tensAct A D c d x) i - tensAct A D c d (tensAct A D a b x) i =
      (A a b (A c d (x i)) - A c d (A a b (x i))) +
        ∑ k, ((D a b * D c d) i k - (D c d * D a b) i k) • x k := by
    rw [tensor_action_mul_apply, tensor_action_mul_apply]
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  have hA' : A a b (A c d (x i)) - A c d (A a b (x i)) =
      ((if b = c then A a d else 0) - (if d = a then A c b else 0)) (x i) := by
    rw [← hA a b c d hab hcd]
    rfl
  have hD' : ∀ k, (D a b * D c d) i k - (D c d * D a b) i k =
      ((if b = c then D a d else 0) - (if d = a then D c b else 0)) i k := fun k => by
    rw [← hD a b c d hab hcd]
    rfl
  show tensAct A D a b (tensAct A D c d x) i - tensAct A D c d (tensAct A D a b x) i = _
  rw [key, hA']
  simp only [hD']
  by_cases hbc : b = c <;> by_cases hda : d = a <;>
    simp [hbc, hda, tensAct_apply_eq_add_sum_smul, sub_smul, Finset.sum_sub_distrib] <;> abel
end ReciprocityTheory.ChartRestriction.DS.HW
