-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.tensor_pure_highest_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:34:06.447037+00:00
-- url     : https://prove2.me/submissions/1f62e1de-1f02-4a18-8d15-d46806a48516

import Definitions.hex_22.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_HighestWeightDifferencesNat
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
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
theorem _root_.solution {A : Fin n → Fin n → Module.End ℂ V} {D : Fin n → Fin n → Matrix ι ι ℂ}
    {μA μD : Fin n → ℝ} {p : V} {g : ι → ℂ} (hp : Formalism.REAL.KHighest ε A μA p)
    (hgw : ∀ a, D a a *ᵥ g = ((μD a : ℝ) : ℂ) • g) (hgh : ∀ a b, a < b → ε a = ε b → D a b *ᵥ g = 0) :
    Formalism.REAL.KHighest ε (tensAct A D) (μA + μD) (WithLp.toLp 2 (fun i => g i • p) : PiLp 2 (fun _ : ι => V)) := by
  refine ⟨fun a => PiLp.ext fun i => ?_, fun a b hab he => PiLp.ext fun i => ?_⟩
  · have h1 := congrFun (hgw a) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    rw [tensAct_apply_eq_add_sum_smul, PiLp.smul_apply]
    simp only [PiLp.toLp_apply]
    rw [map_smul, hp.1 a]
    simp_rw [smul_smul]
    rw [← Finset.sum_smul, h1, ← add_smul]
    congr 1
    simp only [Pi.add_apply, Complex.ofReal_add]
    ring
  · have h1 := congrFun (hgh a b hab he) i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    rw [tensAct_apply_eq_add_sum_smul]
    simp only [PiLp.toLp_apply, PiLp.zero_apply]
    rw [map_smul, hp.2 a b hab he, smul_zero, zero_add]
    simp_rw [smul_smul]
    rw [← Finset.sum_smul, h1, zero_smul]
end ReciprocityTheory.ChartRestriction.DS.HW
