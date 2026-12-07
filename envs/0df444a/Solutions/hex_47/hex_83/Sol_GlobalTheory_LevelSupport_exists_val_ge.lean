-- Prove2me | solution 1 for GlobalTheory.LevelSupport.exists_val_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:18.486011+00:00
-- url     : https://prove2.me/submissions/dc872b6c-71b0-4d74-b139-570b7db34a59

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Definitions.hex_e5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelFiniteThetaDatumNeZeroFrameAdjointSpec
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_5a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFockVectorHeisenbergAverageIsotropicEqZero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_97.hex_40.Thm_GlobalTheory_ThetaSupport_val_row_lt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
noncomputable section
open GlobalTheory GlobalTheory.LevelSupport
open GlobalTheory.IdemModTwo GlobalTheory.SplitHecke GlobalTheory.ThetaSupport
variable {D : D7}
namespace GlobalTheory.LevelSupport
theorem _root_.solution {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hB : ∀ i k, w (B i k) ≤ 1)
    (hBA : ∀ i k, w ((B * A) i k - if i = k then 1 else 0) < 1) (d : Fin n → K) (j : Fin n) (hj : d j ≠ 0)
    (hd : ∀ i, w (d i) ≤ w (d j)) : ∃ i, w (d j) ≤ w ((A *ᵥ d) i) := by
  by_contra h
  push Not at h
  have h0 : w (d j) ≠ 0 := (Valuation.ne_zero_iff _).2 hj
  have h1 := val_row_lt w ((B * A) j) d j hj hd (hBA j)
  have e1 : (B * A) j ⬝ᵥ d = B j ⬝ᵥ (A *ᵥ d) := by
    change ((B * A) *ᵥ d) j = (B *ᵥ (A *ᵥ d)) j
    rw [Matrix.mulVec_mulVec]
  have h2 : w ((B * A) j ⬝ᵥ d) < w (d j) := by
    rw [e1]
    refine Valuation.map_sum_lt _ h0 fun i _ => ?_
    rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hB j i)).trans_lt (h i)
  have h3 := Valuation.map_sub w ((B * A) j ⬝ᵥ d) ((B * A) j ⬝ᵥ d - d j)
  rw [sub_sub_cancel] at h3
  exact lt_irrefl _ (h3.trans_lt (max_lt h2 h1))
end GlobalTheory.LevelSupport
