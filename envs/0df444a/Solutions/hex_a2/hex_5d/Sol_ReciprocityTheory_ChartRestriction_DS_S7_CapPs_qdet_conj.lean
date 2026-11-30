-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.CapPs.qdet_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:33:02.77705+00:00
-- url     : https://prove2.me/submissions/044a6538-6dcd-4666-a612-d675e74cd168

import Definitions.hex_4b.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiCapelliStatement
import Definitions.hex_67.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CapPhi
import Definitions.hex_b0.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ProdOfFnSmul
import Definitions.hex_d6.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasPsA
import Definitions.hex_f9.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPsB
import Definitions.hex_f5.hex_9f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ChainHSlice
import Theorems.hex_41.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_fold_conj
import Theorems.hex_7d.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_lhol_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.S7.CapPs
open ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ
local notation "𝕋" => Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ} [CompactSpace (KG ε)]
namespace ReciprocityTheory.ChartRestriction.DS.S7.CapPs
theorem _root_.solution (A B : 𝕄) (hAB : A * B = 1) (hBA : B * A = 1) (u : ℂ) (F : 𝕄 → ℂ) (z : 𝕄) :
    Formalism.QuantumDeterminants.qdetOp negL u (fun y => F (A * y * B)) z =
      Formalism.QuantumDeterminants.qdetOp (fun a b (G : 𝕄 → ℂ) => fun w => -Lhol (A * Matrix.single a b 1 * B) G w) u F
        (A * z * B) := by
  unfold Formalism.QuantumDeterminants.qdetOp Formalism.QuantumDeterminants.qminorOp
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply]
  congr 1
  rw [fold_conj (fun y => A * y * B) _ _ (fun i G => ?_) F]
  funext y
  unfold Formalism.QuantumDeterminants.Top negL
  rw [GPs.lhol_conj A B hAB hBA]
end ReciprocityTheory.ChartRestriction.DS.S7.CapPs
