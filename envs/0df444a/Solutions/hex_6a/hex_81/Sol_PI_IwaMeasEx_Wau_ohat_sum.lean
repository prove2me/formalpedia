-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.ohat_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:02:55.248456+00:00
-- url     : https://prove2.me/submissions/ea8d0808-db62-45fd-bee1-117223f8d56d

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]

theorem solution {κ : Type*} (s : Finset κ) {f : κ → FiniteAdeleRing (𝓞 F) F} (hf : ∀ i ∈ s, f i ∈ Ohat F) :
    ∑ i ∈ s, f i ∈ Ohat F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro v
    exact (v.adicCompletionIntegers F).zero_mem
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    intro v
    have : (f j + ∑ i ∈ s, f i) v = f j v + (∑ i ∈ s, f i) v := rfl
    rw [this]
    exact add_mem (h1 v) (h2 v)

