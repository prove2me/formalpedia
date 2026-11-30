-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.ohat_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:54:01.46863+00:00
-- url     : https://prove2.me/submissions/d2db2f70-e681-42af-8193-b83d0a6a6460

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

theorem solution {a : FiniteAdeleRing (𝓞 F) F} (ha : a ∈ Ohat F) (m : ℕ) : m • a ∈ Ohat F := by
  intro v
  have h := ha v
  have : (m • a) v = m • a v := rfl
  rw [this]
  exact nsmul_mem h m

