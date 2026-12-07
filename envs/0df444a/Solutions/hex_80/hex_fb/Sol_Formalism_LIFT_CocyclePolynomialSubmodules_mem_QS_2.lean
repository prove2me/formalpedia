-- Prove2me | solution 2 for Formalism.LIFT.CocyclePolynomialSubmodules.mem_QS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:20.985551+00:00
-- url     : https://prove2.me/submissions/aba36e9f-146d-4f6b-8753-5f5937b70b57

import Definitions.hex_ef.hex_80.Def_Formalism_LagrangeIdealLifts_Statement
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_c9.hex_bc.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_UClaim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.LIFT
open Formalism.LIFT.CocyclePolynomialSubmodules
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A]
  {B : Base ℓ A} {M : ℕ} {D : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D]
  [IsScalarTower ℤ_[ℓ] A D] (W : WD B M D)
theorem solution {y : D} : y ∈ QS W ↔ W.QInv y := by 
  exact Iff.rfl
