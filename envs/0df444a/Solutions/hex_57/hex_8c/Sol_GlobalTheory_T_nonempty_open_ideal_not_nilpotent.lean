-- Prove2me | solution 1 for GlobalTheory.T.nonempty_open_ideal_not_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:42:13.538425+00:00
-- url     : https://prove2.me/submissions/2855f0f4-536a-4bcc-b780-af835a4ea61f

import Mathlib
import Definitions.hex_d6.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonemptyOpenIdealNotNilpotent
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_b9.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonemptyOpenIdealNotNilpotentStatement
import Theorems.hex_47.hex_5f.Thm_GlobalTheory_CompanionTheory_GE_NonIso_exists_ideal_not_pow_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ {X : Scheme.{0}} (J : X.IdealSheafData) (W : J.subscheme.Opens), (W : Set J.subscheme).Nonempty → ∃ J₀ : X.IdealSheafData, (∀ (V : X.affineOpens) (f : Γ(X, V)), f ∈ J₀.ideal V → J.subschemeι ⁻¹ᵁ X.basicOpen f ≤ W) ∧ ∀ m, ¬ powIdeal J₀ m ≤ J := by
  first | exact @GlobalTheory.CompanionTheory.GE.NonIso.exists_ideal_not_pow_le | exact GlobalTheory.CompanionTheory.GE.NonIso.exists_ideal_not_pow_le | (intros; apply GlobalTheory.CompanionTheory.GE.NonIso.exists_ideal_not_pow_le <;> assumption)
