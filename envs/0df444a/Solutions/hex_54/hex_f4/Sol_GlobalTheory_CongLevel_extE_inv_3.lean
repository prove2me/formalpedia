-- Prove2me | solution 3 for GlobalTheory.CongLevel.extE_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:44:49.525547+00:00
-- url     : https://prove2.me/submissions/7965d317-2892-4859-a083-c114a86317c1

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.CongLevel
variable {k : Type} [CommRing k] {n : ℕ} (c : ℕ)
theorem solution (κ : (Fin n → k) ≃ₗ[k] (Fin n → k)) : (extE c κ)⁻¹ = extE c κ⁻¹ := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold extE; first | rfl | omega | ring | norm_num | simp_all | grind)
