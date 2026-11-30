-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CentralDom.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:05:01.809798+00:00
-- url     : https://prove2.me/submissions/cec50199-700f-4ce0-be8a-4945b1f04c6d

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_53.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPowTendstoZero
import Definitions.hex_7d.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralStrictlyDominantExists
import Theorems.hex_09.hex_af.Thm_GlobalTheory_CompanionTheory_CentralDom_coe_diagPow
import Theorems.hex_b2.hex_d0.Thm_GlobalTheory_CompanionTheory_CentralDom_diagPow_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CentralDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.CentralDom
theorem _root_.solution (l : Fin N → ℤ) (y : GL (Fin N) k) (i j : Fin N) :
    ((Zls.diagPow k N l * y * (Zls.diagPow k N l)⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j =
      ((Zls.unifU k ^ (l i - l j) : kˣ) : k) * (y : Matrix (Fin N) (Fin N) k) i j := by
  rw [← diagPow_neg, Units.val_mul, Units.val_mul, coe_diagPow, coe_diagPow, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.neg_apply, sub_eq_add_neg, _root_.zpow_add, Units.val_mul]
  ring
end GlobalTheory.CompanionTheory.CentralDom
