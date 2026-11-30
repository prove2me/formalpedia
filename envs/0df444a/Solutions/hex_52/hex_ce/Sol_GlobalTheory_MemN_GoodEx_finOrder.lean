-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.finOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:24:10.636078+00:00
-- url     : https://prove2.me/submissions/51dafe2d-1957-4f3e-8f90-8fa6b5fe7165

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Theorems.hex_9a.hex_f4.Thm_GlobalTheory_MemN_GoodEx_pow_deg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.MemN.GoodEx
theorem _root_.solution {x : Fbar g} (hx : x ≠ 0) : IsOfFinOrder x := by
  have h := pow_deg x
  have h1 : 1 < g ^ (minpoly (ZMod g) x).natDegree :=
    Nat.one_lt_pow (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)).ne' (Fact.out : g.Prime).one_lt
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨g ^ (minpoly (ZMod g) x).natDegree - 1, by omega, ?_⟩
  apply mul_right_cancel₀ hx
  rw [← pow_succ, Nat.sub_add_cancel h1.le, h, one_mul]
end GlobalTheory.MemN.GoodEx
