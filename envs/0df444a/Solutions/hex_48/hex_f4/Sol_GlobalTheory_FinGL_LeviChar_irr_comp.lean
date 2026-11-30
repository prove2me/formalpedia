-- Prove2me | solution 1 for GlobalTheory.FinGL.LeviChar.irr_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:53:54.660132+00:00
-- url     : https://prove2.me/submissions/e8ca3eea-10d1-4d28-a240-2333cdbd1472

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDiagActEq
import Definitions.hex_0a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingSelfIrreducibleAlgClos
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsStandardUnipotentRadicalBijOnNilradicalStatement
import Definitions.hex_6d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveExtendZeroOfSumUnipotentRadical
import Definitions.hex_10.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterOfProductStatement
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularPrimitiveCharacters
import Theorems.hex_da.hex_c1.Thm_GlobalTheory_FinGL_LeviChar_exists_blocks
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_FinGL_LeviChar_act_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI Formalism.L2.DIV GlobalTheory.FinGL
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviChar
variable {F : Type} [Field F] {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.FinGL.LeviChar
theorem _root_.solution {b : Fin r → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin r) (he : ∀ x y, b (e x) = b (e y) ↔ x.1 = y.1)
    {σ : Representation ℂ (blockTri (κ := F) b) V} (hσ : IsCuspDatum b σ) :
    Representation.IsIrreducible (σ.comp (diagHom b e he) : Representation ℂ (∀ a, GL (Fin (d a)) F) V) := by
  have hi := hσ.irr
  let φ : Subrepresentation (σ.comp (diagHom b e he) : Representation ℂ (∀ a, GL (Fin (d a)) F) V) ≃o
      Subrepresentation σ :=
    { toFun := fun W => ⟨W.toSubmodule, fun p v hv => by
        obtain ⟨x, hx⟩ := exists_blocks b e he p
        rw [act_eq e he hσ p x hx]
        exact W.apply_mem_toSubmodule x hv⟩
      invFun := fun W => ⟨W.toSubmodule, fun x v hv => W.apply_mem_toSubmodule (diagHom b e he x) hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact φ.isSimpleOrder_iff.2 hi
end GlobalTheory.FinGL.LeviChar
