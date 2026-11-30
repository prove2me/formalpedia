-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.card_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:18:01.887167+00:00
-- url     : https://prove2.me/submissions/99cde253-4166-46d7-a581-204e41231b3a

import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_52.hex_93.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HadamardUnitDiagonalDetLeOne
import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
theorem _root_.solution {n : ℕ} (Gm : Matrix (Fin n) (Fin n) (𝓞 E)) (h : Gm.det ≠ 0) :
    Nat.card ((Fin n → 𝓞 E) ⧸ LinearMap.range (Matrix.mulVecLin Gm)) = (Algebra.norm ℤ Gm.det).natAbs := by
  have hinj : Function.Injective (Matrix.mulVecLin Gm) := fun a b hab ↦ by
    have : Gm *ᵥ (a - b) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hab
    exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero h this)
  set N : Submodule ℤ (Fin n → 𝓞 E) := (LinearMap.range (Matrix.mulVecLin Gm)).restrictScalars ℤ with hN
  let e : (Fin n → 𝓞 E) ≃ₗ[ℤ] N := (LinearEquiv.ofInjective (Matrix.mulVecLin Gm) hinj).restrictScalars ℤ
  have key := Submodule.natAbs_det_equiv N e
  have hq : Nat.card ((Fin n → 𝓞 E) ⧸ N) = Nat.card ((Fin n → 𝓞 E) ⧸ LinearMap.range (Matrix.mulVecLin Gm)) :=
    Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv ℤ (LinearMap.range (Matrix.mulVecLin Gm))).toEquiv
  rw [← hq, ← key]
  have hmap : (N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin n → 𝓞 E) →+ N)) =
      (Matrix.mulVecLin Gm).restrictScalars ℤ := by
    ext x
    rfl
  rw [hmap, LinearMap.det_restrictScalars, ← Matrix.toLin'_apply', LinearMap.det_toLin']
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
