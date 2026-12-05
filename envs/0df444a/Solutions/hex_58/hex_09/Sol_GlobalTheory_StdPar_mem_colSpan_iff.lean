-- Prove2me | solution 1 for GlobalTheory.StdPar.mem_colSpan_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:48:13.378468+00:00
-- url     : https://prove2.me/submissions/b03216a3-b41e-4370-8aac-556a0b700ca9

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ComplexConjugate
open GlobalTheory GlobalTheory.StdPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable (X Y : Matrix (Fin n) (Fin r) E) (S : Finset (Fin r))
variable {σ J X Y}
omit [NumberField E]
namespace GlobalTheory.StdPar
theorem _root_.solution {k : Fin r} {y : Fin n → AF F ⊗[F] E} :
    y ∈ colSpan F X {i | i ≤ k} ↔ ∃ a, adMat F (initCols X k) *ᵥ a = y := by
  have : (fun i => (adMat F X)ᵀ i) '' {i | i ≤ k} = Set.range (adMat F (initCols X k)).col := Set.ext fun _ =>
    ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, Nat.lt_succ_of_le hi⟩, e⟩, fun ⟨i, e⟩ => ⟨i.castLE k.2, Nat.le_of_lt_succ i.2, e⟩⟩
  rw [colSpan, this, ← Matrix.range_mulVecLin]
  rfl
end GlobalTheory.StdPar
