-- Prove2me | solution 1 for Formalism.L2.Col.dualFr_gLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:24.411947+00:00
-- url     : https://prove2.me/submissions/a7e57bbe-3098-4628-954a-6fc1568b8fc4

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_d3.hex_f8.Thm_Formalism_L2_Col_mem_dualFr
import Theorems.hex_1f.hex_ce.Thm_Formalism_L2_Col_mem_gLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (g : GL (Fin n) K) (M : Submodule (𝓞 K) (Fin n → K)) :
    dualFr (gLat g M) = gLat (inside₂ K n g) (dualFr M) := by
  have hinv : (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ * (g : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  ext φ
  rw [mem_dualFr, mem_gLat]
  constructor
  · intro h
    refine ⟨(g : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ φ, ?_, ?_⟩
    · intro x hx
      have := h ((g : Matrix (Fin n) (Fin n) K) *ᵥ x) ((mem_gLat g M _).2 ⟨x, hx, rfl⟩)
      rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at this
    · show (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ *ᵥ ((g : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ φ) = φ
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  · rintro ⟨ψ, hψ, rfl⟩ y hy
    obtain ⟨x, hx, rfl⟩ := (mem_gLat g M y).1 hy
    have := (mem_dualFr M ψ).1 hψ x hx
    show (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ *ᵥ ψ ⬝ᵥ ((g : Matrix (Fin n) (Fin n) K) *ᵥ x) ∈ _
    rwa [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, Units.inv_mul,
      Matrix.vecMul_one]
end Formalism.L2.Col
