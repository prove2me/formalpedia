-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.pow_eq_one_of_comp_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:00:12.914769+00:00
-- url     : https://prove2.me/submissions/bbc79804-204e-489a-9f26-53d58a85152d

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_52.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_EqOneOfCoprimeTorsionTwoPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution {H A B C : Type} [Group H] [Group A] [Group B] [Group C] (ι : H →* A) (ψ : A →* B)
    (φ : B →* C) (hinj : Function.Injective (φ.comp (ψ.comp ι))) (z yy : A) (γ : H)
    (hz : ∀ j : ℕ, z ^ j = yy⁻¹ * ι (γ ^ j) * yy) (j : ℕ) (h : φ (ψ (z ^ j)) = 1) : γ ^ j = 1 := by
  rw [hz, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv] at h
  apply hinj
  rw [map_one]
  show φ (ψ (ι (γ ^ j))) = 1
  set X := φ (ψ (yy))
  calc φ (ψ (ι (γ ^ j))) = X * (X⁻¹ * φ (ψ (ι (γ ^ j))) * X) * X⁻¹ := by group
    _ = 1 := by rw [h]; group
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
