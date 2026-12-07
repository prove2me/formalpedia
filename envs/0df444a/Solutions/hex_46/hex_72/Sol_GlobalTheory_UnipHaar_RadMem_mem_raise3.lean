-- Prove2me | solution 1 for GlobalTheory.UnipHaar.RadMem.mem_raise3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:56:19.12204+00:00
-- url     : https://prove2.me/submissions/10453592-1769-4101-96e4-66d1de66c30a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_7c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffWeightRaising

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar GlobalTheory.Mem.UnipCocompact
noncomputable section
open GlobalTheory GlobalTheory.UnipHaar GlobalTheory.UnipHaar.RadMem
open Matrix
namespace GlobalTheory.UnipHaar.RadMem
theorem _root_.solution {S : Type} [Ring S] (ε : Fin 3 → S) (X : S) :
    X ∈ raise ε wt3 0 ↔ (ε 0 * X * ε 0 = 0 ∧ ε 1 * X * ε 0 = 0 ∧ ε 2 * X * ε 0 = 0 ∧ ε 1 * X * ε 1 = 0 ∧
      ε 2 * X * ε 1 = 0 ∧ ε 2 * X * ε 2 = 0) := by
  constructor
  · intro h
    exact ⟨h 0 0 (by decide), h 1 0 (by decide), h 2 0 (by decide), h 1 1 (by decide), h 2 1 (by decide), h 2 2 (by decide)⟩
  · rintro ⟨h00, h10, h20, h11, h21, h22⟩ a b hab
    fin_cases a <;> fin_cases b <;> first | assumption | (exfalso; revert hab; decide)
end GlobalTheory.UnipHaar.RadMem
