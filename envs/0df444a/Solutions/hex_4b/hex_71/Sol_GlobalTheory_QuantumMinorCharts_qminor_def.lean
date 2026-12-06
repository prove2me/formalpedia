-- Prove2me | solution 1 for GlobalTheory.QuantumMinorCharts.qminor_def
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:44:44.250489+00:00
-- url     : https://prove2.me/submissions/363fc8f9-2a75-4436-a900-cd00950b6087

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
variable {A : Type} [Ring A]
variable [Algebra ℂ A] {n : ℕ}
namespace GlobalTheory.QuantumMinorCharts
theorem _root_.solution (e : Fin n → Fin n → A) {t : ℕ} (I J : Fin t → Fin n) (u : ℂ) :
    qminor e I J u = ∑ σ : Perm (Fin t), ((Perm.sign σ : ℤ) : A) *
      (List.ofFn fun k : Fin t => Tm e (u - (k : ℕ)) (I (σ k)) (J k)).prod := rfl
end GlobalTheory.QuantumMinorCharts
