-- Prove2me | solution 1 for GlobalTheory.TensorValue.map_evalFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:21:28.794553+00:00
-- url     : https://prove2.me/submissions/6372595a-bc77-45a6-98e5-40b2cf86e635

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_ef.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TensorValue
open Formalism.L2.LamCM
namespace GlobalTheory.TensorValue
theorem _root_.solution {R S T : Type} [CommRing R] [CommRing S] {N : T → ℕ} (ψ : R →+* S)
    (P : MvPolynomial (FrVar N) R) (Y : ∀ t, Matrix (Fin (N t)) (Fin (N t)) R) :
    ψ (evalFr P Y) = evalFr (map ψ P) (fun t => (Y t).map ψ) := by
  unfold evalFr
  rw [eval_map]
  show ψ (eval₂ (RingHom.id R) _ P) = _
  rw [eval₂_comp_left]
  rfl
end GlobalTheory.TensorValue
