-- Prove2me | solution 1 for StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta.unitChar_congr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:44:52.534872+00:00
-- url     : https://prove2.me/submissions/95401b01-646c-4135-87f6-38e1a698fca5

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
import Theorems.hex_a6.hex_2c.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_exists_isUnitDet
import Theorems.hex_6f.hex_0a.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_nu_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open StandardFirstTheta
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
open StandardFirstTheta.GlobalTheory StandardFirstTheta.GlobalTheory.CompanionTheory StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E
theorem solution {ν : (AE D)ˣ →* Circle} {e : AE D} {S : Finset (Pl D.host.E)} (he : IsIdemSum e S) {n c : ℕ}
    (hl : ∀ x, Formalism.L2.Pj.FinUnit x → (∃ y ∈ intAE D, finPart D (x : AE D) - 1 = n • y) → ν x = 1)
    (hc : ∀ P ∈ S, ((c : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal) {k : ℕ} {N N' Z : Matrix (Fin k) (Fin k) (EAf D)}
    (hN : IsIntM N) (hZ : IsIntM Z) (h : ∀ i j, N' i j = N i j + ((n * c : ℕ) : EAf D) * Z i j) :
    unitChar ν e N = unitChar ν e N' := by
  have hC : ∀ P ∈ S, ((n * c : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal := fun P hP => by
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_left _ _ (hc P hP)
  have hN' : IsIntM N' := fun i j => by
    rw [h]
    exact add_mem (hN i j) (mul_mem (natCast_mem _ _) (hZ i j))
  have hZ' : IsIntM (-Z) := fun i j => neg_mem (hZ i j)
  have h' : ∀ i j, N i j = N' i j + ((n * c : ℕ) : EAf D) * (-Z) i j := fun i j => by
    rw [h, Matrix.neg_apply, mul_neg, add_neg_cancel_right]
  have f := fun hx => exists_isUnitDet he hC hN hZ h hx
  have g := fun hx => exists_isUnitDet he hC hN' hZ' h' hx
  unfold unitChar
  by_cases hx : ∃ x, IsUnitDet e N x
  · rw [dif_pos hx, dif_pos (f hx), nu_eq he hl hN hZ h hx.choose_spec (f hx).choose_spec]
  · rw [dif_neg hx, dif_neg fun h => hx (g h)]
