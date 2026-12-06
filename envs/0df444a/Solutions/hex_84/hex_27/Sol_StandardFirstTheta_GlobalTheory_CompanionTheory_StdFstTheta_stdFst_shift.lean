-- Prove2me | solution 1 for StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta.stdFst_shift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:24:01.942557+00:00
-- url     : https://prove2.me/submissions/6dffee8d-d074-42b6-b4a2-140fb3b1db34

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
import Theorems.hex_52.hex_14.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_inId_shift
import Theorems.hex_d3.hex_f1.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_isIntM_topL
import Theorems.hex_ea.hex_6c.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_topL_shift
import Theorems.hex_79.hex_38.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_unitChar_congr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000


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
set_option maxHeartbeats 1000000
theorem solution {ν : (AE D)ˣ →* Circle} {e : AE D} {S : Finset (Pl D.host.E)} (he : IsIdemSum e S)
    {I : Ideal (𝓞 D.host.E)} {n₀ n c : ℕ} (hn₀ : ((n₀ : ℕ) : 𝓞 D.host.E) ∈ I)
    (hl : ∀ x, Formalism.L2.Pj.FinUnit x → (∃ y ∈ intAE D, finPart D (x : AE D) - 1 = n • y) → ν x = 1)
    (hc : ∀ P ∈ S, ((c : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal) (A WW : HSp D) (βA : GL (Fin A.rank) (EAf D))
    (βW : GL (Fin WW.rank) (EAf D)) {t t' : WO A WW} (hh : IsHalf e t' ↔ IsHalf e t)
    {W : Matrix (Fin WW.rank) (Fin A.rank) (EAf D)} (hW : IsIntM W)
    (h : ∀ i j, frMapO A WW βA βW t' i j = frMapO A WW βA βW t i j + ((n₀ * (n * c) : ℕ) : EAf D) * W i j) :
    stdFst ν e I A WW βA βW t' = stdFst ν e I A WW βA βW t := by
  have hW1 : ∀ i j, ((n * c : ℕ) : EAf D) * W i j ∈ OO := fun i j => mul_mem (natCast_mem _ _) (hW i j)
  have hW2 : ∀ i j, (n₀ : EAf D) * (((n * c : ℕ) : EAf D) * W i j) ∈ OO := fun i j => mul_mem (natCast_mem _ _) (hW1 i j)
  have ha : ∀ i j, frMapO A WW βA βW t' i j =
      frMapO A WW βA βW t i j + (n₀ : EAf D) * (((n * c : ℕ) : EAf D) * W i j) := fun i j => by
    rw [h, Nat.cast_mul n₀, mul_assoc]
  have hb : ∀ i j, frMapO A WW βA βW t i j =
      frMapO A WW βA βW t' i j + (n₀ : EAf D) * (-(((n * c : ℕ) : EAf D) * W i j)) := fun i j => by
    rw [ha, mul_neg, add_neg_cancel_right]
  have hint : IsIntM (frMapO A WW βA βW t') ↔ IsIntM (frMapO A WW βA βW t) :=
    forall_congr' fun i => forall_congr' fun j => by
      rw [ha]
      exact add_mem_cancel_right (hW2 i j)
  have hid : (∀ i j, A.rank ≤ i.1 → InId I (frMapO A WW βA βW t' i j)) ↔
      ∀ i j, A.rank ≤ i.1 → InId I (frMapO A WW βA βW t i j) :=
    ⟨fun H i j hi => inId_shift hn₀ (neg_mem (hW1 i j)) (hb i j) (H i j hi),
      fun H i j hi => inId_shift hn₀ (hW1 i j) (ha i j) (H i j hi)⟩
  unfold stdFst
  by_cases hcnd : IsHalf e t ∧ IsIntM (frMapO A WW βA βW t) ∧ ∀ i j, A.rank ≤ i.1 → InId I (frMapO A WW βA βW t i j)
  · rw [if_pos hcnd, if_pos ⟨hh.2 hcnd.1, hint.2 hcnd.2.1, hid.2 hcnd.2.2⟩]
    refine (unitChar_congr he hl hc (isIntM_topL hcnd.2.1)
      (Z := topL A.rank fun i j => (n₀ : EAf D) * W i j) (isIntM_topL fun i j => mul_mem (natCast_mem _ _) (hW i j))
      (topL_shift (c := ((n * c : ℕ) : EAf D)) fun i j => ?_)).symm
    rw [h, Nat.cast_mul n₀]
    ring
  · rw [if_neg hcnd, if_neg fun h' => hcnd ⟨hh.1 h'.1, hint.1 h'.2.1, hid.1 h'.2.2⟩]
