-- Prove2me | solution 1 for GlobalTheory.CharLog.exists_log_char_period
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:10:27.882162+00:00
-- url     : https://prove2.me/submissions/d45d03e6-66b7-4594-aaf9-72a3481ca0bd

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_51.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharSeriesStatement
import Definitions.hex_97.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstGroupLawEqMulOfDualTateCharacterStatement
import Definitions.hex_5f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesLinearCoefficientsMvPowerSeriesFormalStatement
import Definitions.hex_72.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Cob1FormalLogMapMemKerStatement
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFormalLogSubSmulIntegralStatement
import Definitions.hex_ba.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DlogEqSumLinearCoefficientsFormExplicitStatement
import Definitions.hex_c3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFormalLogLiftCharacterSeriesStatement
import Definitions.hex_73.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiLogarithmOfDualCharacter
import Theorems.hex_c1.hex_48.Thm_GlobalTheory_CEval_isHausdorff_of_projective
import Theorems.hex_f0.hex_d3.Thm_GlobalTheory_FormalCalc_constantCoeff_formalLog
import Theorems.hex_d7.hex_cf.Thm_GlobalTheory_Limits_exists_unique_of_compatible
import Theorems.hex_bb.hex_9d.Thm_GlobalTheory_PDiv_dual_mulBy
import Theorems.hex_23.hex_d4.Thm_GlobalTheory_QLog_Chart_counit_ev
import Theorems.hex_bd.hex_22.Thm_GlobalTheory_QLog_Chart_res_ev
import Theorems.hex_4e.hex_ff.Thm_GlobalTheory_T_cob1_formalLog_mem_ker_of_map_grouplike
import Theorems.hex_ce.hex_5e.Thm_GlobalTheory_T_dlog_eq_sum_linearCoefficients_form_explicit
import Theorems.hex_cc.hex_1c.Thm_GlobalTheory_T_frobenius_formalLog_sub_smul_integral
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_T_period_formalLog_lift_characterSeries
import Theorems.hex_aa.hex_51.Thm_GlobalTheory_T_powerSeriesLinearCoefficients_mvPowerSeriesFormalLog
import Theorems.hex_08.hex_83.Thm_GlobalTheory_T_subst_groupLaw_eq_mul_of_dualTateCharacter
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Modules
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]
end Modules
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Algebra
variable {R C C' : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid C'] [Module R C'] [Coalgebra R C']
end Algebra
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Modules
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]
end Modules
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Modules
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]
end Modules
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Modules
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]
end Modules
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Modules
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]
end Modules
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Points
variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Finite R C] [Module.Projective R C]
end Points
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Map
variable {R H K L : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Module.Finite R H]
  [Module.Projective R H] [Semiring K] [Bialgebra R K] [Module.Finite R K] [Module.Projective R K]
  [Semiring L] [Bialgebra R L] [Module.Finite R L] [Module.Projective R L]
end Map
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Map
variable {R H K L : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Module.Finite R H]
  [Module.Projective R H] [Semiring K] [Bialgebra R K] [Module.Finite R K] [Module.Projective R K]
  [Semiring L] [Bialgebra R L] [Module.Finite R L] [Module.Projective R L]
end Map
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Char
section Level
variable (O) (A : Type) [CommRing A] [Bialgebra O A] [IsCocomm O A] [Module.Finite O A]
  [Module.Projective O A]
variable {O A}
omit [IsCocomm O A]
end Level
end Char
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Char
section Level
variable (O) (A : Type) [CommRing A] [Bialgebra O A] [IsCocomm O A] [Module.Finite O A]
  [Module.Projective O A]
variable {O A}
omit [IsCocomm O A]
end Level
end Char
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Char
variable {G H : PDivGroup p O}
end Char
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Tate
variable {G H K : PDivGroup p O} {B B' : Type} [CommRing B] [Algebra O B] [CommRing B']
  [Algebra O B']
namespace TateOver
end TateOver
end Tate
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Char
variable {G H : PDivGroup p O}
end Char
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
namespace GlobalTheory.PDiv
section Conv
variable {R A B C D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable [Bialgebra R A] [Bialgebra R B] [Bialgebra R C] [Bialgebra R D]
end Conv
end GlobalTheory.PDiv
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Basic
variable (G : PDivGroup p O)
end Basic
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Basic
variable (G : PDivGroup p O)
end Basic
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Dual
variable (G : PDivGroup p O)
end Dual
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Char
variable {G H : PDivGroup p O}
end Char
end PDivGroup
end GlobalTheory
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog
theorem exists_charSeries : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (χ : G.dual.Tate), ∃ u : MvPowerSeries (Fin d) O, constantCoeff u = 1 ∧ ∀ n, c.ev n u = charElem χ n := by
  intro p _ O _ _ _ G d c χ
  haveI : ∀ n, IsHausdorff (Ideal.span {(p : G.A n)}) (G.A n) := fun n =>
    GlobalTheory.CEval.isHausdorff_of_projective (O := O) p
  obtain ⟨u, hu⟩ := (GlobalTheory.Limits.exists_unique_of_compatible p O (Fin d) G.A
    (fun n => (G.res n : G.A (n + 1) →ₐ[O] G.A n)) c.x c.ev c.isEval
    (fun n f => c.res_ev n f) c.ker).2 c.surj (charElem χ) (fun n => res_charElem χ n)
  refine ⟨u, ?_, hu⟩
  rw [← c.counit_ev 0 u, hu 0]
  exact (isGroupLikeElem_charElem χ 0).counit_eq_one
end GlobalTheory.QLog
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_charSeries' : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (χ : G.dual.Tate), ∃ u : MvPowerSeries (Fin d) O, constantCoeff u = 1 ∧ ∀ n, c.ev n u = charElem χ n := by
  first | exact @GlobalTheory.QLog.exists_charSeries | exact GlobalTheory.QLog.exists_charSeries | (intros; apply GlobalTheory.QLog.exists_charSeries <;> assumption)
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B), IsLift F.θ μ' → (∀ i, map F.θ (μ' i) = c.μ i) → ∀ χ : G.dual.Tate, ∃ (f : MvPowerSeries (Fin d) F.Q) (w : Fin d → F.B), QL μ' ⊤ f ∧ In (RingHom.ker F.θ) (cob1 (up F.Q μ') f) ∧ In (⊤ : Ideal F.B) (frob p F.s f - (p : F.Q) • f) ∧ (∀ i, lin f i = algebraMap F.B F.Q (w i)) ∧ dlog G χ = ∑ i, F.θ (w i) • c.form i ∧ ∀ t, c.HasPeriod F.θ t f (F.a (Sandwich.mu ε * ofPadic p O (epsPairing hε G t χ))) := by
  intro p _ C _ _ _ v O _ _ _ _ _ hv ε hε F G d c μ' hlift hμ χ
  letI : Algebra ℚ F.Q := GlobalTheory.CharLog.ratAlgebra F.frame
  obtain ⟨u, hu0, hu⟩ := GlobalTheory.T.exists_charSeries' p O G d c χ
  have hmul := GlobalTheory.T.subst_groupLaw_eq_mul_of_dualTateCharacter p O G d c χ u hu
  choose g0 hg0 using fun α => F.frame.surj (coeff α u)
  let g : MvPowerSeries (Fin d) F.B := fun α => if α = 0 then 1 else g0 α
  have hg : map F.θ g = u := by
    ext α
    rw [coeff_map]
    by_cases h : α = 0
    · subst h
      change F.θ (if (0 : Fin d →₀ ℕ) = 0 then 1 else g0 0) = _
      rw [if_pos rfl, map_one, coeff_zero_eq_constantCoeff_apply, hu0]
    · change F.θ (if α = 0 then 1 else g0 α) = _
      rw [if_neg h, hg0]
  have hg1 : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change (if (0 : Fin d →₀ ℕ) = 0 then 1 else g0 0) = 1
    rw [if_pos rfl]
  have hlin : ∀ i, lin (formalLog (map (algebraMap F.B F.Q) g)) i =
      algebraMap F.B F.Q (coeff (Finsupp.single i 1) g) := fun i => by
    rw [GlobalTheory.T.powerSeriesLinearCoefficients_mvPowerSeriesFormalLog F.Q d _ (by rw [constantCoeff_map, hg1, map_one]) i, lin, coeff_map]
  have hcob := GlobalTheory.T.cob1_formalLog_mem_ker_of_map_grouplike p F.B O F.Q F.θ F.frame d μ' hlift.const g hg1 (by
    rw [hg]; convert hmul using 2; funext i; exact hμ i)
  refine ⟨formalLog (map (algebraMap F.B F.Q) g), fun i => coeff (Finsupp.single i 1) g,
    ⟨constantCoeff_formalLog (by rw [constantCoeff_map, hg1, map_one]),
      fun i => ⟨_, Submodule.mem_top, hlin i⟩,
      fun α => by obtain ⟨b, -, hb⟩ := hcob α; exact ⟨b, Submodule.mem_top, hb⟩⟩,
    hcob, GlobalTheory.T.frobenius_formalLog_sub_smul_integral p F.B O F.Q F.θ F.frame F.σ F.s F.s_alg F.σ_pow d g hg1, hlin, ?_, ?_⟩
  · rw [GlobalTheory.T.dlog_eq_sum_linearCoefficients_form_explicit p O G d c χ u hu0 hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hg, lin, coeff_map]
  · exact GlobalTheory.T.period_formalLog_lift_characterSeries p C v O hv ε hε F G d c χ g hg1 (by rw [hg]; exact hu)
