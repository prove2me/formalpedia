-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.frobenius_uniformizer_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:06:30.293137+00:00
-- url     : https://prove2.me/submissions/d2b6d8e1-d8b0-4bf5-83fe-22521e51e73d

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_89.hex_26.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_piPow_dvd
import Theorems.hex_4f.hex_16.Thm_Formalism_MainNotions_LiftingTheory_tr_quot_mem
import Theorems.hex_b1.hex_44.Thm_P2M_Formalism_MainNotions_LiftingTheory_tr____ne_469750bb9649


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution [IsDomain O] (h9 : Formalism.MainNotions.LiftingTheory.UniformizerRingClause W) (hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0)
    (Tr2 : ∀ j r : ℕ, ∃ u ∈ W.AΔ, ∃ u' ∈ W.AΔ, u * u' = 1 ∧
      ((W.φA ^ j) W.π₀) ^ r = u * W.π₀ ^ r * ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * r))
    (j y M r s E : ℕ) (hr : 1 ≤ r) (hM : 1 ≤ M) {a B : LetA O n} (ha : a ∈ W.AΔ)
    (h : ((PD.p : ℕ) : LetA O n) ^ s * ((W.φA ^ j) W.π₀) ^ r =
      a * ((PD.p : ℕ) : LetA O n) ^ E + B * Formalism.MainNotions.LiftingTheory.JJ W j y M) :
    ∃ a'' ∈ W.AΔ, a = W.π₀ * a'' := by
  obtain ⟨u, -, -, -, -, hu⟩ := Tr2 j r
  obtain ⟨w, hw⟩ := h9.2.2.1
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  set X : LetA O n := ((PD.p : ℕ) : LetA O n) ^ s * (u * W.π₀ ^ r' *
      ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * (r' + 1))) -
      B * (W.π₀ ^ M' * ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ y) with hX
  have e1 : ((PD.p : ℕ) : LetA O n) ^ E * a = letπ ^ (PD.p - 1) * ((w : LetA O n) * X) := by
    have : a * ((PD.p : ℕ) : LetA O n) ^ E = W.π₀ * X := by
      rw [hX, eq_sub_iff_add_eq.2 h.symm, hu, Formalism.MainNotions.LiftingTheory.JJ]
      ring
    rw [mul_comm, this, hw]; ring
  obtain ⟨a', ha'⟩ := piPow_dvd hO e1
  refine ⟨((w⁻¹ : (LetA O n)ˣ) : LetA O n) * a', ?_, ?_⟩
  · refine Formalism.MainNotions.LiftingTheory.tr_quot_mem W h9.1 (Formalism.MainNotions.LiftingTheory.tr_π₀_ne W h9) ha ?_
    rw [ha', hw]
    have : (w : LetA O n) * ((w⁻¹ : (LetA O n)ˣ) : LetA O n) = 1 := Units.mul_inv w
    linear_combination (-(letπ ^ (PD.p - 1) * a')) * this
  · rw [ha', hw]
    have : (w : LetA O n) * ((w⁻¹ : (LetA O n)ˣ) : LetA O n) = 1 := Units.mul_inv w
    linear_combination (-(letπ ^ (PD.p - 1) * a')) * this
end Formalism.MainNotions.UnusedSlot80.Relay2
