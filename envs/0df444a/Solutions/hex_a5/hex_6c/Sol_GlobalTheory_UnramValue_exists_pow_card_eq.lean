-- Prove2me | solution 1 for GlobalTheory.UnramValue.exists_pow_card_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:54:01.376333+00:00
-- url     : https://prove2.me/submissions/1c2ce58d-e1c7-44b7-b677-0db5ddc5cefe

import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_c5.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeKurOfNorm
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnramValue
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct IsLocalRing Polynomial
theorem _root_.solution {S : Type*} [CommRing S] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] [Fintype (ResidueField S)] (x : S) :
    ∃ t : S, t ^ Fintype.card (ResidueField S) = t ∧ t - x ∈ maximalIdeal S  := by
  classical
  haveI : HenselianRing S (maximalIdeal S) := IsAdicComplete.henselianRing S (maximalIdeal S)
  have hq1 : 1 < Fintype.card (ResidueField S) := Fintype.one_lt_card
  have hfm : (X ^ Fintype.card (ResidueField S) - X : S[X]).Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast hq1
  have h1 : (X ^ Fintype.card (ResidueField S) - X : S[X]).eval x ∈ maximalIdeal S := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [FiniteField.pow_card]
  have h2 : IsUnit (Ideal.Quotient.mk (maximalIdeal S)
      ((X ^ Fintype.card (ResidueField S) - X : S[X]).derivative.eval x)) := by
    have hc : ((Fintype.card (ResidueField S) : ℕ) : ResidueField S) = 0 := FiniteField.cast_card_eq_zero _
    have : Ideal.Quotient.mk (maximalIdeal S)
        ((X ^ Fintype.card (ResidueField S) - X : S[X]).derivative.eval x) = -1 := by
      simp [Polynomial.derivative_X_pow]
      first
        | exact_mod_cast hc
        | exact Or.inl (by exact_mod_cast hc)
    rw [this]
    exact isUnit_one.neg
  obtain ⟨a, ha, hax⟩ := HenselianRing.is_henselian _ hfm x h1 h2
  refine ⟨a, ?_, hax⟩
  have ha' : a ^ Fintype.card (ResidueField S) - a = 0 := by simpa [Polynomial.IsRoot] using ha
  exact sub_eq_zero.1 ha'

