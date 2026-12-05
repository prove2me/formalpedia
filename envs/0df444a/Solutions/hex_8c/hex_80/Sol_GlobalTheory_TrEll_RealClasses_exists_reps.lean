-- Prove2me | solution 1 for GlobalTheory.TrEll.RealClasses.exists_reps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:07:16.896571+00:00
-- url     : https://prove2.me/submissions/a9e28a36-da37-47be-babb-22268562ba4a

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_b9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryTorusRealPlaceTensorEqComplexPowStatement
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Definitions.hex_f3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceCompactTorusClassesCompactWeylCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.RealClasses
variable {r : ℕ}
theorem solution (ε : Fin r → Bool) (WK : Subgroup (Equiv.Perm (Fin r))) (hW : ∀ w, w ∈ WK ↔ ε ∘ w = ε)
    {X : Type} (sg : X → Fin r → Bool) (hi : Function.Injective sg)
    (h1 : ∀ q, ∃ y : Equiv.Perm (Fin r), ε ∘ y = sg q) (h2 : ∀ y : Equiv.Perm (Fin r), ∃ q, sg q = ε ∘ y) :
    ∃ (T : Finset (Equiv.Perm (Fin r))) (b : X ≃ T),
      Function.Bijective (fun p : WK × T => ((p.2 : Equiv.Perm (Fin r)))⁻¹ * (p.1 : Equiv.Perm (Fin r))) ∧
      ∀ q, ε ∘ (b q : Equiv.Perm (Fin r)) = sg q := by
  classical
  choose yq hyq using h1
  have hinj : Function.Injective yq := fun q q' e => hi (by rw [← hyq q, ← hyq q', e])
  let T : Finset (Equiv.Perm (Fin r)) := Finset.univ.filter (fun t => t ∈ Set.range yq)
  have memT : ∀ t, t ∈ T ↔ ∃ q, yq q = t := by
    intro t
    simp [T]
  let b : X ≃ T := Equiv.ofBijective (fun q => ⟨yq q, (memT _).2 ⟨q, rfl⟩⟩)
    ⟨fun q q' e => hinj (congrArg Subtype.val e), fun t => by
      obtain ⟨q, hq⟩ := (memT t.1).1 t.2
      exact ⟨q, Subtype.ext hq⟩⟩
  have key : ∀ w ∈ WK, ∀ t : Equiv.Perm (Fin r), ε ∘ ⇑(w⁻¹ * t) = ε ∘ ⇑t := by
    intro w hw t
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, (hW _).1 (WK.inv_mem hw)]
  refine ⟨T, b, ⟨?_, ?_⟩, fun q => hyq q⟩
  · rintro ⟨w, t⟩ ⟨w', t'⟩ he
    simp only at he
    have he' := congrArg (fun z : Equiv.Perm (Fin r) => z⁻¹) he
    simp only [mul_inv_rev, inv_inv] at he'
    have e1 : ε ∘ ⇑(t : Equiv.Perm (Fin r)) = ε ∘ ⇑(t' : Equiv.Perm (Fin r)) := by
      rw [← key w w.2 t, he', key w' w'.2 t']
    obtain ⟨q, hq⟩ := (memT _).1 t.2
    obtain ⟨q', hq'⟩ := (memT _).1 t'.2
    have hqq : q = q' := hi (by rw [← hyq q, ← hyq q', hq, hq', e1])
    have htt : t = t' := Subtype.ext (by rw [← hq, ← hq', hqq])
    subst htt
    have hww : w = w' := Subtype.ext (mul_left_cancel he)
    rw [hww]
  · intro s
    obtain ⟨q, hq⟩ := h2 s⁻¹
    have htT : yq q ∈ T := (memT _).2 ⟨q, rfl⟩
    have hw : yq q * s ∈ WK := by
      rw [hW, Equiv.Perm.coe_mul, ← Function.comp_assoc, hyq q, hq, Function.comp_assoc,
        ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one, Function.comp_id]
    exact ⟨(⟨yq q * s, hw⟩, ⟨yq q, htT⟩), by simp⟩
