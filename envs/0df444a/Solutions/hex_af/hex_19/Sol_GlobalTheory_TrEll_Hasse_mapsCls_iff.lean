-- Prove2me | solution 1 for GlobalTheory.TrEll.Hasse.mapsCls_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:07.822522+00:00
-- url     : https://prove2.me/submissions/85a0b65b-6474-4fcc-9525-dfa4e10b703c

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_4d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalNormClassesEqLocalUnramifiedCM
import Theorems.hex_fd.hex_0d.Thm_GlobalTheory_TrEll_Hasse_clsMap_injective
import Theorems.hex_59.hex_b4.Thm_GlobalTheory_TrEll_Hasse_incl_toLocalPlus
import Theorems.hex_30.hex_f4.Thm_GlobalTheory_TrEll_Hasse_unitMap_surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Polynomial NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.Hasse
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
  (P : PPol (IsCMField.complexConj E).toAlgHom r)
variable (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]
theorem solution (q) (c : Cls P k) :
    MapsCls P (k := maximalRealSubfield E) (Algebra.ofId (maximalRealSubfield E) k) (clsMap P _ q) c ↔
      c = clsMap P k (GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField.toLocal (toSR P) k q) := by
  constructor
  · rintro ⟨x, x', e, rfl, h⟩
    obtain ⟨a, rfl⟩ := unitMap_surjective P _ x
    obtain rfl : QuotientGroup.mk a = q := clsMap_injective P _ e
    refine congrArg QuotientGroup.mk (Subtype.ext (Units.ext ?_))
    exact h.trans (incl_toLocalPlus P k a.1).symm
  · rintro rfl
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨unitMap P _ a, unitMap P k (Units.map (GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField.toLocalPlus (toSR P) k).toMonoidHom a), rfl, rfl,
      incl_toLocalPlus P k a.1⟩
