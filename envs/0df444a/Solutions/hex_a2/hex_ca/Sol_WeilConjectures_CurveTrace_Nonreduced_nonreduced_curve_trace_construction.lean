-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.nonreduced_curve_trace_construction
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:10:58.266145+00:00
-- url     : https://prove2.me/submissions/12e1aa9e-424e-46f3-b73e-fa5889135497

import Mathlib
import Theorems.hex_b4.hex_fb.Thm_WeilConjectures_CurveTrace_Nonreduced_coefficientExtension_bijective_in_proper_curve_model
import Theorems.hex_30.hex_d9.Thm_WeilConjectures_CurveTrace_Nonreduced_component_generic_length_ne_top
import Theorems.hex_ed.hex_c9.Thm_WeilConjectures_CurveTrace_Nonreduced_curve_topologicalKrullDim_le_one
import Theorems.hex_8b.hex_88.Thm_WeilConjectures_CurveTrace_Nonreduced_exists_dense_open_avoiding_component_bad_loci
import Theorems.hex_d4.hex_f4.Thm_WeilConjectures_CurveTrace_Nonreduced_finite_lift_geometric_point
import Theorems.hex_b0.hex_d6.Thm_WeilConjectures_CurveTrace_Nonreduced_forgetSupport_reducedOpen_bijective
import Theorems.hex_2c.hex_dc.Thm_WeilConjectures_CurveTrace_Nonreduced_muRestriction_isIso
import Theorems.hex_8f.hex_c3.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_beta_restr_isIso_of_single_lifts
import Theorems.hex_a1.hex_20.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_with_closed_bad_loci
import Theorems.hex_ef.hex_3a.Thm_WeilConjectures_CurveTrace_Nonreduced_normalized_multidegree_bijective_of_dense_open
import Theorems.hex_41.hex_dd.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionRestriction_bijective
import Theorems.hex_2b.hex_bb.Thm_WeilConjectures_CurveTrace_Nonreduced_reduction_iso_reducedOpen
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.nonreduced_curve_trace_construction`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem curve_geometric_data
    {k : Type} [hk : Field k] [hAlg : IsAlgClosed k] {X P : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [hFlat : Flat f] [hFP : LocallyOfFinitePresentation f] [hQC : QuasiCompact f]
    [hSep : IsSeparated f] (hCurve : f.HasRelativeDimension 1)
    (j : X ⟶ P) [hOpen : IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [hProper : IsProper p]
    (hFactor : j ≫ p = f) (hDense : DenseRange j) :
    ∃ hFinite : Fintype (irreducibleComponents X),
      (∀ i : irreducibleComponents X,
        Module.length (X.presheaf.stalk i.property.1.genericPoint)
          (X.presheaf.stalk i.property.1.genericPoint) ≠ ⊤) ∧
      (∃ e : reduction X ≅ reducedOpen j,
        e.hom ≫ reducedSourceMap j = reductionInclusion X) ∧
      ∃ N : NormalizedComponents j p, ∀ i : irreducibleComponents X,
        ∃ B : Set (reduction P), IsClosed B ∧ B ⊆ Set.range (N.map i) ∧
          (letI : IsIntegral (N.curve i) := N.integral i
           N.map i (genericPoint (N.curve i)) ∉ B) ∧
          ∀ (Ω : Type) [Field Ω] (s : Spec (.of Ω) ⟶ reduction P),
            s default ∉ B → Subsingleton (FibPt (N.map i) s) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have hModelCurve : (j ≫ p).HasRelativeDimension 1 := by
    rw [hFactor]
    exact hCurve
  exact ⟨NoetherianSpace.finite_irreducibleComponents.fintype,
    component_generic_length_ne_top X, reduction_iso_reducedOpen j,
    normalizedComponents_with_closed_bad_loci j p hDense hModelCurve⟩

private theorem normalizedComponents_exists_dense_open_beta_iso
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}}
    {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ Spec (.of k)}
    (hDense : DenseRange j)
    (N : NormalizedComponents j p) [Fintype (irreducibleComponents X)]
    (hData : ∀ i : irreducibleComponents X,
      ∃ B : Set (reduction P), IsClosed B ∧ B ⊆ Set.range (N.map i) ∧
        (letI : IsIntegral (N.curve i) := N.integral i
         N.map i (genericPoint (N.curve i)) ∉ B) ∧
        ∀ (Ω : Type) [Field Ω] (s : Spec (.of Ω) ⟶ reduction P),
          s default ∉ B → Subsingleton (FibPt (N.map i) s))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    ∃ U : (reduction P).Opens, Dense (U : Set (reduction P)) ∧
      IsIso ((restr U.ι).map (biproduct.lift (fun a => betaMu (N.map a) n))) := by
  choose B hClosed hRange hGeneric hSingle using hData
  obtain ⟨U, hU, hOnly, hAvoid⟩ :=
    exists_dense_open_avoiding_component_bad_loci N hDense B hClosed hRange hGeneric
  refine ⟨U, hU, normalizedComponents_beta_restr_isIso_of_single_lifts N n hn U ?_⟩
  intro Ω _ _ s
  have hy : (s ≫ U.ι) default ∈ U := by
    change U.ι (s default) ∈ U
    exact (s default).property
  obtain ⟨i, hi, hiOnly⟩ := hOnly _ hy
  have : IsFinite (N.map i) := N.finite i
  obtain ⟨t, ht⟩ := finite_lift_geometric_point (N.map i) (s ≫ U.ι) hi
  refine ⟨i, ⟨t, ht⟩, (fun v => (hSingle i Ω (s ≫ U.ι) (hAvoid _ hy i)).elim v _),
    fun r hr => ⟨fun v => hr (hiOnly r ?_)⟩⟩
  refine ⟨v.val default, ?_⟩
  change (v.val ≫ N.map r) default = _
  rw [v.property]

private theorem coefficient_extension_bijective
    {k : Type} [hk : Field k] [hAlg : IsAlgClosed k] {X P : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [hFlat : Flat f] [hFP : LocallyOfFinitePresentation f] [hQC : QuasiCompact f]
    [hSep : IsSeparated f] (hCurve : f.HasRelativeDimension 1)
    (j : X ⟶ P) [hOpen : IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [hProper : IsProper p]
    (hFactor : j ≫ p = f) (hDense : DenseRange j)
    (n : ℕ) [hnz : NeZero n] (hn : (n : k) ≠ 0)
    (F : Type 1) [hF : AddCommGroup F] (hKilled : ∀ a : F, n • a = 0) :
    Function.Bijective (coefficientExtension j n F) := by
  exact coefficientExtension_bijective_in_proper_curve_model j p
    (curve_topologicalKrullDim_le_one f hCurve) n hn F

/-- A trace construction exists for every dense compactification of a curve -/
theorem _root_.solution
    {k : Type} [hk : Field k] [hAlg : IsAlgClosed k] {X P : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [hFlat : Flat f] [hFP : LocallyOfFinitePresentation f] [hQC : QuasiCompact f]
    [hSep : IsSeparated f] (hCurve : f.HasRelativeDimension 1)
    (j : X ⟶ P) [hOpen : IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [hProper : IsProper p]
    (hFactor : j ≫ p = f) (hDense : DenseRange j)
    (n : ℕ) [hnz : NeZero n] (hn : (n : k) ≠ 0) :
    Nonempty (Construction j p n hn) := by
  obtain ⟨hFinite, hLength, hReduction, N, hData⟩ :=
    curve_geometric_data f hCurve j p hFactor hDense
  letI hRoots : IsIso (muRestriction (reducedOpenMap j) n) :=
    muRestriction_isIso (reducedOpenMap j) (reductionInclusion P ≫ p) n hn
  have hModelCurve : (j ≫ p).HasRelativeDimension 1 := by
    rw [hFactor]
    exact hCurve
  have hCompletion := forgetSupport_reducedOpen_bijective j p hDense hModelCurve n
  let _ : Fintype (irreducibleComponents X) := hFinite
  obtain ⟨U, hU, hBeta⟩ :=
    normalizedComponents_exists_dense_open_beta_iso hDense N hData n hn
  have hDegree :=
    normalized_multidegree_bijective_of_dense_open N hDense hModelCurve U hU n hn hBeta
  exact ⟨{
    componentsFinite := hFinite
    lengthFinite := hLength
    reductionIdentification := hReduction
    normalized := N
    rootsIso := hRoots
    restrictionBijective := reductionRestriction_bijective j p n hn
    completionBijective := hCompletion
    degreeBijective := hDegree
    coefficientBijective := fun F hF hKilled =>
      coefficient_extension_bijective f hCurve j p hFactor hDense n hn F hKilled }⟩

end WeilConjectures.CurveTrace.Nonreduced
end

end
