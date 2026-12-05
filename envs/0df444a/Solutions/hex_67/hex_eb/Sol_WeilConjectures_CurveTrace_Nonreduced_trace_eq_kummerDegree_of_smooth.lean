-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.trace_eq_kummerDegree_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:08:13.93166+00:00
-- url     : https://prove2.me/submissions/9b6bd552-b7f2-40d8-b881-91466d0a2634

import Mathlib
import Theorems.hex_9f.hex_de.Thm_WeilConjectures_CurveTrace_Nonreduced_componentDegree_eq_of_normalizations
import Theorems.hex_d1.hex_66.Thm_WeilConjectures_CurveTrace_Nonreduced_kummer_degree_pullback_iso
import Theorems.hex_08.hex_19.Thm_WeilConjectures_CurveTrace_Nonreduced_kummer_pullback_comp
import Theorems.hex_db.hex_e9.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_reduction_forget_support

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.trace_eq_kummerDegree_of_smooth`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem dS_generic {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (hdense : DenseRange j)
    [IrreducibleSpace X] [IrreducibleSpace P] : j (genericPoint X) = genericPoint P := by
  have h1 : Set.range j ⊆ closure {j (genericPoint X)} := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ closure ({genericPoint X} : Set X) := by
      rw [(genericPoint_spec X).def]; trivial
    exact map_mem_closure j.continuous hx (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; rfl)
  have h2 : closure {j (genericPoint X)} = (⊤ : Set P) := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hdense.closure_range]
    exact closure_minimal h1 isClosed_closure
  exact (show IsGenericPoint (j (genericPoint X)) (⊤ : Set P) from h2).eq (genericPoint_spec P)

private def dS_norm {k : Type} [Field k] {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [IsProper p] [SmoothOfRelativeDimension 1 p] [IsIntegral P]
    (hdense : DenseRange j) [IrreducibleSpace X] [IsIso (reductionInclusion P)] :
    NormalizedComponents j p where
  curve _ := P
  integral _ := inferInstance
  map _ := inv (reductionInclusion P)
  finite _ := inferInstance
  proper _ := by rw [IsIso.inv_hom_id_assoc]; infer_instance
  smooth _ := by rw [IsIso.inv_hom_id_assoc]; infer_instance
  generic_image i := by
    have hcomp : i.val = Set.univ :=
      (Set.subset_univ _).antisymm (i.property.2 (IrreducibleSpace.isIrreducible_univ X) (Set.subset_univ _))
    have hg : i.property.1.genericPoint = genericPoint X := by
      have h1 : IsGenericPoint i.property.1.genericPoint Set.univ :=
        (genericPoints.isGenericPoint_ofComponent i).def.trans hcomp
      exact h1.eq (genericPoint_spec X)
    change (inv (reductionInclusion P) ≫ reductionInclusion P) (genericPoint P) = _
    rw [IsIso.inv_hom_id, hg, dS_generic j hdense]
    rfl
  generic_residue _ := ConcreteCategory.bijective_of_isIso _

/-- For a smooth integral compactification, the curve trace is the Kummer degree -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k))
    [IsProper p] [SmoothOfRelativeDimension 1 p] [IsIntegral P] (hdense : DenseRange j)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) [IsIso (muRestriction j n)]
    (D : Construction j p n hn) (z : HcTwo j n) :
    trace D z = WeilConjectures.HigherDirectImage.Curve.H2muEquivZMod p n hn (forgetSupport j n z) := by
  have hXne : Nonempty X := by
    obtain ⟨x⟩ := (inferInstance : Nonempty P)
    obtain ⟨y, -⟩ := hdense.exists_mem_open isOpen_univ ⟨x, trivial⟩
    exact ⟨y⟩
  haveI : IsIntegral X := isIntegral_of_isOpenImmersion j
  have : IsIso (reductionInclusion P) :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).2 Scheme.nilradical_eq_bot
  letI : Fintype (irreducibleComponents X) := D.componentsFinite
  have hcomp : ∀ i : irreducibleComponents X, i.val = Set.univ := fun i ↦
    (Set.subset_univ _).antisymm (i.property.2 (IrreducibleSpace.isIrreducible_univ X) (Set.subset_univ _))
  let i0 : irreducibleComponents X :=
    ⟨Set.univ, ⟨IrreducibleSpace.isIrreducible_univ X, fun t _ _ ↦ Set.subset_univ t⟩⟩
  have hi0 : ∀ i : irreducibleComponents X, i = i0 := fun i ↦ Subtype.ext (hcomp i)
  have hmult : ∀ i, genericMultiplicity X i = 1 := by
    intro i
    have hg : i.property.1.genericPoint = genericPoint X := by
      have h1 : IsGenericPoint i.property.1.genericPoint Set.univ :=
        (genericPoints.isGenericPoint_ofComponent i).def.trans (hcomp i)
      exact h1.eq (genericPoint_spec X)
    unfold genericMultiplicity
    rw [hg]
    have : IsSimpleModule (X.presheaf.stalk (genericPoint X)) (X.presheaf.stalk (genericPoint X)) :=
      inferInstanceAs (IsSimpleModule X.functionField X.functionField)
    rw [Module.length_eq_one]
    rfl
  have htr : trace D z = coordinates D z i0 := by
    change ∑ i, (genericMultiplicity X i : ZMod n) * coordinates D z i = _
    simp only [hmult, Nat.cast_one, one_mul]
    rw [Finset.sum_eq_single i0 (fun b _ hb ↦ absurd (hi0 b) hb) (fun h ↦ absurd (Finset.mem_univ i0) h)]
  letI hRoots : IsIso (muRestriction (reducedOpenMap j) n) := D.rootsIso
  have hc : coordinates D z i0 = componentDegree D.normalized n hn i0
      (forgetSupport (reducedOpenMap j) n (reductionRestriction j n z)) := rfl
  rw [htr, hc, componentDegree_eq_of_normalizations D.normalized (dS_norm j p hdense) n hn i0,
    ← q2_reduction_forget_support j p n hn z]
  haveI : IsProper (inv (reductionInclusion P) ≫ reductionInclusion P ≫ p) := by
    rw [IsIso.inv_hom_id_assoc]; infer_instance
  haveI : SmoothOfRelativeDimension 1 (inv (reductionInclusion P) ≫ reductionInclusion P ≫ p) := by
    rw [IsIso.inv_hom_id_assoc]; infer_instance
  change WeilConjectures.HigherDirectImage.Curve.H2muEquivZMod
      (inv (reductionInclusion P) ≫ reductionInclusion P ≫ p) n hn
      (pullbackCoeff (inv (reductionInclusion P)) (betaMu (inv (reductionInclusion P)) n) 2
        (pullbackCoeff (reductionInclusion P) (betaMu (reductionInclusion P) n) 2 (forgetSupport j n z))) = _
  rw [← kummer_pullback_comp (reductionInclusion P) (inv (reductionInclusion P)) p n hn 2]
  exact kummer_degree_pullback_iso (inv (reductionInclusion P) ≫ reductionInclusion P)
    (inv (reductionInclusion P) ≫ reductionInclusion P ≫ p) p (Category.assoc _ _ _) n hn _

end WeilConjectures.CurveTrace.Nonreduced
end

end
