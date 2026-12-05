-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSuccOneNbhd.isConstructible_of_specializes
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:33.338956+00:00
-- url     : https://prove2.me/submissions/7c72b715-5885-47d1-a790-f4218c38fdf3

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSuccOneNbhd.isConstructible_of_specializes`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open TopologicalSpace

namespace WeilConjectures.PoincareDuality.FundSuccOneNbhd

theorem quasiSeparatedSpace_of_noetherianSpace (X : Type*) [TopologicalSpace X]
    [NoetherianSpace X] : QuasiSeparatedSpace X :=
  ⟨fun _ _ _ _ _ _ ↦ NoetherianSpace.isCompact _⟩

/-- A constructibility criterion by specialization -/
theorem _root_.solution {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [QuasiSober X] (T : Set X)
    (hT : ∀ x, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, x ⤳ y → (y ∈ T ↔ x ∈ T)) :
    IsConstructible T := by
  haveI := quasiSeparatedSpace_of_noetherianSpace X
  have hopen : ∀ U : Set X, IsOpen U → IsConstructible U :=
    fun U hU ↦ (NoetherianSpace.isCompact U).isConstructible hU
  have hclosed : ∀ C : Set X, IsClosed C → IsConstructible C :=
    fun C hC ↦ isConstructible_compl.mp (hopen _ hC.isOpen_compl)
  suffices H : ∀ C : Closeds X, IsConstructible (T ∩ C) by simpa using H ⊤
  intro C
  induction C using WellFoundedLT.induction with
  | _ C ih =>
  by_cases hirr : IsIrreducible (C : Set X)
  · have hgen : IsGenericPoint hirr.genericPoint (C : Set X) := by
      have := hirr.isGenericPoint_genericPoint_closure
      rwa [C.isClosed.closure_eq] at this
    set x := hirr.genericPoint
    obtain ⟨O, hO, hxO, hOT⟩ := hT x
    let C' : Closeds X := ⟨(C : Set X) ∩ Oᶜ, C.isClosed.inter hO.isClosed_compl⟩
    have hxC : x ∈ (C : Set X) := hgen.mem
    have hlt : C' < C := by
      refine lt_of_le_of_ne (fun y hy ↦ hy.1) fun h ↦ ?_
      have : x ∈ (C' : Set X) := by rw [h]; exact hxC
      exact this.2 hxO
    have h1 := ih C' hlt
    by_cases hxT : x ∈ T
    · have heq : T ∩ (C : Set X) = (T ∩ C') ∪ ((C : Set X) ∩ O) := by
        ext y
        constructor
        · rintro ⟨hyT, hyC⟩
          by_cases hyO : y ∈ O
          · exact Or.inr ⟨hyC, hyO⟩
          · exact Or.inl ⟨hyT, hyC, hyO⟩
        · rintro (⟨hyT, hyC, -⟩ | ⟨hyC, hyO⟩)
          · exact ⟨hyT, hyC⟩
          · exact ⟨(hOT y hyO (hgen.specializes hyC)).2 hxT, hyC⟩
      rw [heq]
      exact h1.union ((hclosed _ C.isClosed).inter (hopen _ hO))
    · have heq : T ∩ (C : Set X) = T ∩ C' := by
        ext y
        constructor
        · rintro ⟨hyT, hyC⟩
          refine ⟨hyT, hyC, fun hyO ↦ hxT ((hOT y hyO (hgen.specializes hyC)).1 hyT)⟩
        · rintro ⟨hyT, hyC, -⟩
          exact ⟨hyT, hyC⟩
      rw [heq]
      exact h1
  · obtain ⟨F, hF, hCF⟩ := NoetherianSpace.exists_finset_irreducible C
    have hk : ∀ k ∈ F, k < C := by
      intro k hkF
      have hle : k ≤ C := by rw [hCF]; exact Finset.le_sup (f := id) hkF
      refine lt_of_le_of_ne hle fun h ↦ hirr ?_
      rw [← h]
      exact hF ⟨k, hkF⟩
    have heq : T ∩ (C : Set X) = ⋃ k ∈ F, T ∩ (k : Set X) := by
      conv_lhs => rw [hCF]
      rw [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion, Set.inter_iUnion₂]
      rfl
    rw [heq]
    exact IsConstructible.biUnion F.finite_toSet fun k hkF ↦ ih k (hk k hkF)

end WeilConjectures.PoincareDuality.FundSuccOneNbhd
end

end
