-- Prove2me | solution 1 for NumberField.exists_finset_submodule_forall_approxDomain_subset
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T07:11:36.067099+00:00
-- url     : https://prove2.me/submissions/3abdb6cd-ca82-4236-a7d2-3aa0b8122174

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data
import Theorems.hex_90.hex_4d.Thm_NumberField_finite_setOf_approxSpan

set_option autoImplicit false

/-
Parts adapted from Ralf Stephan, Subspace Theorems.
Copyright (c) 2026 Ralf Stephan.
https://github.com/rwst/Subspace-Theorems/tree/c98e05fbc89b07c4fca5f45e9a1d0bf7ac97c0ba
Adapted to Lean 4.33.1 and Mathlib 0df444a. Modules are combined and
supporting results are selected following the elaborated dependencies.
The upstream license follows.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/PlacesOverFinite.lean
section




section

open IsDedekindDomain NumberField

namespace NumberField.FinitePlace

variable {F : Type*} [Field F] [NumberField F]


theorem mk_le_one_iff (P : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk P x ≤ 1 ↔ P.valuation F x ≤ 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def,
    ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal P)




theorem mk_lt_one_iff_mem (P : HeightOneSpectrum (𝓞 F)) (y : 𝓞 F) :
    FinitePlace.mk P (y : F) < 1 ↔ y ∈ P.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_lt_one_iff_mem F P y


theorem mk_eq_one_iff_notMem (P : HeightOneSpectrum (𝓞 F)) (y : 𝓞 F) :
    FinitePlace.mk P (y : F) = 1 ↔ y ∉ P.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_eq_one_iff_notMem F P y







end NumberField.FinitePlace

namespace AbsoluteValue













variable {F : Type*} [Field F] [NumberField F] {w : AbsoluteValue F ℝ}







end AbsoluteValue

namespace AbsoluteValue



end AbsoluteValue

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]









end NumberField

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]





end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/Plucker.lean
section




section

open _root_.Module









namespace exteriorPower

























section Plucker

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]




theorem plucker_apply (k : ℕ) (v : Fin k → (ι → R)) (s : Set.powersetCard ι k) :
    plucker k v s = (Matrix.of fun i j ↦ v i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
  rw [plucker, Basis.equivFun_apply, basis_repr_apply, ιMultiDual_apply_ιMulti]
  simp















variable {K : Type*} [Field K] {k : ℕ} {v : Fin k → (ι → K)}







end Plucker

end exteriorPower

namespace Submodule

open exteriorPower











variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}















end Submodule















end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/Subspace.lean
section




section

open _root_.Module



namespace Set.powersetCard


theorem subsingleton_iff {α : Type*} [Finite α] {n : ℕ} :
    Subsingleton (Set.powersetCard α n) ↔ n = 0 ∨ Nat.card α ≤ n := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_iff]
  omega

end Set.powersetCard

namespace Projectivization

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Finite ι]





end Projectivization

namespace Submodule

open exteriorPower









variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}







































































































































end Submodule















end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/Extraction.lean
section




section

open _root_.Module Submodule

section Selection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]


theorem exists_linearIndependent_comp_of_lt_finrank_span
    {n : ℕ} (u : Fin n → V) {k : ℕ} (m : Fin k → ℕ)
    (hm : ∀ j : Fin k, j.val < finrank K (span K (u '' {i : Fin n | i.val ≤ m j}))) :
    ∃ s : Fin k → Fin n, LinearIndependent K (u ∘ s) ∧ ∀ j : Fin k, (s j).val ≤ m j := by
  induction k with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨s', hs'ind, hs'le⟩ := ih (m ∘ Fin.castSucc) fun j ↦ hm j.castSucc
    -- Some `u i` with `i ≤ m (last k)` avoids the span of the vectors selected so far, since that
    -- span has dimension at most `k` while the first `m (last k) + 1` vectors span more.
    have hex : ∃ i : Fin n, i.val ≤ m (Fin.last k) ∧ u i ∉ span K (Set.range (u ∘ s')) := by
      by_contra hcon
      push Not at hcon
      have hsub : span K (u '' {i : Fin n | i.val ≤ m (Fin.last k)}) ≤
          span K (Set.range (u ∘ s')) := by
        rw [span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hcon i hi
      have hfin : Module.Finite K (span K (Set.range (u ∘ s'))) :=
        FiniteDimensional.span_of_finite K (Set.finite_range _)
      have h1 : finrank K (span K (u '' {i : Fin n | i.val ≤ m (Fin.last k)})) ≤
          finrank K (span K (Set.range (u ∘ s'))) :=
        Submodule.finrank_mono hsub
      have h2 : finrank K (span K (Set.range (u ∘ s'))) ≤ k := by
        classical
        calc finrank K (span K (Set.range (u ∘ s')))
            ≤ (Set.range (u ∘ s')).toFinset.card := finrank_span_le_card _
          _ ≤ Fintype.card (Fin k) := by
              rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
          _ = k := by simp
      have h3 := hm (Fin.last k)
      rw [Fin.val_last] at h3
      omega
    obtain ⟨i, hile, hinot⟩ := hex
    refine ⟨Fin.snoc s' i, ?_, ?_⟩
    · have hcomp : u ∘ Fin.snoc s' i = Fin.snoc (u ∘ s') (u i) := Fin.comp_snoc u s' i
      rw [hcomp]
      exact linearIndependent_finSnoc.mpr ⟨hs'ind, hinot⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hile
      | cast j' => simpa using hs'le j'

end Selection

section RestrictScalars

variable {F K E V W : Type*}
variable [Field F] [Field K] [Field E]
variable [Algebra F K] [Algebra F E] [FiniteDimensional F K]
variable [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
variable [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]


theorem LinearIndependent.fintype_card_le_finrank_mul_finrank_span
    (f : V →ₗ[F] W) {ι : Type*} [Fintype ι] {u : ι → V}
    (h : LinearIndependent E (f ∘ u)) :
    Fintype.card ι ≤ finrank F K * finrank K (span K (Set.range u)) := by
  classical
  set S : Submodule K V := span K (Set.range u) with hS
  have : Module.Finite K S := FiniteDimensional.span_of_finite K (Set.finite_range u)
  have : Module.Finite F S := Module.Finite.trans K S
  -- The `F`-linear restriction of `f` to `S`, whose range contains every `f (u i)`.
  let g : S →ₗ[F] W := f.comp ((S.subtype).restrictScalars F)
  let b := Module.finBasis F S
  -- Everything in the image of `g` is an `E`-combination of the `finrank F S` vectors `g (b j)`,
  -- because `F`-scalars act through `E` by the tower `F ⊆ E`.
  have hg : ∀ s : S, g s ∈ span E (Set.range (g ∘ b)) := by
    intro s
    have hsum : g s = ∑ j, b.repr s j • g (b j) := by
      conv_lhs => rw [← b.sum_repr s, map_sum]
      simp only [map_smul]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← algebraMap_smul E (b.repr s j) (g (b j))]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmem : ∀ i, (f ∘ u) i ∈ span E (Set.range (g ∘ b)) := by
    intro i
    have hui : u i ∈ S := subset_span (Set.mem_range_self i)
    simpa [g] using hg ⟨u i, hui⟩
  have h1 : Fintype.card ι = finrank E (span E (Set.range (f ∘ u))) :=
    (finrank_span_eq_card h).symm
  have h2 : span E (Set.range (f ∘ u)) ≤ span E (Set.range (g ∘ b)) := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have : Module.Finite E (span E (Set.range (g ∘ b))) :=
    FiniteDimensional.span_of_finite E (Set.finite_range _)
  have h3 : finrank E (span E (Set.range (f ∘ u))) ≤ finrank E (span E (Set.range (g ∘ b))) :=
    Submodule.finrank_mono h2
  have h4 : finrank E (span E (Set.range (g ∘ b))) ≤ finrank F S := by
    calc finrank E (span E (Set.range (g ∘ b)))
        ≤ (Set.range (g ∘ b)).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin (finrank F S)) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
      _ = finrank F S := by simp
  have h5 : finrank F K * finrank K S = finrank F S := Module.finrank_mul_finrank F K S
  omega


theorem LinearIndependent.exists_linearIndependent_comp_finrank_mul
    (f : V →ₗ[F] W) {k : ℕ} {u : Fin (finrank F K * k) → V}
    (h : LinearIndependent E (f ∘ u)) :
    ∃ s : Fin k → Fin (finrank F K * k), LinearIndependent K (u ∘ s) ∧
      ∀ j : Fin k, (s j).val ≤ finrank F K * j.val := by
  have hd1 : 1 ≤ finrank F K := Module.finrank_pos
  refine exists_linearIndependent_comp_of_lt_finrank_span u (fun j ↦ finrank F K * j.val) ?_
  intro j
  have hjk : j.val + 1 ≤ k := j.isLt
  have hjn : finrank F K * j.val + 1 ≤ finrank F K * k := by
    calc finrank F K * j.val + 1 ≤ finrank F K * j.val + finrank F K := by omega
      _ = finrank F K * (j.val + 1) := by rw [Nat.mul_succ]
      _ ≤ finrank F K * k := Nat.mul_le_mul_left _ hjk
  -- Restrict to the first `d * j + 1` vectors and apply the counting half.
  let e : Fin (finrank F K * j.val + 1) → Fin (finrank F K * k) :=
    fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hjn⟩
  have he : Function.Injective e := fun a b hab ↦ by simpa [e, Fin.ext_iff] using hab
  have hcount := LinearIndependent.fintype_card_le_finrank_mul_finrank_span (K := K) f
    (h.comp e he)
  have hrange : (Set.range fun i ↦ u (e i)) =
      u '' {i : Fin (finrank F K * k) | i.val ≤ finrank F K * j.val} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, Nat.lt_succ_iff.mp i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, ?_⟩
      have hei : e ⟨i.val, Nat.lt_succ_of_le hi⟩ = i := Fin.ext rfl
      simpa using congrArg u hei
  rw [hrange, Fintype.card_fin] at hcount
  by_contra hcon
  push Not at hcon
  have hmul : finrank F K * finrank K (span K
      (u '' {i : Fin (finrank F K * k) | i.val ≤ finrank F K * j.val})) ≤
      finrank F K * j.val :=
    Nat.mul_le_mul_left _ hcon
  omega

end RestrictScalars

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/AdaptedBasis.lean
section




section

open _root_.Module Set Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ZLattice



omit [NormedSpace ℝ E] in

theorem discreteTopology_of_le {L N : Submodule ℤ E} [DiscreteTopology L] (h : N ≤ L) :
    DiscreteTopology N := by
  refine DiscreteTopology.of_continuous_injective (f := fun x : N ↦ (⟨(x : E), h x.2⟩ : L))
    (continuous_subtype_val.subtype_mk _) fun x y hxy ↦ ?_
  have hxy' : (x : E) = (y : E) := congrArg (fun z : L ↦ (z : E)) hxy
  exact Subtype.ext hxy'


theorem finrank_int_eq_finrank_real [FiniteDimensional ℝ E] {L N : Submodule ℤ E}
    [DiscreteTopology L] (h : N ≤ L) : finrank ℤ N = finrank ℝ (span ℝ (N : Set E)) := by
  have hdisc : DiscreteTopology (span ℤ (N : Set E)) := by
    rw [Submodule.span_eq]
    exact discreteTopology_of_le h
  have h2 := Real.finrank_eq_int_finrank_of_discrete hdisc
  rw [Set.finrank, Set.finrank, Submodule.span_eq] at h2
  exact h2.symm



































end ZLattice

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/QuotientFubini.lean
section




section

open MeasureTheory Measure Module Set

open scoped ENNReal Pointwise

namespace ZLattice

section Lattice

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]


private theorem measurableSet_add_lattice (M : Submodule ℤ G) [Countable M] {A : Set G}
    (hA : MeasurableSet A) : MeasurableSet (A + (M : Set G)) := by
  have h : A + (M : Set G) = ⋃ l : M, (fun x ↦ x - (l : G)) ⁻¹' A := by
    ext x
    simp only [Set.mem_add, Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, l, hl, he⟩ ↦ ⟨⟨l, hl⟩, by simp only [← he]; simpa using ha⟩,
      fun ⟨l, hx⟩ ↦ ⟨x - (l : G), hx, l, l.2, by abel⟩⟩
  rw [h]
  exact MeasurableSet.iUnion fun l ↦ hA.preimage (measurable_id.sub_const _)

omit [MeasurableSpace G] [BorelSpace G] in

private theorem preimage_vadd_add_lattice (M : Submodule ℤ G) {Y : Set G} (g : M) :
    (fun x ↦ g +ᵥ x) ⁻¹' (Y + (M : Set G)) = Y + (M : Set G) := by
  ext x
  constructor
  · rintro ⟨a, ha, l, hl, he⟩
    have he' : a + l = (g : G) + x := he
    refine ⟨a, ha, l - (g : G), Submodule.sub_mem _ hl g.2, ?_⟩
    change a + (l - (g : G)) = x
    linear_combination (norm := abel) he'
  · rintro ⟨a, ha, l, hl, rfl⟩
    refine ⟨a, ha, (g : G) + l, Submodule.add_mem _ g.2 hl, ?_⟩
    change a + ((g : G) + l) = (g : G) + (a + l)
    abel

omit [MeasurableSpace G] [BorelSpace G] in

private theorem mem_add_lattice_iff (M : Submodule ℤ G) {A : Set G} {v : G} (hv : v ∈ M) (x : G) :
    v + x ∈ A + (M : Set G) ↔ x ∈ A + (M : Set G) := by
  constructor
  · rintro ⟨a, ha, l, hl, h⟩
    refine ⟨a, ha, l - v, Submodule.sub_mem _ hl hv, ?_⟩
    simp only at h ⊢
    linear_combination (norm := abel) h
  · rintro ⟨a, ha, l, hl, rfl⟩
    exact ⟨a, ha, v + l, Submodule.add_mem _ hv hl, by simp; abel⟩

omit [MeasurableSpace G] [BorelSpace G] in

private theorem existsUnique_of_eq {M N : Submodule ℤ G} (h : M = N) {F : Set G} {x : G}
    (hM : ∃! v : M, (v : G) + x ∈ F) : ∃! v : N, (v : G) + x ∈ F := by
  obtain ⟨u, hu, huq⟩ := hM
  refine ⟨⟨(u : G), h ▸ u.2⟩, hu, fun w hw ↦ ?_⟩
  have hwm : (w : G) ∈ M := h ▸ w.2
  have hwu : (⟨(w : G), hwm⟩ : M) = u := huq _ hw
  exact Subtype.ext (congrArg (fun z : M ↦ (z : G)) hwu)

end Lattice

section Descent

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]


theorem measure_inter_add_eq_of_separated (μ : Measure E) [μ.IsAddLeftInvariant]
    {Λ L : Submodule ℤ E} [Countable Λ] [Countable L] (hΛL : Λ ≤ L) {FΛ FL : Set E}
    (hΛ : ∀ x : E, ∃! v : Λ, (v : E) + x ∈ FΛ) (hL : ∀ x : E, ∃! v : L, (v : E) + x ∈ FL)
    (hmΛ : MeasurableSet FΛ) (hmL : MeasurableSet FL) (hfin : μ FL ≠ ⊤) {A : Set E}
    (hA : MeasurableSet A) (hsep : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ L → x - y ∈ Λ) :
    μ (FΛ ∩ (A + (Λ : Set E))) = μ (FL ∩ (A + (L : Set E))) := by
  have : VAddInvariantMeasure L E μ := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E μ)
  set SΛ : Set E := A + (Λ : Set E) with hSΛ
  set SL : Set E := A + (L : Set E) with hSL
  have hsub : SΛ ⊆ SL := Set.add_subset_add_left fun l hl ↦ hΛL hl
  have hmSΛ : MeasurableSet SΛ := measurableSet_add_lattice Λ hA
  have hmSL : MeasurableSet SL := measurableSet_add_lattice L hA
  set D : Set E := (FΛ ∩ SΛ) ∪ (FL \ SL) with hD
  have hfd : IsAddFundamentalDomain L D μ := by
    refine IsAddFundamentalDomain.mk' ((hmΛ.inter hmSΛ).union (hmL.diff hmSL)).nullMeasurableSet
      fun x ↦ ?_
    by_cases hx : x ∈ SL
    · have hmemL : ∀ v : L, (v : E) + x ∈ SL := fun v ↦ (mem_add_lattice_iff L v.2 x).2 hx
      have hiff : ∀ y : E, y ∈ SL → (y ∈ D ↔ y ∈ FΛ ∩ SΛ) := fun y hy ↦ by
        simp only [hD, Set.mem_union, Set.mem_sdiff, hy, not_true_eq_false, and_false, or_false]
      have huniq2 : ∀ v v' : L, (v : E) + x ∈ FΛ ∩ SΛ → (v' : E) + x ∈ FΛ ∩ SΛ → v = v' := by
        intro v v' h1 h2
        obtain ⟨a₁, ha₁, c₁, hc₁, he₁⟩ := h1.2
        obtain ⟨a₂, ha₂, c₂, hc₂, he₂⟩ := h2.2
        have he₁' : a₁ + c₁ = (v : E) + x := he₁
        have he₂' : a₂ + c₂ = (v' : E) + x := he₂
        have hd1 : a₁ - a₂ = ((v : E) - (v' : E)) - (c₁ - c₂) := by
          linear_combination (norm := abel) he₁' - he₂'
        have hdiff : a₁ - a₂ ∈ L := by
          rw [hd1]
          exact Submodule.sub_mem _ (Submodule.sub_mem _ v.2 v'.2)
            (hΛL (Submodule.sub_mem _ hc₁ hc₂))
        have hs := hsep a₁ ha₁ a₂ ha₂ hdiff
        have hw : (v : E) - (v' : E) ∈ Λ := by
          have hd2 : (v : E) - (v' : E) = (a₁ - a₂) + (c₁ - c₂) := by
            linear_combination (norm := abel) he₂' - he₁'
          rw [hd2]
          exact Submodule.add_mem _ hs (Submodule.sub_mem _ hc₁ hc₂)
        obtain ⟨u', -, huq⟩ := hΛ ((v' : E) + x)
        have e1 : (⟨(v : E) - (v' : E), hw⟩ : Λ) = u' := by
          refine huq _ ?_
          change ((v : E) - (v' : E)) + ((v' : E) + x) ∈ FΛ
          rw [show ((v : E) - (v' : E)) + ((v' : E) + x) = (v : E) + x from by abel]
          exact h1.1
        have e2 : (0 : Λ) = u' := by
          refine huq _ ?_
          change ((0 : Λ) : E) + ((v' : E) + x) ∈ FΛ
          simpa using h2.1
        have h4 : (v : E) - (v' : E) = 0 := by
          have h5 := congrArg (fun z : Λ ↦ (z : E)) (e1.trans e2.symm)
          simpa using h5
        exact Subtype.ext (sub_eq_zero.1 h4)
      obtain ⟨a, ha, l, hl, hx'⟩ := hx
      have hx'' : a + l = x := hx'
      obtain ⟨u, hu, -⟩ := hΛ a
      have hex : ∃ v : L, (v : E) + x ∈ FΛ ∩ SΛ := by
        refine ⟨⟨(u : E) - l, Submodule.sub_mem _ (hΛL u.2) hl⟩, ?_⟩
        change ((u : E) - l) + x ∈ FΛ ∩ SΛ
        rw [show ((u : E) - l) + x = (u : E) + a from by rw [← hx'']; abel]
        exact ⟨hu, ⟨a, ha, (u : E), u.2, add_comm _ _⟩⟩
      obtain ⟨v₀, hv₀⟩ := hex
      exact ⟨v₀, (hiff _ (hmemL _)).2 hv₀, fun v hv ↦ huniq2 v v₀ ((hiff _ (hmemL v)).1 hv) hv₀⟩
    · have hmemL : ∀ v : L, (v : E) + x ∉ SL := fun v h ↦ hx ((mem_add_lattice_iff L v.2 x).1 h)
      have hiff : ∀ v : L, ((v : E) + x ∈ D ↔ (v : E) + x ∈ FL) := by
        intro v
        have h1 : (v : E) + x ∉ SΛ := fun h ↦ hmemL v (hsub h)
        rw [hD]
        simp only [Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h h1
          · exact h
        · exact fun h ↦ Or.inr ⟨h, hmemL v⟩
      obtain ⟨u, hu, huniq⟩ := hL x
      exact ⟨u, (hiff u).2 hu, fun v hv ↦ huniq v ((hiff v).1 hv)⟩
  have hdisj : Disjoint (FΛ ∩ SΛ) (FL \ SL) :=
    Set.disjoint_left.2 fun y hy hy' ↦ hy'.2 (hsub hy.2)
  have hunion : μ D = μ (FΛ ∩ SΛ) + μ (FL \ SL) := measure_union hdisj (hmL.diff hmSL)
  have hFL : μ FL = μ (FL ∩ SL) + μ (FL \ SL) := (measure_inter_add_sdiff FL hmSL).symm
  have hDeq : μ D = μ FL :=
    hfd.measure_eq (IsAddFundamentalDomain.mk' hmL.nullMeasurableSet hL)
  have hlt : μ (FL \ SL) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)
  rw [hunion, hFL] at hDeq
  exact (ENNReal.add_left_inj hlt).mp hDeq

end Descent

section Product

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  [BorelSpace W] [FiniteDimensional ℝ W]


private instance countable_prod_bot (Λ : Submodule ℤ V) [Countable Λ] :
    Countable (Λ.prod (⊥ : Submodule ℤ W)) := by
  refine Function.Injective.countable
    (f := fun p : Λ.prod (⊥ : Submodule ℤ W) ↦ (⟨p.1.1, p.2.1⟩ : Λ)) ?_
  intro p q hpq
  have h1 : p.1.1 = q.1.1 := congrArg Subtype.val hpq
  have h2 : p.1.2 = 0 := p.2.2
  have h3 : q.1.2 = 0 := q.2.2
  exact Subtype.ext (Prod.ext h1 (h2.trans h3.symm))



omit [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in

private theorem preimage_prodMk_inter (Λ : Submodule ℤ V) (X : Set (V × W)) (z : W) {F : Set V} :
    (fun y ↦ (y, z)) ⁻¹' ((F ×ˢ (univ : Set W)) ∩
        (X + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W))))
      = F ∩ ({y | (y, z) ∈ X} + (Λ : Set V)) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
    Set.mem_add, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_prod, Submodule.mem_bot]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨p, hp, l, ⟨hl₁, hl₂⟩, he⟩
    refine ⟨p.1, ?_, l.1, hl₁, ?_⟩
    · have hz : p.2 = z := by
        have := congrArg Prod.snd he
        simpa [hl₂] using this
      rwa [← hz]
    · have := congrArg Prod.fst he
      simpa using this
  · rintro ⟨a, ha, l, hl, he⟩
    exact ⟨(a, z), ha, (l, 0), ⟨hl, rfl⟩, by simp [he]⟩


theorem measure_inter_add_prod_eq_lintegral (μV : Measure V) [μV.IsAddHaarMeasure] (μW : Measure W)
    [μW.IsAddHaarMeasure] (Λ : Submodule ℤ V) [Countable Λ] {F : Set V} (hFm : MeasurableSet F)
    {X : Set (V × W)} (hX : MeasurableSet X) :
    (μV.prod μW) ((F ×ˢ (univ : Set W)) ∩ (X + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W))))
      = ∫⁻ z, μV (F ∩ ({y | (y, z) ∈ X} + (Λ : Set V))) ∂μW := by
  rw [Measure.prod_apply_symm ((hFm.prod MeasurableSet.univ).inter
    (measurableSet_add_lattice _ hX))]
  exact lintegral_congr fun z ↦ by rw [preimage_prodMk_inter Λ X z]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in

private theorem measure_inter_add_le (μ : Measure V) [μ.IsAddHaarMeasure] (Λ : Submodule ℤ V)
    [Countable Λ] {F : Set V} (hF : ∀ x : V, ∃! v : Λ, (v : V) + x ∈ F) (hFm : MeasurableSet F)
    {X Y : Set V} (hY : MeasurableSet Y) {c : V} (hsub : ∀ y ∈ X, y + c ∈ Y) :
    μ (F ∩ (X + (Λ : Set V))) ≤ μ (F ∩ (Y + (Λ : Set V))) := by
  have : VAddInvariantMeasure Λ V μ := inferInstanceAs (VAddInvariantMeasure Λ.toAddSubgroup V μ)
  set Fc : Set V := (fun y ↦ y + (-c)) ⁻¹' F with hFc
  have hFcm : MeasurableSet Fc := hFm.preimage (measurable_id.add_const _)
  have hFcfd : ∀ x : V, ∃! v : Λ, (v : V) + x ∈ Fc := by
    intro x
    obtain ⟨u, hu, huq⟩ := hF (x + (-c))
    refine ⟨u, ?_, fun w hw ↦ huq w ?_⟩
    · change ((u : V) + x) + (-c) ∈ F
      rw [show ((u : V) + x) + (-c) = (u : V) + (x + (-c)) from by abel]
      exact hu
    · change (w : V) + (x + (-c)) ∈ F
      rw [show (w : V) + (x + (-c)) = ((w : V) + x) + (-c) from by abel]
      exact hw
  have hstep : μ (F ∩ (X + (Λ : Set V)))
      = μ (Fc ∩ ((fun y ↦ y + (-c)) ⁻¹' (X + (Λ : Set V)))) := by
    rw [hFc, ← Set.preimage_inter]
    exact (measure_preimage_add_right μ (-c) _).symm
  rw [hstep]
  have hsub' : (fun y ↦ y + (-c)) ⁻¹' (X + (Λ : Set V)) ⊆ Y + (Λ : Set V) := by
    rintro y ⟨a, ha, l, hl, he⟩
    refine ⟨a + c, hsub a ha, l, hl, ?_⟩
    simp only at he ⊢
    linear_combination (norm := abel) he
  refine le_trans (measure_mono (Set.inter_subset_inter_right _ hsub')) (le_of_eq ?_)
  have h1 : IsAddFundamentalDomain Λ F μ := IsAddFundamentalDomain.mk' hFm.nullMeasurableSet hF
  have h2 : IsAddFundamentalDomain Λ Fc μ :=
    IsAddFundamentalDomain.mk' hFcm.nullMeasurableSet hFcfd
  rw [Set.inter_comm Fc, Set.inter_comm F]
  exact h2.measure_set_eq h1 (measurableSet_add_lattice Λ hY) (preimage_vadd_add_lattice Λ)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W]
  [FiniteDimensional ℝ W] in

private theorem slice_smul (A : Set (V × W)) {s : ℝ} (hs : s ≠ 0) (z : W) :
    {y | (y, s • z) ∈ s • A} = s • {y | (y, z) ∈ A} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
  constructor
  · rintro ⟨p, hp, he⟩
    have h₂ : s • p.2 = s • z := congrArg Prod.snd he
    have h₂' : p.2 = z := smul_right_injective W hs h₂
    exact ⟨p.1, by rwa [← h₂'], congrArg Prod.fst he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, z), hx, rfl⟩


theorem measure_inter_add_prod_smul_le (μV : Measure V) [μV.IsAddHaarMeasure] (μW : Measure W)
    [μW.IsAddHaarMeasure] (Λ : Submodule ℤ V) [Countable Λ] {F : Set V}
    (hF : ∀ x : V, ∃! v : Λ, (v : V) + x ∈ F) (hFm : MeasurableSet F) {A : Set (V × W)}
    (hAm : MeasurableSet A) (hAc : Convex ℝ A) {s : ℝ} (hs : 1 ≤ s) :
    ENNReal.ofReal (s ^ finrank ℝ W) * (μV.prod μW)
        ((F ×ˢ (univ : Set W)) ∩ (A + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W)))) ≤
      (μV.prod μW) ((F ×ˢ (univ : Set W)) ∩
        ((s • A) + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W)))) := by
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le one_pos hs
  have hsAm : MeasurableSet (s • A) := hAm.const_smul₀ s
  rw [measure_inter_add_prod_eq_lintegral μV μW Λ hFm hAm,
    measure_inter_add_prod_eq_lintegral μV μW Λ hFm hsAm]
  set f : W → ℝ≥0∞ := fun z ↦ μV (F ∩ ({y | (y, z) ∈ s • A} + (Λ : Set V))) with hf
  have hsubst : ∫⁻ z, f z ∂μW = ENNReal.ofReal (s ^ finrank ℝ W) * ∫⁻ z, f (s • z) ∂μW := by
    have hne : s ≠ 0 := hs0.ne'
    have hmap : μW.map (fun z : W ↦ s • z) = ENNReal.ofReal |(s ^ finrank ℝ W)⁻¹| • μW :=
      map_addHaar_smul μW hne
    have h1 : ∫⁻ z, f z ∂(μW.map (fun z : W ↦ s • z)) = ∫⁻ z, f (s • z) ∂μW := by
      simpa using lintegral_map_equiv (μ := μW) f (MeasurableEquiv.smul₀ s hne)
    rw [hmap, lintegral_smul_measure,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s ^ finrank ℝ W)⁻¹)] at h1
    rw [← h1, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity)]
    simp
  rw [hsubst]
  refine mul_le_mul_right (lintegral_mono fun z ↦ ?_) _
  set X : Set V := {y | (y, z) ∈ A} with hX
  have hXm : MeasurableSet X := hAm.preimage measurable_prodMk_right
  have hXc : Convex ℝ X := by
    intro y₁ h₁ y₂ h₂ a b ha hb hab
    change (a • y₁ + b • y₂, z) ∈ A
    rw [show (a • y₁ + b • y₂, z) = a • (y₁, z) + b • (y₂, z) from
      Prod.ext rfl (show z = a • z + b • z by rw [← add_smul, hab, one_smul])]
    exact hAc h₁ h₂ ha hb hab
  have hfz : f (s • z) = μV (F ∩ ((s • X) + (Λ : Set V))) := by
    rw [hf]
    simp only
    rw [slice_smul A hs0.ne' z, ← hX]
  rw [hfz]
  rcases Set.eq_empty_or_nonempty X with hemp | ⟨y₀, hy₀⟩
  · rw [hemp, Set.empty_add, Set.smul_set_empty, Set.empty_add]
  · refine measure_inter_add_le μV Λ hF hFm (hXm.const_smul₀ s) (c := (s - 1) • y₀) ?_
    intro y hy
    rw [show y + (s - 1) • y₀ = s • (s⁻¹ • y + (1 - s⁻¹) • y₀) from by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, smul_smul,
        show s * (1 - s⁻¹) = s - 1 from by field_simp]]
    refine Set.smul_mem_smul_set (hXc hy hy₀ (by positivity) ?_ (by ring))
    simp only [sub_nonneg]
    rw [inv_le_one₀ hs0]
    exact hs

end Product

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

private theorem le_restrictScalars_span (Λ : Submodule ℤ E) :
    Λ ≤ (Submodule.span ℝ (Λ : Set E)).restrictScalars ℤ := fun _ hx ↦ Submodule.subset_span hx

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

private theorem span_comap_span_eq_top (Λ : Submodule ℤ E) :
    Submodule.span ℝ ((ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) :
      Set ↥(Submodule.span ℝ (Λ : Set E))) = ⊤ := by
  set V : Submodule ℝ E := Submodule.span ℝ (Λ : Set E) with hV
  have himg : V.subtype '' ((ZLattice.comap ℝ Λ V.subtype) : Set ↥V) = (Λ : Set E) := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
  have hmap : Submodule.map V.subtype
      (Submodule.span ℝ ((ZLattice.comap ℝ Λ V.subtype) : Set ↥V)) = V := by
    rw [Submodule.map_span, himg, ← hV]
  exact Submodule.map_injective_of_injective V.subtype_injective
    (hmap.trans (Submodule.map_subtype_top V).symm)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

private def comapSpanEquiv (Λ : Submodule ℤ E) :
    (ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) ≃ₗ[ℤ] Λ :=
  Submodule.comapSubtypeEquivOfLe (le_restrictScalars_span Λ)

omit [MeasurableSpace E] [BorelSpace E] in

theorem countable_of_discreteTopology (Λ : Submodule ℤ E) [DiscreteTopology Λ] : Countable Λ := by
  have hdisc : DiscreteTopology (ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) :=
    ZLattice.comap_discreteTopology ℝ Λ continuous_subtype_val Subtype.val_injective
  have hzl : IsZLattice ℝ (ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) :=
    ⟨span_comap_span_eq_top Λ⟩
  exact Countable.of_equiv _ (comapSpanEquiv Λ).toEquiv


theorem exists_isAddFundamentalDomain_measure_smul_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    ∃ F : Set E, MeasurableSet F ∧ (∀ x : E, ∃! v : Λ, (v : E) + x ∈ F) ∧
      ∀ A : Set E, MeasurableSet A → Convex ℝ A → ∀ s : ℝ, 1 ≤ s →
        ENNReal.ofReal (s ^ (finrank ℝ E - finrank ℤ Λ)) * μ (F ∩ (A + (Λ : Set E))) ≤
          μ (F ∩ ((s • A) + (Λ : Set E))) := by
  have hcount : Countable Λ := countable_of_discreteTopology Λ
  set V : Submodule ℝ E := Submodule.span ℝ (Λ : Set E) with hV
  obtain ⟨W, hcompl⟩ := V.exists_isCompl
  set e : (↥V × ↥W) ≃L[ℝ] E :=
    (Submodule.prodEquivOfIsCompl V W hcompl).toContinuousLinearEquiv with he
  have hea : ∀ p : ↥V × ↥W, e p = (p.1 : E) + (p.2 : E) := fun _ ↦ rfl
  set Λ' : Submodule ℤ ↥V := ZLattice.comap ℝ Λ V.subtype with hΛ'
  have hmemΛ' : ∀ y : ↥V, y ∈ Λ' ↔ (y : E) ∈ Λ := fun _ ↦ Iff.rfl
  have hΛV : ∀ v : E, v ∈ Λ → v ∈ V := fun _ hv ↦ Submodule.subset_span hv
  have hdisc : DiscreteTopology Λ' :=
    ZLattice.comap_discreteTopology ℝ Λ continuous_subtype_val Subtype.val_injective
  have hzl : IsZLattice ℝ Λ' := ⟨span_comap_span_eq_top Λ⟩
  have hcount' : Countable Λ' := inferInstance
  -- the fundamental parallelepiped of `Λ` inside its span
  have hmodfin : Module.Finite ℤ Λ' := ZLattice.module_finite ℝ Λ'
  have hfree : Module.Free ℤ Λ' := ZLattice.module_free ℝ Λ'
  set bZ : Basis (Module.Free.ChooseBasisIndex ℤ Λ') ℤ Λ' := Module.Free.chooseBasis ℤ Λ' with hbZ
  set bR : Basis (Module.Free.ChooseBasisIndex ℤ Λ') ℝ ↥V := bZ.ofZLatticeBasis ℝ Λ' with hbR
  set FV : Set ↥V := ZSpan.fundamentalDomain bR with hFVdef
  have hFVm : MeasurableSet FV := ZSpan.fundamentalDomain_measurableSet bR
  have hFVfd : ∀ y : ↥V, ∃! v : Λ', (v : ↥V) + y ∈ FV := fun y ↦
    existsUnique_of_eq (bZ.ofZLatticeBasis_span ℝ)
      (ZSpan.exist_unique_vadd_mem_fundamentalDomain bR y)
  -- the slab in `E`
  set F : Set E := e '' (FV ×ˢ (univ : Set ↥W)) with hFdef
  have hmemF : ∀ y : E, y ∈ F ↔ (e.symm y).1 ∈ FV := by
    intro y
    rw [hFdef]
    exact ⟨fun ⟨p, hp, hpy⟩ ↦ by simpa [← hpy] using hp.1,
      fun hy ↦ ⟨e.symm y, ⟨hy, Set.mem_univ _⟩, by simp⟩⟩
  have hFm : MeasurableSet F := by
    rw [show F = (e.symm : E → ↥V × ↥W) ⁻¹' (FV ×ˢ (univ : Set ↥W)) from by
      ext y; rw [hmemF y]; simp]
    exact (hFVm.prod MeasurableSet.univ).preimage e.symm.continuous.measurable
  have hπ : ∀ (v : Λ) (x : E),
      (e.symm ((v : E) + x)).1 = (⟨(v : E), hΛV _ v.2⟩ : ↥V) + (e.symm x).1 := by
    intro v x
    have hev : e.symm (v : E) = ((⟨(v : E), hΛV _ v.2⟩ : ↥V), (0 : ↥W)) := by
      refine e.injective ?_
      rw [ContinuousLinearEquiv.apply_symm_apply, hea]
      simp
    rw [map_add, hev]
    rfl
  have hFfd : ∀ x : E, ∃! v : Λ, (v : E) + x ∈ F := by
    intro x
    obtain ⟨u, hu, huq⟩ := hFVfd (e.symm x).1
    have huΛ : ((u : ↥V) : E) ∈ Λ := u.2
    refine ⟨⟨((u : ↥V) : E), huΛ⟩, ?_, ?_⟩
    · change ((u : ↥V) : E) + x ∈ F
      rw [hmemF, hπ ⟨((u : ↥V) : E), huΛ⟩ x,
        show (⟨((u : ↥V) : E), hΛV _ huΛ⟩ : ↥V) = (u : ↥V) from Subtype.ext rfl]
      exact hu
    · intro w hw
      have hw2 : (w : E) + x ∈ F := hw
      rw [hmemF, hπ w x] at hw2
      have hw' : (⟨⟨(w : E), hΛV _ w.2⟩, w.2⟩ : Λ') = u := huq _ hw2
      exact Subtype.ext (congrArg (fun z : Λ' ↦ ((z : ↥V) : E)) hw')
  refine ⟨F, hFm, hFfd, ?_⟩
  intro A hAm hAc s hs
  -- the transport of the Haar measure to the product
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, ∀ S : Set E, MeasurableSet S →
      μ S = c * ((addHaar : Measure ↥V).prod (addHaar : Measure ↥W)) (e ⁻¹' S) := by
    set ν : Measure (↥V × ↥W) := μ.map e.symm with hν
    have hνHaar : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map μ
    obtain ⟨c, hcν⟩ : ∃ c : ℝ≥0∞, ν = c • ((addHaar : Measure ↥V).prod (addHaar : Measure ↥W)) :=
      ⟨addHaarScalarFactor ν ((addHaar : Measure ↥V).prod (addHaar : Measure ↥W)),
        isAddLeftInvariant_eq_smul _ _⟩
    refine ⟨c, fun S hS ↦ ?_⟩
    have h1 : ν (e ⁻¹' S) = μ S := by
      rw [hν, Measure.map_apply e.symm.continuous.measurable
        (hS.preimage e.continuous.measurable)]
      congr 1
      ext y
      simp
    rw [← h1, hcν]
    simp
  -- the transport of the sets
  have hpreadd : ∀ X Y : Set E, e ⁻¹' (X + Y) = (e ⁻¹' X) + (e ⁻¹' Y) := by
    intro X Y
    ext p
    simp only [Set.mem_preimage, Set.mem_add]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨e.symm x, by simpa using hx, e.symm y, by simpa using hy, ?_⟩
      rw [← map_add, hxy]
      exact e.symm_apply_apply p
    · rintro ⟨p₁, h₁, p₂, h₂, rfl⟩
      exact ⟨e p₁, h₁, e p₂, h₂, (map_add e p₁ p₂).symm⟩
  have hpresmul : ∀ (t : ℝ) (X : Set E), e ⁻¹' (t • X) = t • (e ⁻¹' X) := by
    intro t X
    ext p
    simp only [Set.mem_preimage, Set.mem_smul_set]
    constructor
    · rintro ⟨a, ha, hae⟩
      refine ⟨e.symm a, by simpa using ha, ?_⟩
      rw [← map_smul, hae]
      exact e.symm_apply_apply p
    · rintro ⟨q, hq, rfl⟩
      exact ⟨e q, hq, (map_smul e t q).symm⟩
  have hpreΛ : e ⁻¹' (Λ : Set E) = ((Λ'.prod (⊥ : Submodule ℤ ↥W)) : Set (↥V × ↥W)) := by
    ext p
    simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_prod, Submodule.mem_bot, hea]
    constructor
    · intro hp
      have hpV : (p.1 : E) + (p.2 : E) ∈ V := hΛV _ hp
      have h2 : (p.2 : E) ∈ V := by
        rw [show (p.2 : E) = ((p.1 : E) + (p.2 : E)) - (p.1 : E) from by abel]
        exact Submodule.sub_mem _ hpV p.1.2
      have h3 : p.2 = 0 := by
        have hmem : (p.2 : E) ∈ V ⊓ W := ⟨h2, p.2.2⟩
        rw [hcompl.inf_eq_bot] at hmem
        exact Subtype.ext (by simpa using hmem)
      refine ⟨(hmemΛ' p.1).2 ?_, h3⟩
      rw [show ((p.1 : ↥V) : E) = (p.1 : E) + (p.2 : E) from by
        rw [show (p.2 : E) = 0 from by rw [h3]; simp]; abel]
      exact hp
    · rintro ⟨h1, h2⟩
      rw [show (p.2 : E) = 0 from by rw [h2]; simp, add_zero]
      exact (hmemΛ' p.1).1 h1
  have hpreF : e ⁻¹' F = FV ×ˢ (univ : Set ↥W) := by
    ext p
    rw [Set.mem_preimage, hmemF]
    simp
  -- the rank bookkeeping
  have hr1 : finrank ℤ Λ = finrank ℝ ↥V := by
    rw [← ZLattice.rank ℝ Λ']
    exact ((comapSpanEquiv Λ).finrank_eq).symm
  have hr2 : finrank ℝ ↥V + finrank ℝ ↥W = finrank ℝ E :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  have hrank : finrank ℝ E - finrank ℤ Λ = finrank ℝ ↥W := by omega
  -- the comparison, transported
  have hsAm : MeasurableSet (s • A) := hAm.const_smul₀ s
  rw [hc _ (hFm.inter (measurableSet_add_lattice Λ hAm)),
    hc _ (hFm.inter (measurableSet_add_lattice Λ hsAm)), Set.preimage_inter, Set.preimage_inter,
    hpreF, hpreadd, hpreΛ, hpreadd, hpreΛ, hpresmul, hrank, mul_left_comm]
  exact mul_le_mul_right (measure_inter_add_prod_smul_le _ _ Λ' hFVfd hFVm
    (hAm.preimage e.continuous.measurable) (hAc.linear_preimage e.toLinearEquiv.toLinearMap) hs) c


theorem pow_mul_measure_inter_add_le (μ : Measure E) [μ.IsAddHaarMeasure] {Λ L : Submodule ℤ E}
    [DiscreteTopology Λ] [DiscreteTopology L] (hΛL : Λ ≤ L) {FL : Set E}
    (hL : ∀ x : E, ∃! v : L, (v : E) + x ∈ FL) (hmL : MeasurableSet FL) (hfin : μ FL ≠ ⊤)
    {A : Set E} (hAm : MeasurableSet A) (hAc : Convex ℝ A) {s : ℝ} (hs : 1 ≤ s)
    (hsepA : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ L → x - y ∈ Λ)
    (hsepB : ∀ x ∈ s • A, ∀ y ∈ s • A, x - y ∈ L → x - y ∈ Λ) :
    ENNReal.ofReal (s ^ (finrank ℝ E - finrank ℤ Λ)) * μ (FL ∩ (A + (L : Set E))) ≤
      μ (FL ∩ ((s • A) + (L : Set E))) := by
  have hcΛ : Countable Λ := countable_of_discreteTopology Λ
  have hcL : Countable L := countable_of_discreteTopology L
  obtain ⟨F, hFm, hFfd, hscale⟩ := exists_isAddFundamentalDomain_measure_smul_le μ Λ
  have hsAm : MeasurableSet (s • A) := hAm.const_smul₀ s
  rw [← measure_inter_add_eq_of_separated μ hΛL hFfd hL hFm hmL hfin hAm hsepA,
    ← measure_inter_add_eq_of_separated μ hΛL hFfd hL hFm hmL hfin hsAm hsepB]
  exact hscale A hAm hAc s hs

end Space

end ZLattice

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/SuccessiveMinima.lean
section




section

open Metric Module MeasureTheory Set

open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}




theorem Convex.mem_nhds_zero_of_symmetric (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) : B ∈ 𝓝 (0 : E) := by
  obtain ⟨x, hx⟩ := hB₂
  have hneg : -x ∈ B := hB₁ x (interior_subset hx)
  have h0 : (0 : E) ∈ interior B := by
    have := hB₀.combo_interior_self_mem_interior hx hneg (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  exact mem_interior_iff_mem_nhds.1 h0


theorem mem_smul_of_gauge_lt (hB₀ : Convex ℝ B) (h₀ : B ∈ 𝓝 (0 : E)) {t : ℝ} {x : E}
    (h : gauge B x < t) : x ∈ t • B := by
  have hx : x ∈ {y : E | gauge B y ≤ gauge B x} := by simp
  rw [setOfPred_gauge_le_eq hB₀ (mem_of_mem_nhds h₀) (absorbent_nhds_zero h₀)
    (gauge_nonneg x)] at hx
  exact mem_iInter₂.1 hx t h


theorem gauge_le_iff_mem_smul (hB₀ : Convex ℝ B) (hB₄ : IsClosed B) (h₀ : B ∈ 𝓝 (0 : E)) {t : ℝ}
    (ht : 0 < t) {x : E} : gauge B x ≤ t ↔ x ∈ t • B := by
  refine ⟨fun h ↦ ?_, gauge_le_of_mem ht.le⟩
  have h1 : gauge B (t⁻¹ • x) ≤ 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 ht.le), smul_eq_mul, inv_mul_le_iff₀ ht, mul_one]
    exact h
  have h2 : t⁻¹ • x ∈ B := by
    rw [← hB₄.closure_eq]
    exact (gauge_le_one_iff_mem_closure hB₀ h₀).1 h1
  rwa [mem_smul_set_iff_inv_smul_mem₀ ht.ne']

namespace ZLattice

variable {i : ℕ}


noncomputable def successiveMinimum (L : Submodule ℤ E) (B : Set E) (i : ℕ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ v : Fin (i + 1) → E,
    (∀ j, v j ∈ (t • B) ∩ (L : Set E)) ∧ LinearIndependent ℝ v}

variable {L : Submodule ℤ E}


theorem successiveMinimum_le {t : ℝ} (ht : 0 < t) {v : Fin (i + 1) → E}
    (hv : ∀ j, v j ∈ (t • B) ∩ (L : Set E)) (hind : LinearIndependent ℝ v) :
    successiveMinimum L B i ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨ht, v, hv, hind⟩



variable [FiniteDimensional ℝ E]

section Elementary

variable [DiscreteTopology L] [IsZLattice ℝ L]


private theorem exists_basis_mem (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ j, b j ∈ L := by
  classical
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = finrank ℝ E := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
  refine ⟨((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L).reindex
    (Fintype.equivFinOfCardEq hcard), fun j ↦ ?_⟩
  simp only [Basis.reindex_apply, Basis.ofZLatticeBasis_apply]
  exact SetLike.coe_mem _


private theorem exists_mem_minimumSet (hi : i < finrank ℝ E) (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) :
    ∃ t : ℝ, 0 < t ∧ ∃ v : Fin (i + 1) → E,
      (∀ j, v j ∈ (t • B) ∩ (L : Set E)) ∧ LinearIndependent ℝ v := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨b, hb⟩ := exists_basis_mem L
  set v : Fin (i + 1) → E := fun j ↦ b (j.castLE hi)
  set t : ℝ := 1 + ∑ j, gauge B (v j)
  have hlt : ∀ j, gauge B (v j) < t := fun j ↦ by
    have : gauge B (v j) ≤ ∑ k, gauge B (v k) :=
      Finset.single_le_sum (fun k _ ↦ gauge_nonneg (v k)) (Finset.mem_univ j)
    linarith
  refine ⟨t, ?_, v, fun j ↦ ⟨mem_smul_of_gauge_lt hB₀ h₀ (hlt j), ?_⟩, ?_⟩
  · have : (0 : ℝ) ≤ ∑ j, gauge B (v j) :=
      Finset.sum_nonneg fun j _ ↦ gauge_nonneg (v j)
    linarith
  · exact hb _
  · exact b.linearIndependent.comp _ fun a c h ↦ Fin.castLE_injective hi h


theorem le_successiveMinimum (hi : i < finrank ℝ E) (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) {c : ℝ}
    (H : ∀ t : ℝ, 0 < t → ∀ v : Fin (i + 1) → E, (∀ j, v j ∈ (t • B) ∩ (L : Set E)) →
      LinearIndependent ℝ v → c ≤ t) :
    c ≤ successiveMinimum L B i :=
  le_csInf (exists_mem_minimumSet hi hB₀ hB₁ hB₂) fun _ ht ↦ H _ ht.1 _ ht.2.choose_spec.1
    ht.2.choose_spec.2

end Elementary


theorem successiveMinimum_eq_zero_of_le (L : Submodule ℤ E) (B : Set E) (hi : finrank ℝ E ≤ i) :
    successiveMinimum L B i = 0 := by
  have hempty : {t : ℝ | 0 < t ∧ ∃ v : Fin (i + 1) → E,
      (∀ j, v j ∈ (t • B) ∩ (L : Set E)) ∧ LinearIndependent ℝ v} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro -
    rintro ⟨v, -, hind⟩
    have := hind.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  rw [successiveMinimum, hempty, Real.sInf_empty]


theorem successiveMinimum_le_of_le [DiscreteTopology L] [IsZLattice ℝ L] {j : ℕ} (hij : i ≤ j)
    (hj : j < finrank ℝ E) (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) :
    successiveMinimum L B i ≤ successiveMinimum L B j := by
  refine le_csInf (exists_mem_minimumSet hj hB₀ hB₁ hB₂) ?_
  rintro t ⟨ht, v, hv, hind⟩
  have hle : i + 1 ≤ j + 1 := by omega
  refine successiveMinimum_le ht (v := fun k ↦ v (k.castLE hle)) (fun k ↦ hv _) ?_
  exact hind.comp _ fun a c h ↦ Fin.castLE_injective hle h

section Discrete

variable [DiscreteTopology L]


private theorem finite_gauge_le_inter (L : Submodule ℤ E) [DiscreteTopology L]
    (h₀ : B ∈ 𝓝 (0 : E)) (hB₃ : Bornology.IsBounded B) (t : ℝ) :
    ({x : E | gauge B x ≤ t} ∩ (L : Set E)).Finite := by
  obtain ⟨R, hR, hRB⟩ := hB₃.subset_closedBall_lt 0 0
  refine Metric.finite_isBounded_inter_isClosed ?_ ?_ ?_
  · exact DiscreteTopology.isDiscrete
  · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R * t)).subset fun x hx ↦ ?_
    have hx' : ‖x‖ / R ≤ t :=
      le_trans (le_gauge_of_subset_closedBall (absorbent_nhds_zero h₀) hR.le hRB) hx
    rw [mem_closedBall_zero_iff]
    rw [div_le_iff₀ hR] at hx'
    linarith [hx', mul_comm t R]
  · have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discrete


private theorem exists_gauge_min (L : Submodule ℤ E) [DiscreteTopology L] (h₀ : B ∈ 𝓝 (0 : E))
    (hB₃ : Bornology.IsBounded B) {S : Set E} (hS : S ⊆ (L : Set E)) (hne : S.Nonempty) :
    ∃ w ∈ S, ∀ y ∈ S, gauge B w ≤ gauge B y := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hfin : (S ∩ {x : E | gauge B x ≤ gauge B x₀}).Finite := by
    refine (finite_gauge_le_inter L h₀ hB₃ (gauge B x₀)).subset fun x hx ↦ ⟨hx.2, hS hx.1⟩
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image _ (gauge B) hfin ⟨x₀, hx₀, by simp⟩
  refine ⟨w, hw.1, fun y hy ↦ ?_⟩
  by_cases hy' : gauge B y ≤ gauge B x₀
  · exact hmin y ⟨hy, hy'⟩
  · exact le_trans (hmin x₀ ⟨hx₀, by simp⟩) (not_le.1 hy').le

variable [IsZLattice ℝ L]


private theorem exists_pos_le_gauge (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (h₀ : B ∈ 𝓝 (0 : E)) (hB₃ : Bornology.IsBounded B) (hE : 0 < finrank ℝ E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ (L : Set E), x ≠ 0 → δ ≤ gauge B x := by
  obtain ⟨b, hb⟩ := exists_basis_mem L
  have hne : {x : E | x ∈ (L : Set E) ∧ x ≠ 0}.Nonempty :=
    ⟨b ⟨0, hE⟩, hb _, b.ne_zero _⟩
  obtain ⟨w, hw, hwmin⟩ := exists_gauge_min L h₀ hB₃ (fun y hy ↦ hy.1) hne
  refine ⟨gauge B w, ?_, fun x hx hx0 ↦ hwmin x ⟨hx, hx0⟩⟩
  rw [gauge_pos (absorbent_nhds_zero h₀) ((NormedSpace.isVonNBounded_iff ℝ).2 hB₃)]
  exact hw.2


theorem successiveMinimum_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    (hB₃ : Bornology.IsBounded B) (hi : i < finrank ℝ E) : 0 < successiveMinimum L B i := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨δ, hδ, hlow⟩ := exists_pos_le_gauge L h₀ hB₃ (by omega)
  refine lt_of_lt_of_le hδ (le_successiveMinimum hi hB₀ hB₁ hB₂ fun t ht v hv hind ↦ ?_)
  exact (hlow (v 0) (hv 0).2 (hind.ne_zero 0)).trans (gauge_le_of_mem ht.le (hv 0).1)

end Discrete

section Attainment

variable [DiscreteTopology L] [IsZLattice ℝ L]


private theorem exists_gauge_eq_aux (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    (hB₃ : Bornology.IsBounded B) :
    ∀ m : ℕ, m ≤ finrank ℝ E → ∃ v : Fin m → E, (∀ j, v j ∈ (L : Set E)) ∧
      LinearIndependent ℝ v ∧ (∀ j : Fin m, gauge B (v j) = successiveMinimum L B j) ∧
      ∀ y ∈ (L : Set E), y ∉ Submodule.span ℝ (Set.range v) → ∀ j, gauge B (v j) ≤ gauge B y := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  intro m
  induction m with
  | zero =>
    exact fun _ ↦ ⟨Fin.elim0, fun j ↦ j.elim0, linearIndependent_empty_type, fun j ↦ j.elim0,
      fun _ _ _ j ↦ j.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨v, hvL, hvind, hvmin, hvlow⟩ := ih (by omega)
    have hrank : finrank ℝ (Submodule.span ℝ (Set.range v)) = m := by
      rw [finrank_span_eq_card hvind, Fintype.card_fin]
    have hWlt : Submodule.span ℝ (Set.range v) < ⊤ :=
      Submodule.lt_top_of_finrank_lt_finrank (by rw [hrank]; omega)
    have hne : {y : E | y ∈ (L : Set E) ∧ y ∉ Submodule.span ℝ (Set.range v)}.Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hcon
      refine hWlt.ne (top_le_iff.1 ?_)
      rw [← (IsZLattice.span_top (K := ℝ) (L := L) : Submodule.span ℝ (L : Set E) = ⊤)]
      refine Submodule.span_le.2 fun y hy ↦ ?_
      by_contra hyW
      exact hcon y ⟨hy, hyW⟩
    obtain ⟨w, hw, hwmin⟩ := exists_gauge_min L h₀ hB₃ (fun y hy ↦ hy.1) hne
    obtain ⟨hwL, hwW⟩ := hw
    have hgle : ∀ j : Fin (m + 1), gauge B ((Fin.snoc v w : Fin (m + 1) → E) j) ≤ gauge B w := by
      refine Fin.lastCases ?_ fun k ↦ ?_
      · simp
      · simpa using hvlow w hwL hwW k
    have hv'ind : LinearIndependent ℝ (Fin.snoc v w : Fin (m + 1) → E) := hvind.finSnoc hwW
    have hv'L : ∀ j : Fin (m + 1), (Fin.snoc v w : Fin (m + 1) → E) j ∈ (L : Set E) := by
      refine Fin.lastCases ?_ fun k ↦ ?_
      · simpa using hwL
      · simpa using hvL k
    have hgw : gauge B w = successiveMinimum L B m := by
      refine le_antisymm ?_ ?_
      · refine le_successiveMinimum (by omega) hB₀ hB₁ hB₂ fun t ht u hu huind ↦ ?_
        have hex : ∃ k, u k ∉ Submodule.span ℝ (Set.range v) := by
          by_contra hcon
          rw [not_exists] at hcon
          have hle : Submodule.span ℝ (Set.range u) ≤ Submodule.span ℝ (Set.range v) := by
            refine Submodule.span_le.2 ?_
            rintro _ ⟨k, rfl⟩
            exact not_not.1 (hcon k)
          have := Submodule.finrank_mono hle
          rw [finrank_span_eq_card huind, Fintype.card_fin, hrank] at this
          omega
        obtain ⟨k, hk⟩ := hex
        exact (hwmin (u k) ⟨(hu k).2, hk⟩).trans (gauge_le_of_mem ht.le (hu k).1)
      · refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
        refine successiveMinimum_le (lt_of_le_of_lt (gauge_nonneg w) ht)
          (v := Fin.snoc v w) (fun j ↦ ⟨?_, hv'L j⟩) hv'ind
        exact mem_smul_of_gauge_lt hB₀ h₀ (lt_of_le_of_lt (hgle j) ht)
    refine ⟨Fin.snoc v w, hv'L, hv'ind, ?_, ?_⟩
    · refine Fin.lastCases ?_ fun k ↦ ?_
      · simpa using hgw
      · simpa using hvmin k
    · intro y hy hyW
      have hsub : Set.range v ⊆ Set.range (Fin.snoc v w : Fin (m + 1) → E) := by
        rw [Set.range_subset_iff]
        exact fun k ↦ ⟨k.castSucc, by simp⟩
      have hyW' : y ∉ Submodule.span ℝ (Set.range v) := fun h ↦
        hyW (Submodule.span_mono hsub h)
      refine Fin.lastCases ?_ fun k ↦ ?_
      · simpa using hwmin y ⟨hy, hyW'⟩
      · simpa using hvlow y hy hyW' k


theorem exists_linearIndependent_gauge_eq_successiveMinimum (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    ∃ v : Fin (finrank ℝ E) → E, (∀ j, v j ∈ (L : Set E)) ∧ LinearIndependent ℝ v ∧
      ∀ j : Fin (finrank ℝ E), gauge B (v j) = successiveMinimum L B j :=
  let ⟨v, hvL, hvind, hvmin, _⟩ := exists_gauge_eq_aux L hB₀ hB₁ hB₂ hB₃ (finrank ℝ E) le_rfl
  ⟨v, hvL, hvind, hvmin⟩




theorem successiveMinimum_le_gauge_of_notMem_span (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    {v : Fin (finrank ℝ E) → E} (hvL : ∀ i, v i ∈ (L : Set E)) (hvind : LinearIndependent ℝ v)
    (hvg : ∀ i, gauge B (v i) = successiveMinimum L B i) :
    ∀ j : ℕ, j ≤ finrank ℝ E → ∀ y ∈ (L : Set E),
      y ∉ Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) →
        successiveMinimum L B j ≤ gauge B y := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  intro j
  induction j with
  | zero =>
    intro _ y hy hspan
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    have htpos : 0 < t := lt_of_le_of_lt (gauge_nonneg _) ht
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine successiveMinimum_le htpos (v := fun _ : Fin (0 + 1) ↦ y)
      (fun _ ↦ ⟨mem_smul_of_gauge_lt hB₀ h₀ ht, hy⟩) ?_
    refine (linearIndependent_subsingleton_index_iff _).2 fun _ ↦ ?_
    intro hy0
    rw [hy0] at hspan
    exact hspan (Submodule.zero_mem _)
  | succ j ih =>
    intro hj y hy hspan
    have hjn : j < finrank ℝ E := hj
    have hprev : successiveMinimum L B j ≤ gauge B y :=
      ih hjn.le y hy fun h ↦
        hspan (Submodule.span_mono (Set.image_mono fun i hi ↦ Nat.lt_succ_of_lt hi) h)
    have hrange : Set.range (v ∘ Fin.castLE hj)
        = v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j + 1} := by
      rw [Set.range_comp, Fin.range_castLE]
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    have htpos : 0 < t := lt_of_le_of_lt (gauge_nonneg _) ht
    refine successiveMinimum_le (i := j + 1) htpos (v := Fin.snoc (v ∘ Fin.castLE hj) y) ?_ ?_
    · refine Fin.lastCases ?_ (fun k ↦ ?_)
      · rw [Fin.snoc_last]
        exact ⟨mem_smul_of_gauge_lt hB₀ h₀ ht, hy⟩
      · rw [Fin.snoc_castSucc]
        refine ⟨mem_smul_of_gauge_lt hB₀ h₀ ?_, hvL _⟩
        calc gauge B ((v ∘ Fin.castLE hj) k) = successiveMinimum L B (k.castLE hj) := hvg _
          _ ≤ successiveMinimum L B j :=
              successiveMinimum_le_of_le (by simpa using Fin.is_le k) hjn hB₀ hB₁ hB₂
          _ ≤ gauge B y := hprev
          _ < t := ht
    · rw [linearIndependent_finSnoc]
      exact ⟨hvind.comp _ fun _ _ h ↦ Fin.castLE_injective hj h, fun hmem ↦ hspan (hrange ▸ hmem)⟩


theorem mem_span_of_gauge_lt_successiveMinimum (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    {v : Fin (finrank ℝ E) → E} (hvL : ∀ i, v i ∈ (L : Set E)) (hvind : LinearIndependent ℝ v)
    (hvg : ∀ i, gauge B (v i) = successiveMinimum L B i) {y : E} (hy : y ∈ (L : Set E)) {j : ℕ}
    (hgy : gauge B y < successiveMinimum L B j) :
    y ∈ Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) := by
  by_contra hspan
  rcases le_or_gt (finrank ℝ E) j with hj | hj
  · rw [successiveMinimum_eq_zero_of_le L B hj] at hgy
    exact absurd hgy (not_lt.2 (gauge_nonneg _))
  · exact absurd (successiveMinimum_le_gauge_of_notMem_span L hB₀ hB₁ hB₂ hvL hvind hvg j hj.le y
      hy hspan) (not_le.2 hgy)

end Attainment







end ZLattice



section Regrouping


theorem Finset.prod_pow_le_prod_range {f : ℕ → ℝ} {N : ℕ} (hf0 : ∀ i, 0 ≤ f i)
    (hmono : ∀ i j, i ≤ j → j < N → f i ≤ f j) (d : ℕ) :
    ∀ k, d * k ≤ N → ∏ j ∈ Finset.range k, f (d * j) ^ d ≤ ∏ i ∈ Finset.range (d * k), f i := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hle
    have hk : d * k ≤ N := le_trans (Nat.mul_le_mul_left d (Nat.le_succ k)) hle
    have hsplit : d * (k + 1) = d * k + d := by ring
    rw [Finset.prod_range_succ, hsplit, Finset.prod_range_add]
    refine mul_le_mul (ih hk) ?_ (pow_nonneg (hf0 _) _)
      (Finset.prod_nonneg fun i _ ↦ hf0 i)
    calc f (d * k) ^ d = ∏ _i ∈ Finset.range d, f (d * k) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range d, f (d * k + i) := by
          refine Finset.prod_le_prod (fun i _ ↦ hf0 _) fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          exact hmono _ _ (Nat.le_add_right _ _) (by omega)

end Regrouping















end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/MinkowskiSecond.lean
section




section

open Metric Module MeasureTheory Set

open scoped ENNReal Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}

namespace ZLattice

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E}




private def crossPolytope {n : ℕ} (b : Basis (Fin n) ℝ E) : Set E :=
  b.equivFun ⁻¹' {x : Fin n → ℝ | ∑ i, |x i| < 1}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

private theorem crossPolytope_subset {n : ℕ} (b : Basis (Fin n) ℝ E) (hB₀ : Convex ℝ B)
    (h₀ : B ∈ 𝓝 (0 : E)) (hB₁ : ∀ x ∈ B, -x ∈ B) (hb : ∀ j, gauge B (b j) = 1) :
    crossPolytope b ⊆ B := by
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  intro x hx
  have hx' : ∑ i, |b.repr x i| < 1 := hx
  have hg : gauge B x ≤ ∑ i, |b.repr x i| := by
    conv_lhs => rw [← b.sum_repr x]
    refine (gauge_sum_le hB₀ (absorbent_nhds_zero h₀) _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [gauge_smul hbal, hb i, mul_one, Real.norm_eq_abs]
  simpa using mem_smul_of_gauge_lt hB₀ h₀ (hg.trans_lt hx')


private theorem measure_crossPolytope {n : ℕ} (b : Basis (Fin n) ℝ E) (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    μ (crossPolytope b) =
      ENNReal.ofReal (2 ^ n / Nat.factorial n) * μ (ZSpan.fundamentalDomain b) := by
  classical
  set K : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∑ i, |x i| < 1} with hK
  set Q : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1 with hQ
  have hmK : MeasurableSet K := by
    have : Continuous fun x : Fin n → ℝ ↦ ∑ i, |x i| := by fun_prop
    exact this.measurable measurableSet_Iio
  have hmQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hmeas : Measurable (b.equivFun : E → (Fin n → ℝ)) :=
    (b.equivFun.toLinearMap.continuous_of_finiteDimensional).measurable
  obtain ⟨c, _, hc⟩ := b.equivFun.toLinearMap.exists_map_addHaar_eq_smul_addHaar μ volume
    b.equivFun.surjective
  have hpre : ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      μ ((b.equivFun : E → (Fin n → ℝ)) ⁻¹' S) = c * volume S := by
    intro S hS
    rw [← Measure.map_apply hmeas hS]
    change (Measure.map (b.equivFun.toLinearMap : E → (Fin n → ℝ)) μ) S = _
    rw [hc, Measure.smul_apply, smul_eq_mul]
  have hfd : ZSpan.fundamentalDomain b = (b.equivFun : E → (Fin n → ℝ)) ⁻¹' Q := by
    ext x
    simp [ZSpan.fundamentalDomain, hQ, Basis.equivFun_apply]
  have hvolQ : volume Q = 1 := by
    rw [hQ, volume_pi_pi]
    simp
  have hvolK : volume K = ENNReal.ofReal (2 ^ n / Nat.factorial n) := by
    have hKeq : K = {x : Fin n → ℝ | ∑ i, |x i| ^ (1 : ℝ) < 1} := by
      simp only [hK, Real.rpow_one]
    have hΓ2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    rw [hKeq, MeasureTheory.volume_sum_rpow_lt_one (Fin n) (p := 1) le_rfl]
    norm_num [hΓ2, Real.Gamma_nat_eq_factorial n]
  rw [crossPolytope, hpre _ hmK, hfd, hpre _ hmQ, hvolK, hvolQ, mul_one]
  ring


theorem covolume_le_prod_successiveMinimum_mul_measure (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    2 ^ finrank ℝ E / (Nat.factorial (finrank ℝ E)) * covolume L μ ≤
      (∏ i ∈ Finset.range (finrank ℝ E), successiveMinimum L B i) * (μ B).toReal := by
  classical
  set n := finrank ℝ E with hn
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  have hpos : ∀ j : Fin n, 0 < successiveMinimum L B (j : ℕ) :=
    fun j ↦ successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ j.isLt
  have hcard : Fintype.card (Fin n) = finrank ℝ E := by simp [hn]
  -- the scaled family, a basis of vectors of gauge one
  set w : Fin n → E := fun j ↦ (successiveMinimum L B (j : ℕ))⁻¹ • v j with hw
  have hwind : LinearIndependent ℝ w :=
    hvind.units_smul fun j : Fin n ↦
      Units.mk0 ((successiveMinimum L B (j : ℕ))⁻¹) (inv_ne_zero (hpos j).ne')
  set b₀ : Basis (Fin n) ℝ E := basisOfLinearIndependentOfCardEqFinrank' w hwind hcard with hb₀
  have hb₀c : ⇑b₀ = w := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hgw : ∀ j, gauge B (b₀ j) = 1 := by
    intro j
    rw [hb₀c, hw, gauge_smul_of_nonneg (inv_nonneg.2 (hpos j).le), hvg j, smul_eq_mul,
      inv_mul_cancel₀ (hpos j).ne']
  -- the two bases of `E` coming from the lattice and from the minima
  have hcardL : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, hn]
  set bZ : Basis (Fin n) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq hcardL) with hbZ
  set bR : Basis (Fin n) ℝ E := bZ.ofZLatticeBasis ℝ L with hbR
  set bv : Basis (Fin n) ℝ E := basisOfLinearIndependentOfCardEqFinrank' v hvind hcard with hbv
  have hbvc : ⇑bv = v := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  -- the determinant of the realizing family in the scaled basis is the product of the minima
  have hprod : b₀.det ⇑bv = ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
    have hsm : ⇑bv = fun j : Fin n ↦ successiveMinimum L B (j : ℕ) • b₀ j := by
      funext j
      rw [hbvc, hb₀c, hw, smul_smul, mul_inv_cancel₀ (hpos j).ne', one_smul]
    rw [hsm, b₀.det.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one]
  -- the determinant of the realizing family in a lattice basis is a nonzero integer
  have hint : ∃ m : ℤ, bR.det ⇑bv = (m : ℝ) := by
    refine ⟨bZ.det fun j ↦ (⟨v j, hvL j⟩ : L), ?_⟩
    have hmat : bR.toMatrix ⇑bv
        = (bZ.toMatrix fun j ↦ (⟨v j, hvL j⟩ : L)).map ((↑) : ℤ → ℝ) := by
      ext i j
      rw [Matrix.map_apply, Basis.toMatrix_apply, Basis.toMatrix_apply, hbvc]
      exact bZ.ofZLatticeBasis_repr_apply ℝ L ⟨v j, hvL j⟩ i
    rw [Basis.det_apply, hmat, Basis.det_apply]
    exact (RingHom.map_det (Int.castRingHom ℝ) _).symm
  obtain ⟨m, hm⟩ := hint
  have hne : bR.det ⇑bv ≠ 0 := by
    intro h
    have := Basis.det_mul_det bR bv bR
    rw [h, zero_mul, Basis.det_self] at this
    exact one_ne_zero this.symm
  have hone : (1 : ℝ) ≤ |bR.det ⇑bv| := by
    rw [hm, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (by simpa [hm] using hne)
  -- the change of basis, and the bound on the determinant of the lattice basis
  have hchain : b₀.det ⇑bR * bR.det ⇑bv = ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
    rw [Basis.det_mul_det, hprod]
  have hprodpos : 0 < ∏ j : Fin n, successiveMinimum L B (j : ℕ) :=
    Finset.prod_pos fun j _ ↦ hpos j
  have hdetle : |b₀.det ⇑bR| ≤ ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
    have h1 : |b₀.det ⇑bR| * |bR.det ⇑bv| = ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
      rw [← abs_mul, hchain, abs_of_pos hprodpos]
    nlinarith [abs_nonneg (b₀.det ⇑bR)]
  -- the covolume against the fundamental domain of the scaled basis
  have hcov : covolume L μ = |b₀.det ((↑) ∘ bZ)| * μ.real (ZSpan.fundamentalDomain b₀) :=
    covolume_eq_det_mul_measureReal L μ bZ b₀
  have hcoe : ((↑) ∘ bZ : Fin n → E) = ⇑bR := by
    funext j
    rw [hbR, Function.comp_apply, Basis.ofZLatticeBasis_apply]
  -- the cross-polytope inside the body
  have hBfin : μ B ≠ ⊤ := hB₃.measure_lt_top.ne
  have hfdfin : μ (ZSpan.fundamentalDomain b₀) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded b₀).measure_lt_top.ne
  have hCB : μ.real (crossPolytope b₀) ≤ μ.real B :=
    measureReal_mono (crossPolytope_subset b₀ hB₀ h₀ hB₁ hgw) hBfin
  have hCvol : μ.real (crossPolytope b₀)
      = 2 ^ n / (Nat.factorial n) * μ.real (ZSpan.fundamentalDomain b₀) := by
    rw [measureReal_def, measureReal_def, measure_crossPolytope b₀ μ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hfdnn : 0 ≤ μ.real (ZSpan.fundamentalDomain b₀) := measureReal_nonneg
  have hkey : 2 ^ n / (Nat.factorial n : ℝ) * μ.real (ZSpan.fundamentalDomain b₀) ≤ μ.real B := by
    rw [← hCvol]; exact hCB
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ successiveMinimum L B i) n] at hdetle hprodpos
  have hfac : (0 : ℝ) < 2 ^ n / (Nat.factorial n) := by positivity
  have hstep : |b₀.det ⇑bR| * (2 ^ n / (Nat.factorial n : ℝ) *
      μ.real (ZSpan.fundamentalDomain b₀)) ≤
      (∏ i ∈ Finset.range n, successiveMinimum L B i) * μ.real B :=
    le_trans (mul_le_mul_of_nonneg_right hdetle (mul_nonneg hfac.le hfdnn))
      (mul_le_mul_of_nonneg_left hkey hprodpos.le)
  rw [hcov, hcoe, ← measureReal_def]
  refine le_trans (le_of_eq ?_) hstep
  ring











omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

private theorem existsUnique_of_eq_minkowski {M N : Submodule ℤ E} (h : M = N) {F : Set E} {x : E}
    (hM : ∃! v : M, (v : E) + x ∈ F) : ∃! v : N, (v : E) + x ∈ F := by
  obtain ⟨u, hu, huq⟩ := hM
  refine ⟨⟨(u : E), h ▸ u.2⟩, hu, fun w hw ↦ ?_⟩
  have hwm : (w : E) ∈ M := h ▸ w.2
  have hwu : (⟨(w : E), hwm⟩ : M) = u := huq _ hw
  exact Subtype.ext (congrArg (fun z : M ↦ (z : E)) hwu)


private theorem exists_fundamentalDomain (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ F : Set E, MeasurableSet F ∧ (∀ x : E, ∃! v : L, (v : E) + x ∈ F) ∧ μ F ≠ ⊤ ∧
      (μ F).toReal = covolume L μ := by
  have hfin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
  set bZ := Module.Free.chooseBasis ℤ L with hbZ
  set bR := bZ.ofZLatticeBasis ℝ L with hbR
  have key : ∀ x : E, ∃! w : L, (w : E) + x ∈ ZSpan.fundamentalDomain bR := fun x ↦
    existsUnique_of_eq_minkowski (bZ.ofZLatticeBasis_span ℝ)
      (ZSpan.exist_unique_vadd_mem_fundamentalDomain bR x)
  refine ⟨ZSpan.fundamentalDomain bR, ZSpan.fundamentalDomain_measurableSet bR, key,
    (ZSpan.fundamentalDomain_isBounded bR).measure_lt_top.ne, ?_⟩
  rw [covolume_eq_measure_fundamentalDomain L μ (F := ZSpan.fundamentalDomain bR)
    (MeasureTheory.IsAddFundamentalDomain.mk'
      (ZSpan.fundamentalDomain_measurableSet bR).nullMeasurableSet key), measureReal_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

private theorem finrank_span_image_lt_le {m : ℕ} (v : Fin m → E) (j : ℕ) :
    finrank ℝ (Submodule.span ℝ (v '' {i : Fin m | (i : ℕ) < j})) ≤ j := by
  classical
  have himg : v '' {i : Fin m | (i : ℕ) < j}
      = (((Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < j)).image v : Finset E) : Set E) := by
    ext x
    simp [Set.mem_image]
  rw [himg]
  refine le_trans (finrank_span_finset_le_card _) (le_trans Finset.card_image_le ?_)
  refine le_trans (Finset.card_le_card_of_injOn (fun i : Fin m ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_range.2 (by simpa using hi)) Fin.val_injective.injOn) ?_
  simp


theorem prod_successiveMinimum_mul_measure_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    (∏ i ∈ Finset.range (finrank ℝ E), successiveMinimum L B i) * (μ B).toReal ≤
      2 ^ finrank ℝ E * covolume L μ := by
  classical
  obtain ⟨FL, hFLm, hFLfd, hFLfin, hFLcov⟩ := exists_fundamentalDomain L μ
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  set lam : ℕ → ℝ := successiveMinimum L B
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn0 | hnpos
  · -- a zero-dimensional space: the body and the fundamental domain are both the whole of `E`
    have hsub : Subsingleton E := by
      rw [← Module.finrank_zero_iff (R := ℝ)]
      exact hn0
    obtain ⟨w, hw, -⟩ := hFLfd 0
    have h0F : (0 : E) ∈ FL := by
      rwa [show (w : E) + (0 : E) = 0 from Subsingleton.elim _ _] at hw
    have hBF : B ⊆ FL := fun x _ ↦ by
      rwa [show x = (0 : E) from Subsingleton.elim _ _]
    rw [hn0]
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, pow_zero]
    rw [← hFLcov]
    exact ENNReal.toReal_mono hFLfin (measure_mono hBF)
  -- the open body, its dilates, and its measure
  have hCm : MeasurableSet (interior B) := isOpen_interior.measurableSet
  have hCc : Convex ℝ (interior B) := hB₀.interior
  have hmemC : ∀ t : ℝ, 0 < t → ∀ x : E, x ∈ t • interior B ↔ gauge B x < t := by
    intro t ht x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', ← gauge_lt_one_iff_mem_interior hB₀ h₀,
      gauge_smul_of_nonneg (inv_nonneg.2 ht.le), smul_eq_mul, inv_mul_lt_one₀ ht]
  have hvol : μ (interior B) = μ B := by
    refine le_antisymm (measure_mono interior_subset) ?_
    calc μ B ≤ μ (interior B ∪ frontier B) :=
          measure_mono fun x hx ↦ (em (x ∈ interior B)).imp id fun h ↦ ⟨subset_closure hx, h⟩
      _ ≤ μ (interior B) + μ (frontier B) := measure_union_le _ _
      _ = μ (interior B) := by rw [hB₀.addHaar_frontier μ, add_zero]
  have hAm : ∀ t : ℝ, MeasurableSet (t • interior B) := fun t ↦ hCm.const_smul₀ t
  -- positivity and monotonicity of the minima
  have hpos : ∀ i, i < finrank ℝ E → 0 < lam i :=
    fun i hi ↦ successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ hi
  have hmono : ∀ i j : ℕ, i ≤ j → j < finrank ℝ E → lam i ≤ lam j :=
    fun i j hij hj ↦ successiveMinimum_le_of_le hij hj hB₀ hB₁ hB₂
  -- the sublattices cut out by the flag of the family realizing the minima
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ → Submodule ℤ E, ∀ j, Λ j =
      L ⊓ (Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j})).restrictScalars ℤ :=
    ⟨_, fun _ ↦ rfl⟩
  have hΛle : ∀ j, Λ j ≤ L := fun j ↦ (hΛ j).le.trans inf_le_left
  have hΛdisc : ∀ j, DiscreteTopology (Λ j) := fun j ↦ discreteTopology_of_le (hΛle j)
  have hΛrank : ∀ j, finrank ℤ (Λ j) ≤ j := by
    intro j
    rw [finrank_int_eq_finrank_real (hΛle j)]
    refine le_trans (Submodule.finrank_mono ?_) (finrank_span_image_lt_le v j)
    refine Submodule.span_le.2 fun x hx ↦ ?_
    rw [hΛ j] at hx
    exact (Submodule.mem_inf.1 hx).2
  have hΛ0 : Λ 0 = ⊥ := by
    rw [hΛ 0]
    simp
  -- the separation hypothesis, straight from the dependence half of Cassels' Lemma 1
  have hsep : ∀ (j : ℕ) (t : ℝ), 0 < t → 2 * t ≤ lam j →
      ∀ x ∈ t • interior B, ∀ y ∈ t • interior B, x - y ∈ L → x - y ∈ Λ j := by
    intro j t ht hlt x hx y hy hxy
    have hgx : gauge B x < t := (hmemC t ht x).1 hx
    have hgy : gauge B y < t := (hmemC t ht y).1 hy
    have hadd := gauge_add_le hB₀ (absorbent_nhds_zero h₀) x (-y)
    rw [gauge_neg hB₁] at hadd
    have hg : gauge B (x - y) < lam j := by
      rw [sub_eq_add_neg]
      linarith
    have hspan : x - y ∈ Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) :=
      mem_span_of_gauge_lt_successiveMinimum L hB₀ hB₁ hB₂ hvL hvind hvg (j := j) hxy hg
    rw [hΛ j]
    exact Submodule.mem_inf.2 ⟨hxy, (Submodule.restrictScalars_mem ℤ _ _).2 hspan⟩
  -- the quotient measure of the dilates, one per minimum
  have hLcount : Countable L := countable_of_discreteTopology L
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ≥0∞, ∀ j,
      M j = μ (FL ∩ ((lam j / 2) • interior B + (L : Set E))) := ⟨_, fun _ ↦ rfl⟩
  have hbotfd : ∀ x : E, ∃! w : (⊥ : Submodule ℤ E), (w : E) + x ∈ (univ : Set E) :=
    fun _ ↦ ⟨0, Set.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  -- the base: below the first minimum the dilate injects into the quotient
  have hbase : M 0 = ENNReal.ofReal ((lam 0 / 2) ^ finrank ℝ E) * μ (interior B) := by
    have h0 : 0 < lam 0 := hpos 0 hnpos
    have hsep0 : ∀ x ∈ (lam 0 / 2) • interior B, ∀ y ∈ (lam 0 / 2) • interior B,
        x - y ∈ L → x - y ∈ (⊥ : Submodule ℤ E) := by
      intro x hx y hy hxy
      rw [← hΛ0]
      exact hsep 0 (lam 0 / 2) (by positivity) (by linarith) x hx y hy hxy
    have heq := measure_inter_add_eq_of_separated μ (bot_le : (⊥ : Submodule ℤ E) ≤ L)
      hbotfd hFLfd MeasurableSet.univ hFLm hFLfin (hAm (lam 0 / 2)) hsep0
    have hz : (lam 0 / 2) • interior B + ((⊥ : Submodule ℤ E) : Set E)
        = (lam 0 / 2) • interior B := by simp
    rw [hM, ← heq, Set.univ_inter, hz, Measure.addHaar_smul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (lam 0 / 2) ^ finrank ℝ E)]
  -- the inductive step: Cassels' Theorem IV applied at the `j`-th minimum
  have hstep : ∀ j, 1 ≤ j → j < finrank ℝ E →
      ENNReal.ofReal ((lam j / lam (j - 1)) ^ (finrank ℝ E - j)) * M (j - 1) ≤ M j := by
    intro j hj1 hjn
    have hjm : j - 1 < finrank ℝ E := by omega
    have hp1 : 0 < lam (j - 1) := hpos _ hjm
    have hpj : 0 < lam j := hpos _ hjn
    have hle : lam (j - 1) ≤ lam j := hmono _ _ (by omega) hjn
    have hs1 : 1 ≤ lam j / lam (j - 1) := (one_le_div hp1).2 hle
    have hsA : (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B)
        = (lam j / 2) • interior B := by
      rw [smul_smul]
      congr 1
      field_simp
    have hd : DiscreteTopology (Λ j) := hΛdisc j
    have hsepA : ∀ x ∈ (lam (j - 1) / 2) • interior B, ∀ y ∈ (lam (j - 1) / 2) • interior B,
        x - y ∈ L → x - y ∈ Λ j :=
      hsep j (lam (j - 1) / 2) (by positivity) (by linarith)
    have hsepB : ∀ x ∈ (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B),
        ∀ y ∈ (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B),
        x - y ∈ L → x - y ∈ Λ j := by
      rw [hsA]
      exact hsep j (lam j / 2) (by positivity) (by linarith)
    have hkey := pow_mul_measure_inter_add_le μ (hΛle j) hFLfd hFLm hFLfin
      (hAm (lam (j - 1) / 2)) (hCc.smul _) hs1 hsepA hsepB
    rw [hsA] at hkey
    rw [hM (j - 1), hM j]
    refine le_trans (mul_le_mul_left ?_ _) hkey
    have hrk := hΛrank j
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hs1 (by omega))
  -- the chain, carrying `λ 0 ⋯ λ j * λ j ^ (n - 1 - j)` up the minima
  have hchain : ∀ j, j < finrank ℝ E →
      ENNReal.ofReal ((∏ i ∈ Finset.range (j + 1), lam i) * lam j ^ (finrank ℝ E - 1 - j)) *
          μ (interior B) ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * M j := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : 0 < lam 0 := hpos 0 hnpos
      have hlhs : lam 0 * lam 0 ^ (finrank ℝ E - 1 - 0)
          = 2 ^ finrank ℝ E * (lam 0 / 2) ^ finrank ℝ E := by
        rw [Nat.sub_zero, ← pow_succ', show finrank ℝ E - 1 + 1 = finrank ℝ E from by omega,
          div_pow]
        field_simp
      rw [hbase, Finset.prod_range_one, hlhs, ENNReal.ofReal_mul (by positivity), mul_assoc]
    | succ k ih =>
      intro hk
      have hkn : k < finrank ℝ E := by omega
      have hkpos : 0 < lam k := hpos k hkn
      have hk1pos : 0 < lam (k + 1) := hpos (k + 1) hk
      have hprodnn : (0:ℝ) ≤ ∏ i ∈ Finset.range (k + 1), lam i :=
        Finset.prod_nonneg fun i hi ↦ (hpos i (by have := Finset.mem_range.1 hi; omega)).le
      have e2 : finrank ℝ E - 1 - (k + 1) + 1 = finrank ℝ E - (k + 1) := by omega
      have hL2 : (∏ i ∈ Finset.range (k + 1 + 1), lam i) *
            lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))
          = (∏ i ∈ Finset.range (k + 1), lam i) * lam (k + 1) ^ (finrank ℝ E - (k + 1)) := by
        rw [Finset.prod_range_succ, mul_assoc, ← pow_succ', e2]
      have hR2 : ((∏ i ∈ Finset.range (k + 1), lam i) * lam k ^ (finrank ℝ E - 1 - k)) *
            (lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))
          = (∏ i ∈ Finset.range (k + 1), lam i) * lam (k + 1) ^ (finrank ℝ E - (k + 1)) := by
        rw [show finrank ℝ E - 1 - k = finrank ℝ E - (k + 1) from by omega, div_pow]
        field_simp
      have hQ : (∏ i ∈ Finset.range (k + 1 + 1), lam i) *
            lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))
          = ((∏ i ∈ Finset.range (k + 1), lam i) * lam k ^ (finrank ℝ E - 1 - k)) *
            (lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1)) := hL2.trans hR2.symm
      have hstep' : ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) * M k
          ≤ M (k + 1) := by simpa using hstep (k + 1) (by omega) hk
      calc ENNReal.ofReal ((∏ i ∈ Finset.range (k + 1 + 1), lam i) *
              lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))) * μ (interior B)
          = ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) *
              (ENNReal.ofReal ((∏ i ∈ Finset.range (k + 1), lam i) *
                lam k ^ (finrank ℝ E - 1 - k)) * μ (interior B)) := by
            rw [hQ, ENNReal.ofReal_mul (by positivity)]
            ring
        _ ≤ ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) *
              (ENNReal.ofReal (2 ^ finrank ℝ E) * M k) := mul_le_mul_right (ih hkn) _
        _ = ENNReal.ofReal (2 ^ finrank ℝ E) *
              (ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) * M k) := by ring
        _ ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * M (k + 1) := mul_le_mul_right hstep' _
  -- reading the chain off at the last minimum, against the covolume
  have hfin := hchain (finrank ℝ E - 1) (by omega)
  rw [show finrank ℝ E - 1 + 1 = finrank ℝ E from by omega, Nat.sub_self, pow_zero, mul_one] at hfin
  have hMle : M (finrank ℝ E - 1) ≤ μ FL := by
    rw [hM]
    exact measure_mono Set.inter_subset_left
  have hprodnn : (0:ℝ) ≤ ∏ i ∈ Finset.range (finrank ℝ E), lam i :=
    Finset.prod_nonneg fun i hi ↦ (hpos i (Finset.mem_range.1 hi)).le
  have hle2 : ENNReal.ofReal (∏ i ∈ Finset.range (finrank ℝ E), lam i) * μ B
      ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * μ FL := by
    rw [← hvol]
    exact le_trans hfin (mul_le_mul_right hMle _)
  have hBfin : μ B ≠ ⊤ := hB₃.measure_lt_top.ne
  have hcalc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFLfin) hle2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hprodnn,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2 ^ finrank ℝ E), hFLcov] at hcalc
  exact hcalc

end ZLattice









end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/CauchyBinet.lean
section




section

namespace exteriorPower

open Matrix Module



section Dual

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]


theorem _root_.Pi.basisFun_toDual_apply (x y : ι → R) :
    (Pi.basisFun R ι).toDual x y = x ⬝ᵥ y := by
  conv_lhs => rw [← (Pi.basisFun R ι).sum_repr y]
  rw [map_sum]
  simp only [map_smul, Basis.toDual_apply_left, Pi.basisFun_repr, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end Dual

section Basis

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] [LinearOrder ι]


private lemma pairingDual_map_toDual_basis (k : ℕ) (s : Set.powersetCard ι k)
    (y : ⋀[R]^k (ι → R)) :
    pairingDual R (ι → R) k
        (map k (Pi.basisFun R ι).toDual ((Pi.basisFun R ι).exteriorPower k s)) y
      = ((Pi.basisFun R ι).exteriorPower k).repr y s := by
  rw [basis_apply, map_apply_ιMulti_family,
    show (Pi.basisFun R ι).toDual ∘ (Pi.basisFun R ι) = (Pi.basisFun R ι).coord from
      _root_.funext fun i ↦ Basis.coe_toDual_self _ i, basis_repr_apply]
  rfl

end Basis

section CauchyBinet

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}


private lemma pairingDual_map_toDual (k : ℕ) (x y : ⋀[R]^k (ι → R)) :
    pairingDual R (ι → R) k (map k (Pi.basisFun R ι).toDual x) y
      = ∑ s : Set.powersetCard ι k, ((Pi.basisFun R ι).exteriorPower k).repr x s *
          ((Pi.basisFun R ι).exteriorPower k).repr y s := by
  conv_lhs => rw [← ((Pi.basisFun R ι).exteriorPower k).sum_repr x]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, pairingDual_map_toDual_basis, smul_eq_mul]


theorem sum_plucker_mul_plucker (k : ℕ) (v w : Fin k → (ι → R)) :
    ∑ s : Set.powersetCard ι k, plucker k v s * plucker k w s
      = (Matrix.of fun i j ↦ v i ⬝ᵥ w j).det := by
  have h := pairingDual_map_toDual k (ιMulti R k v) (ιMulti R k w)
  rw [map_apply_ιMulti, pairingDual_ιMulti_ιMulti] at h
  simp only [plucker, Basis.equivFun_apply]
  rw [← h]
  simp only [Function.comp_apply, Pi.basisFun_toDual_apply]
  rw [← Matrix.det_transpose (Matrix.of fun i j ↦ v i ⬝ᵥ w j)]
  rfl



end CauchyBinet

end exteriorPower

namespace Matrix

open _root_.Module exteriorPower























































end Matrix

namespace NumberField.InfinitePlace

open Matrix exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}



end NumberField.InfinitePlace













end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/NormProd.lean
section




section

open _root_.Module Matrix


theorem Algebra.norm_prod {R : Type*} [CommRing R] {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Free R A] [Module.Finite R A] [Module.Free R B]
    [Module.Finite R B] (x : A × B) :
    Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 := by
  have h : (LinearMap.mul R (A × B)) x
      = LinearMap.prodMap (LinearMap.mul R A x.1) (LinearMap.mul R B x.2) :=
    LinearMap.ext fun _ ↦ rfl
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply, show
    (Algebra.lmul R (A × B)) x = (LinearMap.mul R (A × B)) x from rfl, h, LinearMap.det_prodMap]
  rfl


theorem Algebra.norm_pi {R : Type*} [CommRing R] {η : Type*} [Fintype η]
    {A : Type*} [CommRing A] [Algebra R A] [Module.Free R A] [Module.Finite R A]
    (x : η → A) : Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  classical
  set b := Module.Free.chooseBasis R A with hb
  set B := Pi.basis (fun _ : η ↦ b) with hB
  set e : ((_ : η) × Module.Free.ChooseBasisIndex R A) ≃
      (Module.Free.ChooseBasisIndex R A × η) :=
    (Equiv.sigmaEquivProd η _).trans (Equiv.prodComm η _) with he
  have key : Algebra.leftMulMatrix B x
      = (Matrix.blockDiagonal (fun i ↦ Algebra.leftMulMatrix b (x i))).submatrix e e := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [Algebra.leftMulMatrix_apply, Algebra.toMatrix_lmul' B x]
    simp only [Matrix.submatrix_apply, he, Equiv.trans_apply, Equiv.sigmaEquivProd_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
    rw [hB, Pi.basis_apply, Pi.basis_repr]
    by_cases h : i = j
    · subst h
      simp only [Pi.mul_apply, Pi.single_eq_same, Algebra.leftMulMatrix_apply,
        Algebra.toMatrix_lmul', ite_true]
    · simp [h]
  rw [Algebra.norm_eq_matrix_det B, key, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  exact Finset.prod_congr rfl fun i _ ↦ (Algebra.norm_eq_matrix_det b (x i)).symm

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/MixedLattice.lean
section




section

noncomputable section

namespace NumberField.mixedEmbedding

open _root_.Module MeasureTheory Matrix NumberField.InfinitePlace
open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K]



variable {K}







variable (K)

open scoped Classical in

abbrev mixedPi (ι : Type*) := PiLp 2 (fun _ : ι ↦ euclidean.mixedSpace K)



open scoped Classical in

instance instBorelSpaceMixedPi (ι : Type*) [Finite ι] : BorelSpace (mixedPi K ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  infer_instance

open scoped Classical in

instance instFiniteDimensionalMixedPi (ι : Type*) [Finite ι] :
    FiniteDimensional ℝ (mixedPi K ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  infer_instance

variable {K}





















section Archimedean

open exteriorPower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

open scoped Classical in

theorem norm_mixedSpace (z : mixedSpace K) :
    Algebra.norm ℝ z = (∏ w, z.1 w) * ∏ w, Complex.normSq (z.2 w) := by
  rw [Algebra.norm_prod, Algebra.norm_pi, Algebra.norm_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    have h := Algebra.norm_algebraMap (R := ℝ) (S := ℝ) (z.1 w)
    rwa [Module.finrank_self, pow_one, Algebra.algebraMap_self_apply] at h
  · exact Finset.prod_congr rfl fun w _ ↦ Algebra.norm_complex_apply _



end Archimedean

end NumberField.mixedEmbedding

end

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/PseudoBasis.lean
section




section

open FractionalIdeal Module
open scoped nonZeroDivisors

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] {ι : Type*}


theorem FractionalIdeal.exists_dual_finset (I : FractionalIdeal A⁰ K) (hI : I ≠ 0) :
    ∃ (s : Finset K) (a b : K → K), (∀ x ∈ s, a x ∈ I) ∧ (∀ x ∈ s, b x ∈ I⁻¹) ∧
      ∑ x ∈ s, a x * b x = 1 := by
  classical
  have h1 : (1 : K) ∈ (I * I⁻¹ : FractionalIdeal A⁰ K) := by
    rw [mul_inv_cancel₀ hI]
    exact (FractionalIdeal.mem_one_iff _).2 ⟨1, by simp⟩
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul,
    Submodule.mul_eq_span_mul_set, Submodule.mem_span_set] at h1
  obtain ⟨c, hc, hsum⟩ := h1
  have hmem : ∀ x ∈ c.support, ∃ p q : K, p ∈ I ∧ q ∈ I⁻¹ ∧ p * q = x := by
    intro x hx
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_mul.1 (hc hx)
    exact ⟨p, q, hp, hq, hpq⟩
  choose! p q hp hq hpq using hmem
  refine ⟨c.support, fun x ↦ c x • p x, q, fun x hx ↦ ?_, fun x hx ↦ hq x hx, ?_⟩
  · exact (I : Submodule A K).smul_mem _ (hp x hx)
  · rw [← hsum, Finsupp.sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [smul_mul_assoc, hpq x hx]


private theorem exists_split (M : Submodule A (ι → K)) (hM : M.FG)
    (f : (ι → K) →ₗ[K] K) (hf : ∃ m ∈ M, f m ≠ 0) :
    ∃ (y : ι → K) (𝔞 : FractionalIdeal A⁰ K), 𝔞 ≠ 0 ∧ f y = 1 ∧
      (∀ c ∈ 𝔞, c • y ∈ M) ∧ (∀ x ∈ M, f x ∈ 𝔞) := by
  classical
  set I₀ : Submodule A K := Submodule.map (f.restrictScalars A) M with hI₀
  have hI₀fg : I₀.FG := hM.map _
  set 𝔞 : FractionalIdeal A⁰ K := ⟨I₀, isFractional_of_fg hI₀fg⟩ with h𝔞
  have hmem𝔞 : ∀ z : K, z ∈ 𝔞 ↔ z ∈ I₀ := fun _ ↦ Iff.rfl
  have h𝔞ne : 𝔞 ≠ 0 := by
    obtain ⟨m, hm, hfm⟩ := hf
    intro h
    apply hfm
    have : f m ∈ 𝔞 := (hmem𝔞 _).2 ⟨m, hm, rfl⟩
    rw [h] at this
    simpa using this
  obtain ⟨s, a, b, ha, hb, hab⟩ := FractionalIdeal.exists_dual_finset 𝔞 h𝔞ne
  have hpre : ∀ x ∈ s, ∃ m ∈ M, f m = a x := fun x hx ↦ ha x hx
  choose! m hmM hfm using hpre
  refine ⟨∑ x ∈ s, b x • m x, 𝔞, h𝔞ne, ?_, ?_, fun x hx ↦ (hmem𝔞 _).2 ⟨x, hx, rfl⟩⟩
  · rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [← hab]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hfm x hx, mul_comm]
  · intro c hc
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun x hx ↦ ?_
    have hone : c * b x ∈ (1 : FractionalIdeal A⁰ K) := by
      rw [← mul_inv_cancel₀ h𝔞ne]
      exact FractionalIdeal.mul_mem_mul hc (hb x hx)
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1 hone
    rw [smul_smul, ← hr, algebraMap_smul]
    exact Submodule.smul_mem _ _ (hmM x hx)

omit [IsDedekindDomain A] in

theorem Submodule.exists_smul_mem_of_mem_span (M : Submodule A (ι → K)) {v : ι → K}
    (hv : v ∈ Submodule.span K (M : Set (ι → K))) : ∃ d : A⁰, (d : A) • v ∈ M := by
  classical
  set S : Submodule K (ι → K) :=
    { carrier := {w | ∃ d : A⁰, (d : A) • w ∈ M}
      add_mem' := by
        rintro x y ⟨d, hd⟩ ⟨e, he⟩
        refine ⟨d * e, ?_⟩
        have : ((d * e : A⁰) : A) • (x + y)
            = (e : A) • ((d : A) • x) + (d : A) • ((e : A) • y) := by
          simp [smul_add, smul_smul, mul_comm]
        rw [this]
        exact M.add_mem (M.smul_mem _ hd) (M.smul_mem _ he)
      zero_mem' := ⟨1, by simp⟩
      smul_mem' := by
        rintro c x ⟨d, hd⟩
        obtain ⟨⟨r, q⟩, hrq⟩ := IsLocalization.surj (M := A⁰) (S := K) c
        refine ⟨q * d, ?_⟩
        have hc : c * (algebraMap A K (q : A)) = algebraMap A K r := hrq
        have : ((q * d : A⁰) : A) • (c • x) = r • ((d : A) • x) := by
          funext l
          rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
          simp only [Submonoid.coe_mul, smul_eq_mul, Algebra.smul_def, map_mul]
          rw [← hc]; ring
        rw [this]
        exact M.smul_mem _ hd } with hS
  have hMS : (M : Set (ι → K)) ⊆ (S : Set (ι → K)) := fun x hx ↦ ⟨1, by simpa using hx⟩
  exact (Submodule.span_le.2 hMS) hv


theorem Submodule.exists_pseudoBasis [Finite ι] : ∀ (k : ℕ) (M : Submodule A (ι → K)), M.FG →
    finrank K (Submodule.span K (M : Set (ι → K))) = k →
    ∃ (y : Fin k → (ι → K)) (𝔞 : Fin k → FractionalIdeal A⁰ K),
      LinearIndependent K y ∧ (∀ i, 𝔞 i ≠ 0) ∧
      (∀ x, x ∈ M ↔ ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro k
  induction k with
  | zero =>
    intro M hM hk
    have hbot : Submodule.span K (M : Set (ι → K)) = ⊥ := Submodule.finrank_eq_zero.1 hk
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, linearIndependent_empty_type,
      fun i ↦ i.elim0, fun x ↦ ?_⟩
    constructor
    · intro hx
      refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
      have hx' : x ∈ Submodule.span K (M : Set (ι → K)) := Submodule.subset_span hx
      rw [hbot, Submodule.mem_bot] at hx'
      simp [hx']
    · rintro ⟨c, -, rfl⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact M.zero_mem
  | succ k ih =>
    intro M hM hk
    -- a nonzero element of M
    have hne : ∃ m ∈ M, m ≠ 0 := by
      by_contra h
      push Not at h
      have : Submodule.span K (M : Set (ι → K)) = ⊥ := Submodule.span_eq_bot.2 (fun x hx ↦ h x hx)
      rw [this] at hk
      simp at hk
    obtain ⟨m, hmM, hm0⟩ := hne
    obtain ⟨l, hl⟩ : ∃ l, m l ≠ 0 := by
      by_contra h
      push Not at h
      exact hm0 (funext h)
    set f : (ι → K) →ₗ[K] K := LinearMap.proj l with hf
    obtain ⟨y₀, 𝔞₀, h𝔞₀, hfy₀, hsmul, hfM⟩ := exists_split M hM f ⟨m, hmM, hl⟩
    set M' : Submodule A (ι → K) := M ⊓ (LinearMap.ker f).restrictScalars A with hM'
    have hM'le : M' ≤ M := inf_le_left
    have hM'fg : M'.FG := by
      have hN : IsNoetherian A ↥M := isNoetherian_of_fg_of_noetherian M hM
      have h1 : (M'.comap M.subtype).FG := IsNoetherian.noetherian _
      have h2 : M' = Submodule.map M.subtype (M'.comap M.subtype) :=
        (Submodule.map_comap_eq_self (by simpa using hM'le)).symm
      rw [h2]
      exact h1.map _
    have hspanM' : Submodule.span K (M' : Set (ι → K))
        = Submodule.span K (M : Set (ι → K)) ⊓ LinearMap.ker f := by
      refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro x ⟨hxM, hxk⟩
        exact ⟨Submodule.subset_span hxM, hxk⟩
      · rintro v ⟨hv1, hv2⟩
        obtain ⟨d, hd⟩ := M.exists_smul_mem_of_mem_span hv1
        have hdK : (algebraMap A K (d : A)) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
        have hfv : f v = 0 := hv2
        have hdM' : ((d : A) • v) ∈ M' := by
          refine Submodule.mem_inf.2 ⟨hd, ?_⟩
          rw [Submodule.restrictScalars_mem, LinearMap.mem_ker,
            ← algebraMap_smul (R := A) K (d : A) v, map_smul, hfv, smul_zero]
        have hvv : v = (algebraMap A K (d : A))⁻¹ • ((d : A) • v) := by
          rw [← algebraMap_smul (R := A) K (d : A) v, inv_smul_smul₀ hdK]
        rw [hvv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hdM')
    have hrank' : finrank K (Submodule.span K (M' : Set (ι → K))) = k := by
      set W := Submodule.span K (M : Set (ι → K)) with hW
      set g : W →ₗ[K] K := f.domRestrict W with hg
      have hsurj : LinearMap.range g = ⊤ := by
        refine LinearMap.range_eq_top.2 ?_
        intro z
        refine ⟨(z / f m) • ⟨m, Submodule.subset_span hmM⟩, ?_⟩
        simp only [hg, LinearMap.domRestrict_apply, map_smul]
        have hfm : f m ≠ 0 := hl
        rw [smul_eq_mul, div_mul_cancel₀ _ hfm]
      have h1 := LinearMap.finrank_range_add_finrank_ker g
      rw [hsurj, finrank_top, Module.finrank_self] at h1
      have h2 : finrank K ↥(LinearMap.ker g) = k := by omega
      have hkerg : LinearMap.ker g = Submodule.comap W.subtype (LinearMap.ker f) := rfl
      have h3 : Submodule.map W.subtype (LinearMap.ker g) = W ⊓ LinearMap.ker f := by
        rw [hkerg]; exact Submodule.map_comap_subtype W (LinearMap.ker f)
      have h4 : finrank K ↥(Submodule.map W.subtype (LinearMap.ker g))
          = finrank K ↥(LinearMap.ker g) :=
        (Submodule.equivMapOfInjective W.subtype W.injective_subtype
          (LinearMap.ker g)).finrank_eq.symm
      rw [hspanM', ← h3, h4, h2]
    obtain ⟨y', 𝔞', hli', h𝔞', hchar'⟩ := ih M' hM'fg hrank'
    have hy'ker : ∀ i, f (y' i) = 0 := by
      intro i
      obtain ⟨a, ha, ha0⟩ : ∃ a ∈ 𝔞' i, a ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h𝔞' i (FractionalIdeal.eq_zero_iff.2 hcon)
      have hmem : a • y' i ∈ M' := by
        refine (hchar' _).2 ⟨Pi.single i a, fun j ↦ ?_, ?_⟩
        · rcases eq_or_ne j i with rfl | hj
          · simpa using ha
          · simp [hj, (𝔞' j).zero_mem]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [hj]
          · simp
      have : f (a • y' i) = 0 := hmem.2
      rw [map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left ha0
    have hy₀notin : y₀ ∉ Submodule.span K (Set.range y') := by
      intro hcon
      have hle : Submodule.span K (Set.range y') ≤ LinearMap.ker f :=
        Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hy'ker i)
      have : f y₀ = 0 := hle hcon
      rw [hfy₀] at this
      exact one_ne_zero this
    refine ⟨Fin.cons y₀ y', Fin.cons 𝔞₀ 𝔞', linearIndependent_finCons.2 ⟨hli', hy₀notin⟩,
      fun i ↦ Fin.cases h𝔞₀ h𝔞' i, fun x ↦ ?_⟩
    constructor
    · intro hx
      have hc₀ : f x ∈ 𝔞₀ := hfM x hx
      have hrest : x - (f x) • y₀ ∈ M' := by
        refine Submodule.mem_inf.2 ⟨M.sub_mem hx (hsmul _ hc₀), ?_⟩
        rw [Submodule.restrictScalars_mem, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
          hfy₀, mul_one, sub_self]
      obtain ⟨c', hc', heq⟩ := (hchar' _).1 hrest
      refine ⟨Fin.cons (f x) c', fun i ↦ Fin.cases hc₀ hc' i, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← heq]
      abel
    · rintro ⟨c, hc, rfl⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine M.add_mem (hsmul _ (by simpa using hc 0)) (hM'le ((hchar' _).2 ⟨fun i ↦ c i.succ,
        fun i ↦ by simpa using hc i.succ, rfl⟩))







end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/FinitePlaceIdeal.lean
section




section

open Ideal IsDedekindDomain

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K] {σ : Type*} [Finite σ]

private theorem one_lt_absNorm_real (v : FinitePlace K) :
    (1 : ℝ) < (absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem apply_eq_inv_pow (v : FinitePlace K) {x : 𝓞 K} (hx : x ≠ 0) :
    v (x : K) = (((absNorm v.maximalIdeal.asIdeal : ℝ))
      ^ (multiplicity v.maximalIdeal.asIdeal (span {x})))⁻¹ :=
  eq_inv_of_mul_eq_one_left (FinitePlace.apply_mul_absNorm_pow_eq_one v hx)


theorem apply_le_one (v : FinitePlace K) (z : 𝓞 K) : v ((z : K)) ≤ 1 := by
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · rw [apply_eq_inv_pow v h,
      inv_le_one₀ (pow_pos (lt_trans zero_lt_one (one_lt_absNorm_real v)) _)]
    exact one_le_pow₀ (one_lt_absNorm_real v).le

omit [Finite σ] in
private theorem mem_pow_of_le (v : FinitePlace K) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : v ((x : K)) ≤ v ((y : K))) :
    x ∈ v.maximalIdeal.asIdeal ^ (multiplicity v.maximalIdeal.asIdeal (span {y})) := by
  set 𝔭 := v.maximalIdeal.asIdeal
  set n := multiplicity 𝔭 (span {y})
  set m := multiplicity 𝔭 (span {x})
  have hN := one_lt_absNorm_real v
  rw [apply_eq_inv_pow v hx, apply_eq_inv_pow v hy] at h
  have hnm : n ≤ m := by
    have h2 : ((absNorm 𝔭 : ℝ)) ^ n ≤ ((absNorm 𝔭 : ℝ)) ^ m := by
      have hp : (0 : ℝ) < ((absNorm 𝔭 : ℝ)) ^ n := by positivity
      have hq : (0 : ℝ) < ((absNorm 𝔭 : ℝ)) ^ m := by positivity
      rwa [inv_le_inv₀ hq hp] at h
    exact (pow_le_pow_iff_right₀ hN).1 h2
  have hdvd : 𝔭 ^ n ∣ span {x} := dvd_trans (pow_dvd_pow _ hnm) (pow_multiplicity_dvd _ _)
  exact (Ideal.span_singleton_le_iff_mem _).1 (Ideal.dvd_iff_le.1 hdvd)

omit [Finite σ] in

private theorem multiplicity_span_range (v : FinitePlace K) {x : σ → 𝓞 K} {i₀ : σ}
    (hi₀ : x i₀ ≠ 0) (hmax : ∀ i, v ((x i : K)) ≤ v ((x i₀ : K))) :
    multiplicity v.maximalIdeal.asIdeal (span (Set.range x))
      = multiplicity v.maximalIdeal.asIdeal (span {x i₀}) := by
  set 𝔭 := v.maximalIdeal.asIdeal with h𝔭
  have hprime : Prime 𝔭 := v.maximalIdeal.prime
  have hI0 : span (Set.range x) ≠ (⊥ : Ideal (𝓞 K)) := fun h ↦
    hi₀ (by simpa using (Ideal.span_eq_bot.1 h) (x i₀) ⟨i₀, rfl⟩)
  have hs0 : span {x i₀} ≠ (⊥ : Ideal (𝓞 K)) := by
    simpa using mt Ideal.span_singleton_eq_bot.mp hi₀
  have hfI : FiniteMultiplicity 𝔭 (span (Set.range x)) :=
    FiniteMultiplicity.of_prime_left hprime hI0
  have hf0 : FiniteMultiplicity 𝔭 (span {x i₀}) := FiniteMultiplicity.of_prime_left hprime hs0
  refine le_antisymm (hf0.pow_dvd_iff_le_multiplicity.1 ?_) (hfI.pow_dvd_iff_le_multiplicity.1 ?_)
  · exact dvd_trans (pow_multiplicity_dvd _ _) (Ideal.dvd_iff_le.2
      (Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.subset_span ⟨i₀, rfl⟩))))
  · refine Ideal.dvd_iff_le.2 (Ideal.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · exact mem_pow_of_le v h hi₀ (hmax i)

private theorem iSup_mul_absNorm_pow_eq_one (v : FinitePlace K) {x : σ → 𝓞 K}
    (hx : ∃ i, x i ≠ 0) :
    (⨆ i, v ((x i : K))) * ((absNorm v.maximalIdeal.asIdeal : ℝ)
      ^ (multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))) = 1 := by
  have : Nonempty σ := ⟨hx.choose⟩
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i ↦ v ((x i : K)))
  have hi₀ : x i₀ ≠ 0 := by
    obtain ⟨j, hj⟩ := hx
    intro h
    have hle : v ((x j : K)) ≤ v ((x i₀ : K)) := hmax j
    rw [h] at hle
    have hpos : 0 < v ((x j : K)) := FinitePlace.pos_iff.2 (by simpa using hj)
    simp only [map_zero] at hle
    linarith
  have hsup : (⨆ i, v ((x i : K))) = v ((x i₀ : K)) :=
    le_antisymm (ciSup_le hmax)
      (le_ciSup (f := fun i ↦ v ((x i : K))) (Finite.bddAbove_range _) i₀)
  rw [hsup, multiplicity_span_range v hi₀ hmax]
  exact FinitePlace.apply_mul_absNorm_pow_eq_one v hi₀


theorem finprod_iSup_eq_inv_absNorm {x : σ → 𝓞 K} (hx : ∃ i, x i ≠ 0) :
    ∏ᶠ v : FinitePlace K, (⨆ i, v ((x i : K))) = ((absNorm (span (Set.range x)) : ℝ))⁻¹ := by
  have : Nonempty σ := ⟨hx.choose⟩
  obtain ⟨i₁, hi₁⟩ := hx
  have hI : span (Set.range x) ≠ (⊥ : Ideal (𝓞 K)) := fun h ↦
    hi₁ (by simpa using (Ideal.span_eq_bot.1 h) (x i₁) ⟨i₁, rfl⟩)
  have h1 : (Function.mulSupport fun v : FinitePlace K ↦ ⨆ i, v ((x i : K))).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport_int hi₁) ?_
    intro v hv
    simp only [Function.mem_mulSupport] at hv ⊢
    intro hcon
    exact hv (le_antisymm (ciSup_le fun i ↦ apply_le_one v (x i))
      (hcon ▸ le_ciSup (f := fun i ↦ v ((x i : K))) (Finite.bddAbove_range _) i₁))
  have h2 : (Function.mulSupport fun v : FinitePlace K ↦
      ((absNorm v.maximalIdeal.asIdeal : ℝ) ^
        multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))).Finite :=
    FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity hI (fun J ↦ ((absNorm J : ℝ)))
  refine eq_inv_of_mul_eq_one_left ?_
  have habs : ((absNorm (span (Set.range x)) : ℕ) : ℝ) = ∏ᶠ v : FinitePlace K,
      ((absNorm v.maximalIdeal.asIdeal : ℝ) ^
        multiplicity v.maximalIdeal.asIdeal (span (Set.range x))) := by
    have key := ((Nat.castRingHom ℝ).toMonoidHom.comp
        absNorm.toMonoidHom).map_finprod_of_preimage_one (by simp)
      (fun v : FinitePlace K ↦
        v.maximalIdeal.asIdeal ^ multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))
    rw [FinitePlace.finprod_finitePlace_pow_multiplicity hI] at key
    simpa using key
  rw [habs, ← finprod_mul_distrib h1 h2]
  exact finprod_eq_one_of_forall_eq_one fun v ↦ iSup_mul_absNorm_pow_eq_one v ⟨i₁, hi₁⟩

end NumberField.FinitePlace

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/SAdicHeight.lean
section




section

open Height IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]




theorem FinitePlace.hasFiniteMulSupport_iSup {x : ι → K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ i, v (x i) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  refine Set.Finite.subset (Set.Finite.biUnion (s := {i | x i ≠ 0}) (Set.toFinite _)
    (fun i hi ↦ FinitePlace.hasFiniteMulSupport (K := K) hi)) ?_
  intro v hv
  by_contra hcon
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hcon
  refine hv (le_antisymm (Real.iSup_le (fun i ↦ ?_) zero_le_one) ?_)
  · rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · exact le_of_eq (hcon i h)
  · exact Finite.le_ciSup_of_le i₀ (le_of_eq (hcon i₀ hi₀).symm)

variable (S : Finset (HeightOneSpectrum (𝓞 K)))









































end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/FinitePlaceValues.lean
section




section

open Filter IsDedekindDomain

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K]


theorem apply_eq_mk_maximalIdeal (v : FinitePlace K) (x : K) :
    v x = FinitePlace.mk v.maximalIdeal x := by
  rw [FinitePlace.mk_maximalIdeal]


theorem exists_eq_of_forall_apply_le_one {x : K} (hx : ∀ v : FinitePlace K, v x ≤ 1) :
    ∃ z : 𝓞 K, (z : K) = x := by
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    fun P ↦ (FinitePlace.mk_le_one_iff P x).1 (hx _)
  exact ⟨z, hz⟩

private theorem exists_pow_le {t : K} {T : Finset (FinitePlace K)} (ht : ∀ v ∈ T, v t < 1)
    {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) : ∃ m : ℕ, ∀ v ∈ T, v (t ^ m) ≤ ε v := by
  have h : ∀ v ∈ T, ∀ᶠ m : ℕ in atTop, v (t ^ m) ≤ ε v := by
    intro v hv
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v t) (ht v hv)
    filter_upwards [this.eventually (ge_mem_nhds (hε v hv))] with m hm
    rwa [map_pow]
  exact ((eventually_all_finset T).2 h).exists


theorem exists_apply_eq_one_forall_apply_lt_one (v₀ : FinitePlace K) (T : Finset (FinitePlace K))
    (hv₀ : v₀ ∉ T) : ∃ t : 𝓞 K, v₀ (t : K) = 1 ∧ ∀ v ∈ T, v (t : K) < 1 := by
  have hp : ∀ v : FinitePlace K, ∃ p : 𝓞 K, v ≠ v₀ →
      p ∈ v.maximalIdeal.asIdeal ∧ p ∉ v₀.maximalIdeal.asIdeal := by
    intro v
    by_cases hv : v = v₀
    · exact ⟨0, fun h ↦ (h hv).elim⟩
    have hle : ¬ v.maximalIdeal.asIdeal ≤ v₀.maximalIdeal.asIdeal := by
      intro hle
      have := v.maximalIdeal.isMaximal.eq_of_le v₀.maximalIdeal.isPrime.ne_top hle
      exact hv (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext this))
    obtain ⟨p, hp, hp'⟩ := SetLike.not_le_iff_exists.1 hle
    exact ⟨p, fun _ ↦ ⟨hp, hp'⟩⟩
  choose p hp using hp
  have hne : ∀ v ∈ T, v ≠ v₀ := fun v hv h ↦ hv₀ (h ▸ hv)
  refine ⟨∏ v ∈ T, p v, ?_, fun v hv ↦ ?_⟩
  · rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_eq_one_iff_notMem]
    have := v₀.maximalIdeal.isPrime
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨v, hv, hmem⟩
    exact (hp v (hne v hv)).2 hmem
  · rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_lt_one_iff_mem]
    have := v.maximalIdeal.isPrime
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨v, hv, (hp v (hne v hv)).1⟩


theorem exists_apply_eq_one_forall_apply_le (v₀ : FinitePlace K) (T : Finset (FinitePlace K))
    (hv₀ : v₀ ∉ T) {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) :
    ∃ s : 𝓞 K, v₀ (s : K) = 1 ∧ ∀ v ∈ T, v (s : K) ≤ ε v := by
  obtain ⟨t, ht₀, ht⟩ := exists_apply_eq_one_forall_apply_lt_one v₀ T hv₀
  obtain ⟨m, hm⟩ := exists_pow_le ht hε
  exact ⟨t ^ m, by push_cast; rw [map_pow, ht₀, one_pow],
    fun v hv ↦ by push_cast; exact hm v hv⟩


theorem exists_ne_zero_forall_apply_le (T : Finset (FinitePlace K)) {ε : FinitePlace K → ℝ}
    (hε : ∀ v ∈ T, 0 < ε v) : ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ v ∈ T, v (d : K) ≤ ε v := by
  have hp : ∀ v : FinitePlace K, ∃ p : 𝓞 K, p ∈ v.maximalIdeal.asIdeal ∧ p ≠ 0 :=
    fun v ↦ Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  choose p hp hp0 using hp
  have ht : ∀ v ∈ T, v ((∏ w ∈ T, p w : 𝓞 K) : K) < 1 := by
    intro v hv
    rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_lt_one_iff_mem]
    have := v.maximalIdeal.isPrime
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨v, hv, hp v⟩
  obtain ⟨m, hm⟩ := exists_pow_le ht hε
  refine ⟨(∏ w ∈ T, p w) ^ m, pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun w _ ↦ hp0 w),
    fun v hv ↦ ?_⟩
  have := hm v hv
  push_cast at this ⊢
  exact this



theorem apply_sum_le_of_forall_le (v : FinitePlace K) {α : Type*} {s : Finset α} {f : α → K} {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ a ∈ s, v (f a) ≤ R) : v (∑ a ∈ s, f a) ≤ R :=
  Finset.sum_induction f (fun y ↦ v y ≤ R) (fun a b ha hb ↦ (v.add_le a b).trans (max_le ha hb))
    (by simpa using hR) h


theorem apply_le_iSup_of_mem_span (v : FinitePlace K) {m : ℕ} (g : Fin m → 𝓞 K) {t : 𝓞 K}
    (ht : t ∈ Ideal.span (Set.range g)) : v (t : K) ≤ ⨆ k, v (g k : K) := by
  obtain ⟨r, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 ht
  have hbdd : BddAbove (Set.range fun k ↦ v (g k : K)) := Set.finite_range _ |>.bddAbove
  have h0 : 0 ≤ ⨆ k, v (g k : K) := Real.iSup_nonneg fun k ↦ apply_nonneg _ _
  push_cast
  refine apply_sum_le_of_forall_le v h0 fun k _ ↦ ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg _ _) (apply_le_one v (r k))).trans
    (le_ciSup hbdd k)


theorem one_lt_absNorm (v : FinitePlace K) :
    (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal


theorem exists_apply_eq_zpow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k := by
  rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def,
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hx)]
  exact ⟨_, by push_cast; rfl⟩


theorem zpow_mem_range (v : FinitePlace K) (k : ℤ) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k ∈ Set.range v := by
  obtain ⟨π, hπ⟩ := v.maximalIdeal.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  have hv : v π = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-1 : ℤ) := by
    rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_apply, FinitePlace.norm_embedding,
      HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hπ0)]
    have key : ∀ (y : WithZero (Multiplicative ℤ)) (hy : y ≠ 0), y = WithZero.exp (-1 : ℤ) →
        Multiplicative.toAdd (WithZero.unzero hy) = -1 := by
      rintro y hy rfl
      rfl
    rw [key _ _ hπ]
    push_cast
    rfl
  refine ⟨π ^ (-k), ?_⟩
  rw [map_zpow₀, hv, ← zpow_mul]
  simp


noncomputable def floorValue (v : FinitePlace K) (r : ℝ) : ℝ :=
  (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
    ⌊Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r⌋


theorem floorValue_pos (v : FinitePlace K) (r : ℝ) : 0 < v.floorValue r :=
  zpow_pos (zero_lt_one.trans v.one_lt_absNorm) _


theorem floorValue_le (v : FinitePlace K) {r : ℝ} (hr : 0 < r) : v.floorValue r ≤ r := by
  have hN := v.one_lt_absNorm
  unfold floorValue
  rw [← Real.rpow_intCast]
  calc _ ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r :=
        Real.rpow_le_rpow_of_exponent_le hN.le (Int.floor_le _)
    _ = r := Real.rpow_logb (by linarith) hN.ne' hr


theorem lt_mul_floorValue (v : FinitePlace K) {r : ℝ} (hr : 0 < r) :
    r < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v.floorValue r := by
  have hN := v.one_lt_absNorm
  unfold floorValue
  rw [← zpow_one_add₀ (by linarith), ← Real.rpow_intCast]
  calc r = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r :=
        (Real.rpow_logb (by linarith) hN.ne' hr).symm
    _ < _ := by
        refine Real.rpow_lt_rpow_of_exponent_lt hN ?_
        push_cast
        linarith [Int.lt_floor_add_one (Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r)]


theorem exists_apply_eq_floorValue (v : FinitePlace K) (r : ℝ) :
    ∃ x : K, v x = v.floorValue r :=
  v.zpow_mem_range _


theorem apply_le_floorValue (v : FinitePlace K) {r : ℝ} {x : K} (hx : v x ≤ r) :
    v x ≤ v.floorValue r := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero]; exact (v.floorValue_pos r).le
  have hN := v.one_lt_absNorm
  obtain ⟨k, hk⟩ := v.exists_apply_eq_zpow hx0
  rw [hk] at hx ⊢
  unfold floorValue
  refine zpow_le_zpow_right₀ hN.le (Int.le_floor.2 ?_)
  rw [Real.le_logb_iff_rpow_le hN (lt_of_lt_of_le (zpow_pos (by linarith) k) hx),
    Real.rpow_intCast]
  exact hx


theorem apply_det_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (v : FinitePlace K)
    (N : Matrix ι ι K) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (h : ∀ i k, v (N i k) ≤ r i) :
    v N.det ≤ ∏ i, r i := by
  rw [Matrix.det_apply]
  refine apply_sum_le_of_forall_le v (Finset.prod_nonneg fun i _ ↦ hr i) fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul]
  have hs : v ((σ.sign : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [hs, one_mul, map_prod, ← Equiv.prod_comp σ r]
  exact Finset.prod_le_prod (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ h (σ i) i

end NumberField.FinitePlace

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/ModuleCovolume.lean
section




section

open _root_.Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped nonZeroDivisors

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]


theorem abs_algebraNorm_eq_norm (z : mixedSpace K) :
    |Algebra.norm ℝ z| = mixedEmbedding.norm z := by
  classical
  rw [norm_mixedSpace, mixedEmbedding.norm_apply, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, abs_of_nonneg (Finset.prod_nonneg fun w _ ↦ Complex.normSq_nonneg _)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_apply_of_isReal w.2, mult_isReal, pow_one, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_apply_of_isComplex w.2, mult_isComplex, Complex.normSq_eq_norm_sq]


theorem abs_algebraNorm_mixedEmbedding (x : K) :
    |Algebra.norm ℝ (mixedEmbedding K x)| = |Algebra.norm ℚ x| := by
  rw [abs_algebraNorm_eq_norm, norm_eq_norm]

open scoped Classical in

theorem exists_idealLatticeBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (a : Fin (finrank ℚ K) → K) (b : Basis (Fin (finrank ℚ K)) ℝ (mixedSpace K)),
      (∀ k, b k = mixedEmbedding K (a k)) ∧
      (∀ x : K, x ∈ Submodule.span ℤ (Set.range a) ↔ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) ∧
      MeasureTheory.volume (ZSpan.fundamentalDomain b) =
        ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) *
          MeasureTheory.volume (ZSpan.fundamentalDomain (latticeBasis K)) := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ I) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank, RingOfIntegers.rank]
  set e := Fintype.equivFinOfCardEq hcard
  refine ⟨basisOfFractionalIdeal K I ∘ e.symm, (fractionalIdealLatticeBasis K I).reindex e,
    fun k ↦ ?_, fun x ↦ ?_, ?_⟩
  · simp
  · rw [show Set.range (basisOfFractionalIdeal K I ∘ e.symm)
        = Set.range (basisOfFractionalIdeal K I) by
      rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ]]
    exact mem_span_basisOfFractionalIdeal K
  · rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_fractionalIdealLatticeBasis]


open MeasureTheory in
open scoped Classical in

instance instBorelSpacePi : @BorelSpace (ι → mixedSpace K)
    (UniformSpace.toTopologicalSpace (self := PseudoMetricSpace.toUniformSpace)) _ := by
  have h : BorelSpace (mixedSpace K) := inferInstance
  exact @Pi.borelSpace ι (fun _ ↦ mixedSpace K) _ _ _ _ (fun _ ↦ h)

open MeasureTheory in
open scoped Classical in

instance instIsAddHaarMeasurePi : (volume : Measure (ι → mixedSpace K)).IsAddHaarMeasure := by
  have h : MeasurableAdd (mixedSpace K) := inferInstance
  exact @Measure.pi.isAddHaarMeasure ι (fun _ ↦ mixedSpace K) _ _ (fun _ ↦ volume) _ _ _ _
    (fun _ ↦ h)

open MeasureTheory in
open scoped Classical in

theorem fundamentalDomain_pi_basis {η : Type*} (b : ι → Basis η ℝ (mixedSpace K)) :
    ZSpan.fundamentalDomain (Pi.basis b) =
      Set.univ.pi fun i ↦ ZSpan.fundamentalDomain (b i) := by
  ext z
  simp only [ZSpan.mem_fundamentalDomain, Pi.basis_repr, Set.mem_pi, Set.mem_univ, true_implies,
    Sigma.forall]

end NumberField.mixedEmbedding

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]


noncomputable def mixedImage (Λ : Submodule (𝓞 K) (ι → K)) : Submodule ℤ (ι → mixedSpace K) :=
  (Λ.restrictScalars ℤ).map ((mixedEmbedding K).compLeft ι).toAddMonoidHom.toIntLinearMap

omit [NumberField K] [Fintype ι] in

theorem mem_mixedImage {Λ : Submodule (𝓞 K) (ι → K)} {z : ι → mixedSpace K} :
    z ∈ Λ.mixedImage ↔ ∃ x ∈ Λ, (fun j ↦ mixedEmbedding K (x j)) = z := by
  simp [mixedImage]
  rfl


theorem exists_integral_pseudoBasis (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) :
    ∃ (y : ι → ι → K) (J : ι → Ideal (𝓞 K)), LinearIndependent K y ∧ (∀ i, J i ≠ ⊥) ∧
      ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i := by
  have hk : finrank K (Submodule.span K (Λ : Set (ι → K))) = Fintype.card ι := by
    rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card]
  obtain ⟨y', 𝔞, hy', h𝔞, hchar⟩ := Submodule.exists_pseudoBasis _ Λ hΛ hk
  set e := Fintype.equivFin ι
  choose a aI ha h𝔞eq using fun i ↦ FractionalIdeal.exists_eq_spanSingleton_mul (𝔞 (e i))
  have haK : ∀ i, (algebraMap (𝓞 K) K (a i)) ≠ 0 := fun i ↦ by
    simpa using ha i
  have hmem : ∀ i (t : K), t ∈ 𝔞 (e i) ↔ ∃ c ∈ aI i, t = (algebraMap (𝓞 K) K (a i))⁻¹ * c := by
    intro i t
    rw [h𝔞eq i, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).2 ⟨c, hc, rfl⟩, rfl⟩
  refine ⟨fun i ↦ (algebraMap (𝓞 K) K (a i))⁻¹ • y' (e i), aI, ?_, fun i ↦ ?_, fun x ↦ ?_⟩
  · have := (hy'.comp e (Equiv.injective e)).units_smul
      (fun i ↦ Units.mk0 ((algebraMap (𝓞 K) K (a i))⁻¹) (inv_ne_zero (haK i)))
    exact this
  · intro hbot
    apply h𝔞 (e i)
    rw [h𝔞eq i, hbot]
    simp
  · rw [hchar]
    constructor
    · rintro ⟨c, hc, rfl⟩
      choose c' hc' hcc' using fun i ↦ (hmem i (c (e i))).1 (hc (e i))
      refine ⟨c', hc', ?_⟩
      rw [← Equiv.sum_comp e (fun k ↦ c k • y' k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcc' i, smul_smul, mul_comm]
    · rintro ⟨c', hc', rfl⟩
      refine ⟨fun k ↦ (algebraMap (𝓞 K) K (a (e.symm k)))⁻¹ * c' (e.symm k), fun k ↦ ?_, ?_⟩
      · have := (hmem (e.symm k) _).2 ⟨c' (e.symm k), hc' _, rfl⟩
        simpa using this
      · rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Equiv.symm_apply_apply, smul_smul]
        congr 1
        ring

open MeasureTheory in
open scoped Classical in

theorem exists_basis_mixedImage_of_pseudoBasis [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K))
    (y : ι → ι → K) (J : ι → Ideal (𝓞 K)) (hy : LinearIndependent K y) (hJ : ∀ i, J i ≠ ⊥)
    (hchar : ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i) :
    ∃ b : Basis ((_ : ι) × Fin (finrank ℚ K)) ℝ (ι → mixedSpace K),
      Λ.mixedImage = Submodule.span ℤ (Set.range b) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b)) =
        |Algebra.norm ℚ (Matrix.of y).det| * (∏ i, (Ideal.absNorm (J i) : ℝ)) *
          ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  have hJ0 : ∀ i, (J i : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := fun i ↦ by
    simpa [FractionalIdeal.coeIdeal_ne_zero] using hJ i
  choose a bI hbI hspan_a hvol using fun i ↦
    mixedEmbedding.exists_idealLatticeBasis (Units.mk0 (J i : FractionalIdeal (𝓞 K)⁰ K) (hJ0 i))
  have ha : ∀ i k, ∃ c : 𝓞 K, c ∈ J i ∧ (c : K) = a i k := fun i k ↦ by
    have := (hspan_a i (a i k)).1 (Submodule.subset_span ⟨k, rfl⟩)
    simpa [FractionalIdeal.mem_coeIdeal] using this
  choose ca hcaJ hca using ha
  -- the product basis and the change of variables
  set b' : Basis ((_ : ι) × Fin (finrank ℚ K)) ℝ (ι → mixedSpace K) := Pi.basis bI with hb'
  set A : Matrix ι ι (mixedSpace K) := (Matrix.of y)ᵀ.map (mixedEmbedding K) with hA
  set T : (ι → mixedSpace K) →ₗ[ℝ] (ι → mixedSpace K) :=
    (Matrix.toLin' A).restrictScalars ℝ with hT
  have hdetA : A.det = mixedEmbedding K (Matrix.of y).det := by
    rw [hA, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.transpose_map, Matrix.det_transpose]
  have hdetT : LinearMap.det T = Algebra.norm ℝ (mixedEmbedding K (Matrix.of y).det) := by
    rw [hT, LinearMap.det_restrictScalars, LinearMap.det_toLin', hdetA]
  have hdetY : (Matrix.of y).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hy)).ne_zero
  have habs : |LinearMap.det T| = |Algebra.norm ℚ (Matrix.of y).det| := by
    rw [hdetT, mixedEmbedding.abs_algebraNorm_mixedEmbedding]
  have hdet0 : LinearMap.det T ≠ 0 := by
    intro h
    have h' : ((|Algebra.norm ℚ (Matrix.of y).det| : ℚ) : ℝ) = 0 := by
      rw [← habs, h, abs_zero]
    rw [Rat.cast_eq_zero, abs_eq_zero, Algebra.norm_eq_zero_iff] at h'
    exact hdetY h'
  set Te := T.equivOfDetNeZero hdet0 with hTe
  set b := b'.map Te with hb
  have hbq : ∀ i k, b ⟨i, k⟩ = fun j ↦ mixedEmbedding K (a i k * y i j) := by
    intro i k
    funext j
    rw [hb, Basis.map_apply, hb', Pi.basis_apply, hTe]
    change (Matrix.toLin' A) (Pi.single i (bI i k)) j = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_single, hbI, hA]
    simp [mul_comm]
  -- the module is the `ℤ`-span of the products
  have hZ : Λ.restrictScalars ℤ = Submodule.span ℤ
      (Set.range fun q : (_ : ι) × Fin (finrank ℚ K) ↦ a q.1 q.2 • y q.1) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, hc, rfl⟩ := (hchar x).1 hx
      have hcj : ∀ i, ∃ n : Fin (finrank ℚ K) → ℤ, ∑ k, n k • a i k = (c i : K) := fun i ↦
        (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((hspan_a i (c i)).2
          ((FractionalIdeal.mem_coeIdeal _).2 ⟨c i, hc i, rfl⟩))
      choose n hn using hcj
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun q ↦ n q.1 q.2, ?_⟩
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hn i, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_assoc]
    · rintro _ ⟨q, rfl⟩
      refine (hchar _).2 ⟨Pi.single q.1 (ca q.1 q.2), fun i ↦ ?_, ?_⟩
      · rcases eq_or_ne i q.1 with rfl | hne
        · simpa using hcaJ _ _
        · simp [Pi.single_eq_of_ne hne]
      · rw [Finset.sum_eq_single q.1]
        · simp [hca]
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · simp
  have hL : Λ.mixedImage = Submodule.span ℤ (Set.range b) := by
    rw [mixedImage, hZ, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, by rw [hbq]; rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, by rw [hbq]; rfl⟩
  refine ⟨b, hL, ?_⟩
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume)]
  have hfd : ZSpan.fundamentalDomain b = T '' ZSpan.fundamentalDomain b' := by
    rw [hb, ← ZSpan.map_fundamentalDomain]
    rfl
  have hO : volume (ZSpan.fundamentalDomain (latticeBasis K))
      = ENNReal.ofReal (ZLattice.covolume (mixedEmbedding.integerLattice K)) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (fundamentalDomain_integerLattice K), measureReal_def, ENNReal.ofReal_toReal]
    exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  rw [measureReal_def, hfd, Measure.addHaar_image_linearMap, hb', fundamentalDomain_pi_basis,
    volume_pi_pi]
  simp_rw [hvol, hO]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_prod, habs]
  simp_rw [ENNReal.toReal_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]
  congr 2
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    rfl
  · rw [ENNReal.toReal_ofReal (ZLattice.covolume_pos _ volume).le]

omit [Fintype ι] in

theorem discreteTopology_mixedImage [Finite ι] (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) : DiscreteTopology Λ.mixedImage := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, -⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  rw [hL]
  infer_instance

open scoped Classical in

theorem isZLattice_mixedImage (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) [DiscreteTopology Λ.mixedImage] :
    IsZLattice ℝ Λ.mixedImage := by
  classical
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, -⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  constructor
  rw [hL]
  exact ZSpan.span_top b


private theorem det_le_and_exists [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K)) (y : ι → ι → K)
    (J : ι → Ideal (𝓞 K))
    (hchar : ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i)
    {m : ι → ℕ} (g : ∀ i, Fin (m i) → 𝓞 K) (hg : ∀ i, Ideal.span (Set.range (g i)) = J i)
    (hgne : ∀ i, Nonempty (Fin (m i))) (v : FinitePlace K) :
    (∀ x : ι → ι → K, (∀ k, x k ∈ Λ) →
      v (Matrix.of x).det ≤ v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K)) ∧
    ∃ x : ι → ι → K, (∀ k, x k ∈ Λ) ∧
      v (Matrix.of x).det = v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K) := by
  classical
  have hbdd : ∀ i, BddAbove (Set.range fun k ↦ v (g i k : K)) := fun i ↦
    (Set.finite_range _).bddAbove
  have hM0 : ∀ i, 0 ≤ ⨆ k, v (g i k : K) := fun i ↦ Real.iSup_nonneg fun k ↦ apply_nonneg _ _
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · choose c hc hcx using fun k ↦ (hchar (x k)).1 (hx k)
    have hmat : Matrix.of x = Matrix.of (fun k i ↦ (c k i : K)) * Matrix.of y := by
      ext k j
      rw [Matrix.mul_apply, Matrix.of_apply, hcx k, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [hmat, Matrix.det_mul, map_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
    rw [Matrix.det_apply]
    refine FinitePlace.apply_sum_le_of_forall_le v (Finset.prod_nonneg fun i _ ↦ hM0 i) fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, map_mul]
    have hs : v ((σ.sign : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
    rw [hs, one_mul, map_prod]
    refine Finset.prod_le_prod (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ ?_
    rw [Matrix.of_apply]
    exact FinitePlace.apply_le_iSup_of_mem_span v (g i) (by rw [hg i]; exact hc (σ i) i)
  · have hk : ∀ i, ∃ k, v (g i k : K) = ⨆ k, v (g i k : K) := fun i ↦
      exists_eq_ciSup_of_finite
    choose k hk using hk
    refine ⟨fun i ↦ (g i (k i) : K) • y i, fun i ↦ (hchar _).2 ⟨Pi.single i (g i (k i)),
      fun j ↦ ?_, ?_⟩, ?_⟩
    · rcases eq_or_ne j i with rfl | hne
      · rw [Pi.single_eq_same, ← hg j]
        exact Ideal.subset_span ⟨k j, rfl⟩
      · rw [Pi.single_eq_of_ne hne]
        exact (J j).zero_mem
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · simp
    · have hmat : Matrix.of (fun i ↦ (g i (k i) : K) • y i)
          = Matrix.diagonal (fun i ↦ (g i (k i) : K)) * Matrix.of y := by
        ext i j
        simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_mul]
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ hk i

open scoped Classical in

theorem covolume_mixedImage [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) {B : FinitePlace K → ℝ}
    (hle : ∀ (v : FinitePlace K) (x : ι → ι → K), (∀ k, x k ∈ Λ) → v (Matrix.of x).det ≤ B v)
    (hex : ∀ v : FinitePlace K, ∃ x : ι → ι → K, (∀ k, x k ∈ Λ) ∧ v (Matrix.of x).det = B v) :
    ZLattice.covolume Λ.mixedImage =
      (∏ᶠ v, B v)⁻¹ * ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, hcov⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  have hgen : ∀ i, ∃ (m : ℕ) (g : Fin m → 𝓞 K), Ideal.span (Set.range g) = J i := fun i ↦
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (J i))
  choose m g hg using hgen
  have hgne : ∀ i, g i ≠ 0 := by
    intro i h
    apply hJ i
    rw [← hg i, h]
    simp
  have hgne' : ∀ i, Nonempty (Fin (m i)) := fun i ↦ by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hgne i (_root_.funext fun k ↦ (IsEmpty.false k).elim)
  have hdetY : (Matrix.of y).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hy)).ne_zero
  have hB : ∀ v : FinitePlace K, B v = v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K) := by
    intro v
    obtain ⟨hdle, x', hx', hx'v⟩ := det_le_and_exists Λ y J hchar g hg hgne' v
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, hxv⟩ := hex v
      rw [← hxv]
      exact hdle x hx
    · rw [← hx'v]
      exact hle v x' hx'
  have hsupp : ∀ i, Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ k, v (g i k : K) := by
    intro i
    have hne : (fun k ↦ (g i k : K)) ≠ 0 := by
      intro h
      apply hgne i
      funext k
      have := congrFun h k
      simpa using this
    exact FinitePlace.hasFiniteMulSupport_iSup hne
  rw [hL, hcov, finprod_congr hB, finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hdetY)
    (Function.HasFiniteMulSupport.prod hsupp _), FinitePlace.prod_eq_inv_abs_norm hdetY,
    finprod_prod_comm _ _ fun i _ ↦ hsupp i]
  have hN : ∀ i, ∏ᶠ v : FinitePlace K, ⨆ k, v (g i k : K) = ((Ideal.absNorm (J i) : ℝ))⁻¹ := by
    intro i
    have hex' : ∃ k, g i k ≠ 0 := by
      by_contra h
      push Not at h
      exact hgne i (funext h)
    rw [FinitePlace.finprod_iSup_eq_inv_absNorm hex', hg i]
  simp_rw [hN]
  push_cast
  rw [Finset.prod_inv_distrib, ← mul_inv, inv_inv]

end Submodule

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/ApproximationDomain.lean
section




section

open _root_.Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Filter
  Topology
open scoped Pointwise

namespace LinearMap

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]



omit [Fintype ι] in

theorem det_pi_ne_zero [Finite ι] {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    LinearMap.det (LinearMap.pi l) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set ψ : Dual K (ι → K) →ₗ[K] (ι → K) :=
    LinearMap.pi fun j ↦ Module.Dual.eval K (ι → K) (Pi.single j 1) with hψ
  have hψinj : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ℓ hℓ
    refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_
    have := congrFun hℓ j
    simpa [hψ] using this
  have hrows : LinearIndependent K fun i ↦ (LinearMap.toMatrix' (LinearMap.pi l)) i := by
    have : (fun i ↦ (LinearMap.toMatrix' (LinearMap.pi l)) i) = ψ ∘ l := by
      funext i; funext j; simp [hψ]
    rw [this]
    exact hl.map' ψ hψinj
  rw [← LinearMap.det_toMatrix']
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hrows)
    |>.ne_zero

end LinearMap

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}





def approxModule (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Submodule (𝓞 K) (ι → K) where
  carrier := {x | (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ |Q| ^ c v.1 i) ∧
    ∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
    · rw [map_add]
      exact (v.add_le _ _).trans (max_le (hx v hv i) (hy v hv i))
    · exact (v.add_le _ _).trans (max_le (hx' v hv j) (hy' v hv j))
  zero_mem' := by
    refine ⟨fun v _ i ↦ ?_, fun v _ j ↦ ?_⟩
    · rw [map_zero, map_zero]; exact Real.rpow_nonneg (abs_nonneg Q) _
    · simp
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    have ha : ∀ v : FinitePlace K, v (a : K) ≤ 1 := fun v ↦ FinitePlace.apply_le_one v a
    refine ⟨fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
    · rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (ha v)).trans (hx v hv i)
    · rw [Pi.smul_apply, Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (ha v)).trans (hx' v hv j)

variable [Fintype ι]


def approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (Q : ℝ) : Set (ι → mixedSpace K) :=
  {z | ∀ (w : InfinitePlace K) (i : ι),
    normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤ Q ^ c w.1 i}


noncomputable def approxLattice (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) :
    Submodule ℤ (ι → mixedSpace K) :=
  (approxModule Sfin L c Q).mixedImage




theorem approxDomain_eq (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 ≤ Q) :
    approxDomain Sfin L c Q =
      {x | x ∈ approxModule Sfin L c Q ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ approxBody L c Q} := by
  have hform : ∀ (w : InfinitePlace K) (i : ι) (x : ι → K),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * mixedEmbedding K (x j))
        = w (L w.1 i x) := by
    intro w i x
    rw [← normAtPlace_apply w]
    congr 1
    simp_rw [← map_mul, ← map_sum]
    congr 1
    conv_rhs => rw [← (Pi.basisFun K ι).sum_repr x]
    simp [map_sum, mul_comm]
  ext x
  simp only [approxDomain, Set.mem_ofPred_eq, approxBody, approxModule, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, hform, abs_of_nonneg hQ]
  tauto


omit [NumberField K] in
private theorem sum_mixedEmbedding_mul_eq [DecidableEq ι] (l : Dual K (ι → K))
    (z : ι → mixedSpace K) (i : ι)
    (L' : ι → Dual K (ι → K)) (hl : L' i = l) :
    ∑ j, mixedEmbedding K (l (Pi.basisFun K ι j)) * z j
      = (((LinearMap.toMatrix' (LinearMap.pi L')).map (mixedEmbedding K)) *ᵥ z) i := by
  simp [Matrix.mulVec, dotProduct, hl, Pi.basisFun_apply]

omit [NumberField K] in

theorem convex_approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Convex ℝ (approxBody L c Q) := by
  intro x hx y hy a b ha hb hab w i
  have hxy : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (a • x + b • y) j
      = a • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * x j
        + b • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * y j := by
    simp only [Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm, Finset.smul_sum,
      Finset.sum_add_distrib]
  rw [hxy]
  refine (normAtPlace_add_le _ _ _).trans ?_
  rw [normAtPlace_smul, normAtPlace_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h1 : normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * x j) ≤
      Q ^ c w.1 i :=
    hx w i
  have h2 : normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * y j) ≤
      Q ^ c w.1 i :=
    hy w i
  have := mul_le_mul_of_nonneg_left h1 ha
  have := mul_le_mul_of_nonneg_left h2 hb
  have : a * Q ^ c w.1 i + b * Q ^ c w.1 i = Q ^ c w.1 i := by rw [← add_mul, hab, one_mul]
  linarith

omit [NumberField K] in

theorem neg_mem_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {z : ι → mixedSpace K} (hz : z ∈ approxBody L c Q) :
    -z ∈ approxBody L c Q := by
  intro w i
  simpa [Finset.sum_neg_distrib, normAtPlace_neg] using hz w i

omit [NumberField K] in

theorem isClosed_approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : IsClosed (approxBody L c Q) := by
  have : approxBody L c Q = ⋂ (w : InfinitePlace K) (i : ι),
      {z | normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤
        Q ^ c w.1 i} := by
    ext z; simp [approxBody]
  rw [this]
  refine isClosed_iInter fun w ↦ isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact (continuous_normAtPlace w).comp (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_apply j))


theorem approxBody_mem_nhds_zero (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) : approxBody L c Q ∈ nhds 0 := by
  have h : ∀ (w : InfinitePlace K) (i : ι), ∀ᶠ z in nhds (0 : ι → mixedSpace K),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) < Q ^ c w.1 i := by
    intro w i
    have hcont : Continuous fun z : ι → mixedSpace K ↦
        normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) :=
      (continuous_normAtPlace w).comp (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_apply j))
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    simpa using Real.rpow_pos_of_pos hQ _
  filter_upwards [Filter.eventually_all.2 fun w ↦ Filter.eventually_all.2 (h w)] with z hz
  exact fun w i ↦ (hz w i).le

omit [NumberField K] in

theorem mul_mem_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {z : ι → mixedSpace K} (hz : z ∈ approxBody L c Q)
    {a : mixedSpace K} (ha : ∀ w, normAtPlace w a ≤ 1) :
    (fun j ↦ a * z j) ∈ approxBody L c Q := by
  intro w i
  have : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (a * z j)
      = a * ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, map_mul]
  exact (mul_le_of_le_one_left (normAtPlace_nonneg _ _) (ha w)).trans (hz w i)

omit [NumberField K] in

theorem mem_smul_approxBody_iff {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q t : ℝ} (ht : 0 < t) {z : ι → mixedSpace K} :
    z ∈ t • approxBody L c Q ↔ ∀ (w : InfinitePlace K) (i : ι),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤
        t * Q ^ c w.1 i := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  refine forall_congr' fun w ↦ forall_congr' fun i ↦ ?_
  have : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (t⁻¹ • z) j
      = t⁻¹ • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j := by
    simp only [Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
  rw [this, normAtPlace_smul, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht]

omit [NumberField K] in

theorem normAtPlace_sum_mixedEmbedding (l : Dual K (ι → K)) (w : InfinitePlace K) (x : ι → K) :
    normAtPlace w (∑ j, mixedEmbedding K (l (Pi.basisFun K ι j)) * mixedEmbedding K (x j)) =
      w (l x) := by
  rw [← normAtPlace_apply w]
  congr 1
  simp_rw [← map_mul, ← map_sum]
  congr 1
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr x]
  simp [map_sum, mul_comm]

open scoped Classical in

theorem isBounded_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ w : InfinitePlace K, LinearIndependent K (L w.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (Q : ℝ) : Bornology.IsBounded (approxBody L c Q) := by
  set M : InfinitePlace K → Matrix ι ι K :=
    fun w ↦ LinearMap.toMatrix' (LinearMap.pi (L w.1)) with hM
  have hdet : ∀ w, (M w).det ≠ 0 := fun w ↦ by
    rw [hM, LinearMap.det_toMatrix']; exact LinearMap.det_pi_ne_zero (hL w)
  set R : ℝ := ∑ w : InfinitePlace K, ∑ j : ι, ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| with hR
  have hloc : ∀ z ∈ approxBody L c Q, ∀ (w : InfinitePlace K) (j : ι),
      normAtPlace w (z j) ≤ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| := by
    intro z hz w j
    have hinv : (M w)⁻¹ * M w = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet w))
    have hz' : z = (((M w)⁻¹).map (mixedEmbedding K)) *ᵥ (((M w).map (mixedEmbedding K)) *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hinv, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.one_mulVec]
    rw [hz']
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine (Finset.le_sum_of_subadditive (normAtPlace w) (map_zero _).le (normAtPlace_add_le w)
      _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [map_mul, normAtPlace_apply]
    refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
    have := hz w i
    rw [sum_mixedEmbedding_mul_eq _ z i (L w.1) rfl] at this
    exact this.trans (le_abs_self _)
  have hR0 : ∀ (w : InfinitePlace K) (j : ι), 0 ≤ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| :=
    fun w j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (apply_nonneg _ _) (abs_nonneg _)
  have hle : ∀ (w : InfinitePlace K) (j : ι), ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| ≤ R := by
    intro w j
    rw [hR]
    refine (Finset.single_le_sum (f := fun j ↦ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i|)
      (fun j _ ↦ hR0 w j) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun w : InfinitePlace K ↦
      ∑ j, ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i|)
      (fun w _ ↦ Finset.sum_nonneg fun j _ ↦ hR0 w j) (Finset.mem_univ w)
  have hRnn : 0 ≤ R := Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun j _ ↦ hR0 w j
  refine (Metric.isBounded_closedBall (x := (0 : ι → mixedSpace K)) (r := R)).subset
    fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRnn]
  intro j
  classical
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.sup'_le _ _ fun w _ ↦ (hloc z hz w j).trans (hle w j)


omit [Fintype ι] in

theorem fg_approxModule [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : (approxModule Sfin L c Q).FG := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  set M : FinitePlace K → Matrix ι ι K :=
    fun v ↦ LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
  set R : FinitePlace K → ℝ := fun v ↦ ∑ j, ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i with hR
  have hR0 : ∀ v : FinitePlace K, ∀ j, 0 ≤ ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i := fun v j ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (apply_nonneg _ _) (Real.rpow_nonneg (abs_nonneg Q) _)
  have hbound : ∀ x ∈ approxModule Sfin L c Q, ∀ v ∈ Sfin, ∀ j, v (x j) ≤ R v := by
    intro x hx v hv j
    have hdet : (M v).det ≠ 0 := by
      rw [hM, LinearMap.det_toMatrix']; exact LinearMap.det_pi_ne_zero (hL v hv)
    have hinv : (M v)⁻¹ * M v = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
    set y := M v *ᵥ x with hy
    have hx' : x = (M v)⁻¹ *ᵥ y := by rw [hy, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hyi : ∀ i, y i = L v.1 i x := fun i ↦ by
      rw [hy, hM, LinearMap.toMatrix'_mulVec]; rfl
    have hxj : x j = ∑ i, (M v)⁻¹ j i * y i := by
      conv_lhs => rw [hx']
      rfl
    rw [hxj]
    refine (AbsoluteValue.sum_le _ _ _).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i)
      (fun j _ ↦ hR0 v j) (Finset.mem_univ j))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_mul, hyi i]
    exact mul_le_mul_of_nonneg_left (hx.1 v hv i) (apply_nonneg _ _)
  have hRnn : ∀ v, 0 ≤ R v := fun v ↦ Finset.sum_nonneg fun j _ ↦ hR0 v j
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_apply_le Sfin
    (ε := fun v ↦ (1 + R v)⁻¹) fun v _ ↦ inv_pos.2 (by linarith [hRnn v])
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  have hle : approxModule Sfin L c Q ≤
      Submodule.span (𝓞 K) (Set.range fun j ↦ (d : K)⁻¹ • Pi.basisFun K ι j) := by
    intro x hx
    have hint : ∀ j, ∃ z : 𝓞 K, (z : K) = d * x j := fun j ↦
      FinitePlace.exists_eq_of_forall_apply_le_one fun v ↦ by
        rw [map_mul]
        by_cases hv : v ∈ Sfin
        · calc v (d : K) * v (x j) ≤ (1 + R v)⁻¹ * R v :=
                mul_le_mul (hd v hv) (hbound x hx v hv j) (apply_nonneg _ _)
                  (inv_nonneg.2 (by linarith [hRnn v]))
            _ ≤ 1 := by
                rw [inv_mul_le_iff₀ (by linarith [hRnn v])]; linarith
        · exact (mul_le_mul (FinitePlace.apply_le_one v d) (hx.2 v hv j) (apply_nonneg _ _)
            zero_le_one).trans_eq (one_mul 1)
    choose z hz using hint
    have hsum : x = ∑ j, z j • ((d : K)⁻¹ • Pi.basisFun K ι j) := by
      funext k
      classical
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one, Algebra.smul_def]
        change x k = (z k : K) * (d : K)⁻¹
        rw [hz k]
        field_simp
      · intro j _ hj
        rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm hj),
          smul_zero, smul_zero]
      · simp
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : IsNoetherian (𝓞 K)
      (Submodule.span (𝓞 K) (Set.range fun j ↦ (d : K)⁻¹ • Pi.basisFun K ι j)) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range _))
  exact Submodule.FG.of_le_of_isNoetherian hle

omit [Fintype ι] in

theorem span_approxModule [Finite ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : Q ≠ 0) : Submodule.span K (approxModule Sfin L c Q : Set (ι → K)) = ⊤ := by
  have : Fintype ι := Fintype.ofFinite ι
  set S : FinitePlace K → ℝ :=
    fun v ↦ ∑ i, ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i with hS
  have hQc : ∀ (v : FinitePlace K) i, 0 < |Q| ^ c v.1 i := fun v i ↦
    Real.rpow_pos_of_pos (abs_pos.2 hQ) _
  have hS0 : ∀ v : FinitePlace K, ∀ i, 0 ≤ ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i :=
    fun v i ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (apply_nonneg _ _) (hQc v i).le
  have hSnn : ∀ v, 0 ≤ S v := fun v ↦ Finset.sum_nonneg fun i _ ↦ hS0 v i
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_apply_le Sfin
    (ε := fun v ↦ (1 + S v)⁻¹) fun v _ ↦ inv_pos.2 (by linarith [hSnn v])
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  have hmem : ∀ j, (d : K) • Pi.basisFun K ι j ∈ approxModule Sfin L c Q := by
    intro j
    refine ⟨fun v hv i ↦ ?_, fun v hv k ↦ ?_⟩
    · rw [map_smul, smul_eq_mul, map_mul]
      have h1 : v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i ≤ S v :=
        (Finset.single_le_sum (f := fun j ↦ v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i)
          (fun j _ ↦ div_nonneg (apply_nonneg _ _) (hQc v i).le) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i ↦ ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i)
            (fun i _ ↦ hS0 v i) (Finset.mem_univ i))
      rw [div_le_iff₀ (hQc v i)] at h1
      calc v (d : K) * v (L v.1 i (Pi.basisFun K ι j))
          ≤ (1 + S v)⁻¹ * v (L v.1 i (Pi.basisFun K ι j)) :=
            mul_le_mul_of_nonneg_right (hd v hv) (apply_nonneg _ _)
        _ ≤ |Q| ^ c v.1 i := by
            rw [inv_mul_le_iff₀ (by linarith [hSnn v])]
            nlinarith [hQc v i]
    · rw [Pi.smul_apply, smul_eq_mul, map_mul]
      refine (mul_le_mul (FinitePlace.apply_le_one v d) ?_ (apply_nonneg _ _)
        zero_le_one).trans_eq (one_mul 1)
      classical
      rw [Pi.basisFun_apply, Pi.single_apply]
      split_ifs <;> simp
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have : Pi.basisFun K ι j = (d : K)⁻¹ • ((d : K) • Pi.basisFun K ι j) := by
    rw [inv_smul_smul₀ hdK]
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem j))

open scoped Classical in

private noncomputable def approxDetBound (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ)
    (v : FinitePlace K) : ℝ :=
  if v ∈ Sfin then (v (LinearMap.det (LinearMap.pi (L v.1))))⁻¹ * ∏ i, v.floorValue (Q ^ c v.1 i)
  else 1

omit [NumberField K] in
private theorem toMatrix'_mul_transpose [DecidableEq ι] (l : ι → Dual K (ι → K))
    (x : ι → ι → K) :
    LinearMap.toMatrix' (LinearMap.pi l) * (Matrix.of x)ᵀ = Matrix.of fun i k ↦ l i (x k) := by
  ext i k
  have := congrFun (LinearMap.toMatrix'_mulVec (LinearMap.pi l) (x k)) i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

private theorem apply_det_le_approxDetBound [DecidableEq ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) (v : FinitePlace K)
    (x : ι → ι → K) (hx : ∀ k, x k ∈ approxModule Sfin L c Q) :
    v (Matrix.of x).det ≤ approxDetBound Sfin L c Q v := by
  classical
  unfold approxDetBound
  split_ifs with hv
  · set M := LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
    have hdetM : M.det = LinearMap.det (LinearMap.pi (L v.1)) := LinearMap.det_toMatrix' _
    have hne : M.det ≠ 0 := hdetM ▸ LinearMap.det_pi_ne_zero (hL v hv)
    have hbound : v (M * (Matrix.of x)ᵀ).det ≤ ∏ i, v.floorValue (Q ^ c v.1 i) := by
      rw [hM, toMatrix'_mul_transpose]
      refine FinitePlace.apply_det_le_prod v _ (fun i ↦ (v.floorValue_pos _).le) fun i k ↦ ?_
      rw [Matrix.of_apply]
      exact v.apply_le_floorValue (((hx k).1 v hv i).trans_eq (by rw [abs_of_pos hQ]))
    rw [Matrix.det_mul, Matrix.det_transpose, map_mul] at hbound
    have hpos : 0 < v M.det := (FinitePlace.pos_iff).2 hne
    rw [← hdetM, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact hbound
  · refine (FinitePlace.apply_det_le_prod v _ (fun _ ↦ zero_le_one) fun k j ↦ ?_).trans_eq (by simp)
    exact (hx k).2 v hv j


omit [Fintype ι] in

private theorem exists_smul_mem_approxModule [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) (v : FinitePlace K) (u : ι → ι → K)
    (hv : v ∈ Sfin → ∀ i k, v (L v.1 i (u k)) ≤ Q ^ c v.1 i)
    (hv' : v ∉ Sfin → ∀ k j, v (u k j) ≤ 1) :
    ∃ s : 𝓞 K, v (s : K) = 1 ∧ ∀ k, (s : K) • u k ∈ approxModule Sfin L c Q := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  have hQc : ∀ (w : FinitePlace K) i, 0 < Q ^ c w.1 i := fun w i ↦ Real.rpow_pos_of_pos hQ _
  set S : FinitePlace K → ℝ := fun w ↦ ∑ i, ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i +
    ∑ k, ∑ j, w (u k j) with hS
  have hS0 : ∀ w, 0 ≤ S w := fun w ↦ add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _)
      (hQc w i).le)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _)
  have hSL : ∀ w i k, w (L w.1 i (u k)) ≤ (1 + S w) * Q ^ c w.1 i := by
    intro w i k
    have h1 : w (L w.1 i (u k)) / Q ^ c w.1 i ≤ S w := by
      refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
        Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _))
      refine (Finset.single_le_sum (f := fun k ↦ w (L w.1 i (u k)) / Q ^ c w.1 i)
        (fun k _ ↦ div_nonneg (apply_nonneg _ _) (hQc w i).le) (Finset.mem_univ k)).trans ?_
      exact Finset.single_le_sum (f := fun i ↦ ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i)
        (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _) (hQc w i).le)
        (Finset.mem_univ i)
    rw [div_le_iff₀ (hQc w i)] at h1
    nlinarith [hQc w i]
  have hSu : ∀ w k j, w (u k j) ≤ 1 + S w := by
    intro w k j
    have : w (u k j) ≤ ∑ k, ∑ j, w (u k j) :=
      (Finset.single_le_sum (f := fun j ↦ w (u k j)) (fun j _ ↦ apply_nonneg _ _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k ↦ ∑ j, w (u k j))
          (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _) (Finset.mem_univ k))
    have : ∑ i, ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i ≥ 0 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _)
        (hQc w i).le
    simp only [hS]
    linarith
  -- the places where some coordinate is not integral
  have hbad : {w : FinitePlace K | ∃ k j, u k j ≠ 0 ∧ w (u k j) ≠ 1}.Finite := by
    refine (Set.finite_iUnion (ι := {p : ι × ι // u p.1 p.2 ≠ 0})
      fun p ↦ FinitePlace.hasFiniteMulSupport p.2).subset ?_
    rintro w ⟨k, j, hkj, hw⟩
    exact Set.mem_iUnion.2 ⟨⟨(k, j), hkj⟩, hw⟩
  set T : Finset (FinitePlace K) := (Sfin ∪ hbad.toFinset).erase v with hT
  obtain ⟨s, hs1, hsT⟩ := FinitePlace.exists_apply_eq_one_forall_apply_le v T
    (Finset.notMem_erase v _) (ε := fun w ↦ (1 + S w)⁻¹)
    fun w _ ↦ inv_pos.2 (by linarith [hS0 w])
  refine ⟨s, hs1, fun k ↦ ⟨fun w hw i ↦ ?_, fun w hw j ↦ ?_⟩⟩
  · rw [abs_of_pos hQ, map_smul, smul_eq_mul, map_mul]
    by_cases hwv : w = v
    · subst hwv
      rw [hs1, one_mul]
      exact hv hw i k
    · have hwT : w ∈ T := by
        rw [hT, Finset.mem_erase]
        exact ⟨hwv, Finset.mem_union_left _ hw⟩
      calc w (s : K) * w (L w.1 i (u k)) ≤ (1 + S w)⁻¹ * ((1 + S w) * Q ^ c w.1 i) :=
            mul_le_mul (hsT w hwT) (hSL w i k) (apply_nonneg _ _)
              (inv_nonneg.2 (by linarith [hS0 w]))
        _ = Q ^ c w.1 i := by
            rw [← mul_assoc, inv_mul_cancel₀ (by linarith [hS0 w]), one_mul]
  · rw [Pi.smul_apply, smul_eq_mul, map_mul]
    by_cases hwv : w = v
    · subst hwv
      rw [hs1, one_mul]
      exact hv' hw k j
    by_cases hwT : w ∈ T
    · calc w (s : K) * w (u k j) ≤ (1 + S w)⁻¹ * (1 + S w) :=
            mul_le_mul (hsT w hwT) (hSu w k j) (apply_nonneg _ _)
              (inv_nonneg.2 (by linarith [hS0 w]))
        _ = 1 := inv_mul_cancel₀ (by linarith [hS0 w])
    · have hgood : w (u k j) ≤ 1 := by
        by_contra hcon
        push Not at hcon
        apply hwT
        rw [hT, Finset.mem_erase]
        refine ⟨hwv, Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨k, j, ?_, hcon.ne'⟩)⟩
        rintro h
        rw [h, map_zero] at hcon
        linarith
      exact (mul_le_mul (FinitePlace.apply_le_one w s) hgood (apply_nonneg _ _)
        zero_le_one).trans_eq (one_mul 1)


private theorem exists_det_eq_approxDetBound [DecidableEq ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) (v : FinitePlace K) :
    ∃ x : ι → ι → K, (∀ k, x k ∈ approxModule Sfin L c Q) ∧
      v (Matrix.of x).det = approxDetBound Sfin L c Q v := by
  classical
  unfold approxDetBound
  split_ifs with hv
  · set M := LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
    have hdetM : M.det = LinearMap.det (LinearMap.pi (L v.1)) := LinearMap.det_toMatrix' _
    have hne : M.det ≠ 0 := hdetM ▸ LinearMap.det_pi_ne_zero (hL v hv)
    choose π hπ using fun i ↦ v.exists_apply_eq_floorValue (Q ^ c v.1 i)
    set u : ι → ι → K := fun k ↦ M⁻¹ *ᵥ Pi.single k (π k) with hu
    have hMu : ∀ k, M *ᵥ u k = Pi.single k (π k) := fun k ↦ by
      rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hne),
        Matrix.one_mulVec]
    have hLu : ∀ i k, L v.1 i (u k) = (Pi.single k (π k) : ι → K) i := fun i k ↦ by
      rw [← hMu k, hM, LinearMap.toMatrix'_mulVec]
      rfl
    have hdiag : M * (Matrix.of u)ᵀ = Matrix.diagonal π := by
      rw [hM, toMatrix'_mul_transpose]
      ext i k
      rw [Matrix.of_apply, hLu, Matrix.diagonal_apply, Pi.single_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    obtain ⟨s, hs1, hsmem⟩ := exists_smul_mem_approxModule (Sfin := Sfin) (L := L) c hQ v u
      (fun _ i k ↦ by
        rw [hLu, Pi.single_apply]
        split_ifs with hik
        · subst hik
          rw [hπ]
          exact v.floorValue_le (Real.rpow_pos_of_pos hQ _)
        · rw [map_zero]
          exact (Real.rpow_pos_of_pos hQ _).le)
      fun h ↦ (h hv).elim
    refine ⟨fun k ↦ (s : K) • u k, hsmem, ?_⟩
    have hsU : Matrix.of (fun k ↦ (s : K) • u k) = (s : K) • Matrix.of u := by
      ext k j
      simp [Algebra.smul_def]
    have hU : M.det * (Matrix.of u).det = ∏ i, π i := by
      rw [← Matrix.det_transpose (Matrix.of u), ← Matrix.det_mul, hdiag, Matrix.det_diagonal]
    have hvU := congrArg v hU
    rw [map_mul, map_prod] at hvU
    simp_rw [hπ] at hvU
    have hpos : 0 < v M.det := (FinitePlace.pos_iff).2 hne
    rw [hsU, Matrix.det_smul, map_mul, map_pow, hs1, one_pow, one_mul, ← hdetM,
      eq_inv_mul_iff_mul_eq₀ hpos.ne']
    exact hvU
  · obtain ⟨s, hs1, hsmem⟩ := exists_smul_mem_approxModule (Sfin := Sfin) (L := L) c hQ v
      (fun k ↦ Pi.single k 1) (fun h ↦ (hv h).elim)
      (fun _ k j ↦ by
        rw [Pi.single_apply]
        split_ifs <;> simp)
    refine ⟨fun k ↦ (s : K) • Pi.single k 1, hsmem, ?_⟩
    have hsU : Matrix.of (fun k ↦ (s : K) • (Pi.single k 1 : ι → K)) = (s : K) • 1 := by
      ext k j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm, Algebra.smul_def]
    rw [hsU, Matrix.det_smul, Matrix.det_one, mul_one, map_pow, hs1, one_pow]

omit [Fintype ι] in

theorem discreteTopology_approxLattice [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    DiscreteTopology (approxLattice Sfin L c Q) :=
  (approxModule Sfin L c Q).discreteTopology_mixedImage (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ)

open scoped Classical in

theorem isZLattice_approxLattice {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : Q ≠ 0)
    [DiscreteTopology (approxLattice Sfin L c Q)] : IsZLattice ℝ (approxLattice Sfin L c Q) := by
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage :=
    ‹DiscreteTopology (approxLattice Sfin L c Q)›
  exact (approxModule Sfin L c Q).isZLattice_mixedImage (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ)

open scoped Classical in

theorem covolume_approxLattice {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) :
    ZLattice.covolume (approxLattice Sfin L c Q) =
      (∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))) *
        ∏ i, (v.floorValue (Q ^ c v.1 i))⁻¹) *
      ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  rw [approxLattice, Submodule.covolume_mixedImage _ (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ.ne') (B := approxDetBound Sfin L c Q)
    (apply_det_le_approxDetBound hL c hQ) (exists_det_eq_approxDetBound hL c hQ)]
  congr 1
  rw [finprod_eq_prod_of_mulSupport_subset (s := Sfin)]
  · rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [approxDetBound, hv, ↓reduceIte]
    rw [mul_inv, inv_inv, Finset.prod_inv_distrib]
  · intro v hv
    by_contra hvS
    exact hv (by simp only [approxDetBound, Finset.mem_coe.not.1 hvS, ↓reduceIte])

end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/ApproximationVolume.lean
section




section

open _root_.Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

section Volume

open MeasureTheory

open scoped Classical in

private noncomputable def placeHom (w : InfinitePlace K) : mixedSpace K →+* ℂ :=
  if hw : IsReal w then
    Complex.ofRealHom.comp ((Pi.evalRingHom _ (⟨w, hw⟩ : {w // IsReal w})).comp (RingHom.fst _ _))
  else (Pi.evalRingHom _ (⟨w, not_isReal_iff_isComplex.1 hw⟩ : {w // IsComplex w})).comp
    (RingHom.snd _ _)

omit [NumberField K] [Fintype ι] in
private theorem normAtPlace_eq_norm_placeHom (w : InfinitePlace K) (x : mixedSpace K) :
    normAtPlace w x = ‖placeHom w x‖ := by
  by_cases hw : IsReal w
  · simp [placeHom, hw, normAtPlace_apply_of_isReal hw]
  · simp [placeHom, hw, normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.1 hw)]

omit [NumberField K] [Fintype ι] in
private theorem placeHom_mixedEmbedding (w : InfinitePlace K) (x : K) :
    placeHom w (mixedEmbedding K x) = w.embedding x := by
  by_cases hw : IsReal w
  · simp [placeHom, hw]
  · simp [placeHom, hw]


private noncomputable def assemble (f : InfinitePlace K → K) : mixedSpace K :=
  (fun w ↦ embedding_of_isReal w.2 (f w.1), fun w ↦ w.1.embedding (f w.1))

omit [NumberField K] [Fintype ι] in
private theorem placeHom_assemble (w : InfinitePlace K) (f : InfinitePlace K → K) :
    placeHom w (assemble f) = w.embedding (f w) := by
  by_cases hw : IsReal w
  · simp [placeHom, hw, assemble]
  · simp [placeHom, hw, assemble]


private def mixedBox (r : InfinitePlace K → ℝ) : Set (mixedSpace K) :=
  {x | ∀ w, normAtPlace w x ≤ r w}

omit [NumberField K] [Fintype ι] in
private theorem mixedBox_eq (r : InfinitePlace K → ℝ) :
    mixedBox r = (Set.univ.pi fun w : {w // IsReal w} ↦ Metric.closedBall 0 (r w.1)) ×ˢ
      (Set.univ.pi fun w : {w // IsComplex w} ↦ Metric.closedBall 0 (r w.1)) := by
  ext x
  simp only [mixedBox, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
    mem_closedBall_zero_iff]
  refine ⟨fun h ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩, fun ⟨h1, h2⟩ w ↦ ?_⟩
  · simpa [normAtPlace_apply_of_isReal w.2] using h w.1
  · simpa [normAtPlace_apply_of_isComplex w.2] using h w.1
  · rcases isReal_or_isComplex w with hw | hw
    · rw [normAtPlace_apply_of_isReal hw]; exact h1 ⟨w, hw⟩
    · rw [normAtPlace_apply_of_isComplex hw]; exact h2 ⟨w, hw⟩

open scoped Classical in
private theorem volume_mixedBox (r : InfinitePlace K → ℝ) (hr : ∀ w, 0 ≤ r w) :
    volume (mixedBox r) = ENNReal.ofReal (2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K *
      ∏ w, r w ^ w.mult) := by
  rw [mixedBox_eq, Measure.volume_eq_prod, Measure.prod_prod, volume_pi, Measure.pi_pi, volume_pi,
    Measure.pi_pi]
  simp_rw [Real.volume_closedBall, Complex.volume_closedBall]
  rw [prod_eq_prod_mul_prod]
  simp_rw [mult_isReal, mult_isComplex, pow_one]
  have hπ : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  simp_rw [hπ, ← ENNReal.ofReal_pow (hr _), ← ENNReal.ofReal_mul (pow_nonneg (hr _) 2)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ mul_nonneg zero_le_two (hr _)),
    ← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ mul_nonneg (pow_nonneg (hr _) 2) Real.pi_pos.le),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ ↦ mul_nonneg zero_le_two (hr _))]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ]
  simp only [nrRealPlaces, nrComplexPlaces]
  ring

open scoped Classical in

theorem volume_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ w : InfinitePlace K, LinearIndependent K (L w.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q : ℝ} (hQ : 0 < Q) :
    volume (approxBody L c Q) = ENNReal.ofReal (2 ^ (nrRealPlaces K * Fintype.card ι) *
      Real.pi ^ (nrComplexPlaces K * Fintype.card ι) *
      ∏ w : InfinitePlace K,
        ((w (LinearMap.det (LinearMap.pi (L w.1))))⁻¹ * ∏ i, Q ^ c w.1 i) ^ w.mult) := by
  set A : Matrix ι ι (mixedSpace K) :=
    Matrix.of fun i j ↦ assemble fun w ↦ L w.1 i (Pi.basisFun K ι j) with hA
  set T : (ι → mixedSpace K) →ₗ[ℝ] (ι → mixedSpace K) :=
    (Matrix.toLin' A).restrictScalars ℝ with hT
  have hB : approxBody L c Q = T ⁻¹' (Set.univ.pi fun i ↦ mixedBox fun w ↦ Q ^ c w.1 i) := by
    ext z
    have key : ∀ (w : InfinitePlace K) i,
        normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j)
          = normAtPlace w (T z i) := by
      intro w i
      rw [normAtPlace_eq_norm_placeHom, normAtPlace_eq_norm_placeHom, hT,
        LinearMap.restrictScalars_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        map_sum, map_sum]
      simp_rw [map_mul, placeHom_mixedEmbedding, hA, Matrix.of_apply, placeHom_assemble]
    simp only [approxBody, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_implies, mixedBox, key]
    exact forall_comm
  set M : InfinitePlace K → Matrix ι ι K :=
    fun w ↦ Matrix.of fun i j ↦ L w.1 i (Pi.basisFun K ι j) with hM
  have hMdet : ∀ w, (M w).det = LinearMap.det (LinearMap.pi (L w.1)) := fun w ↦ by
    rw [← LinearMap.det_toMatrix']
    congr 1
  have hdetA : ∀ w, placeHom w A.det = w.embedding (M w).det := fun w ↦ by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, hA, hM, placeHom_assemble]
  have hdetT : LinearMap.det T = Algebra.norm ℝ A.det := by
    rw [hT, LinearMap.det_restrictScalars, LinearMap.det_toLin']
  have habsT : |LinearMap.det T| =
      ∏ w : InfinitePlace K, (w (LinearMap.det (LinearMap.pi (L w.1)))) ^ w.mult := by
    rw [hdetT, mixedEmbedding.abs_algebraNorm_eq_norm, mixedEmbedding.norm_apply]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_eq_norm_placeHom, hdetA, InfinitePlace.norm_embedding_eq, hMdet]
  have hdet0 : LinearMap.det T ≠ 0 := by
    intro h
    have h0 := habsT
    rw [h, abs_zero, eq_comm, Finset.prod_eq_zero_iff] at h0
    obtain ⟨w, -, hw⟩ := h0
    have hw' := pow_eq_zero_iff (n := w.mult) mult_pos.ne' |>.1 hw
    exact LinearMap.det_pi_ne_zero (hL w) ((w.pos_iff.not_left).1 (by rw [hw']; simp))
  rw [hB, Measure.addHaar_preimage_linearMap _ hdet0, volume_pi_pi]
  simp_rw [volume_mixedBox _ (fun w ↦ (Real.rpow_pos_of_pos hQ _).le)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_inv, habsT]
  have h1 : ∏ i : ι, 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K *
      ∏ w : InfinitePlace K, (Q ^ c w.1 i) ^ w.mult
      = 2 ^ (nrRealPlaces K * Fintype.card ι) * Real.pi ^ (nrComplexPlaces K * Fintype.card ι) *
        ∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, ← pow_mul, ← pow_mul, Finset.prod_comm]
    simp_rw [Finset.prod_pow]
  have h2 : ∏ w : InfinitePlace K,
      ((w (LinearMap.det (LinearMap.pi (L w.1))))⁻¹ * ∏ i, Q ^ c w.1 i) ^ w.mult
      = (∏ w : InfinitePlace K, (w (LinearMap.det (LinearMap.pi (L w.1)))) ^ w.mult)⁻¹ *
        ∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, inv_pow, Finset.prod_inv_distrib]
  rw [h1, h2]
  ring

end Volume

section Ratio

open MeasureTheory



theorem rpow_approxWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q : ℝ} (hQ : 0 < Q) :
    Q ^ approxWeight Sfin c = (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
      ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i := by
  rw [approxWeight, Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_sum_of_pos hQ]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [mul_comm, Real.rpow_mul_natCast hQ.le, Real.rpow_sum_of_pos hQ]
  · exact Finset.prod_congr rfl fun v _ ↦ Real.rpow_sum_of_pos hQ _ _

open scoped Classical in

noncomputable def approxConst (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) : ℝ :=
  2 ^ (nrRealPlaces K * Fintype.card ι) * Real.pi ^ (nrComplexPlaces K * Fintype.card ι) /
    (ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι *
      (∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult) *
      ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))))

open scoped Classical in

private theorem volume_div_covolume_eq {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) =
      approxConst Sfin L * (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
        ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) := by
  have hdInf : ∀ w : InfinitePlace K, 0 < w (LinearMap.det (LinearMap.pi (L w.1))) := fun w ↦
    w.pos_iff.2 (LinearMap.det_pi_ne_zero (hLInf w))
  have hdFin : ∀ v ∈ Sfin, 0 < v (LinearMap.det (LinearMap.pi (L v.1))) := fun v hv ↦
    FinitePlace.pos_iff.2 (LinearMap.det_pi_ne_zero (hLFin v hv))
  have ha : ∀ (v : FinitePlace K) i, 0 < v.floorValue (Q ^ c v.1 i) := fun v i ↦
    v.floorValue_pos _
  have hO : 0 < ZLattice.covolume (mixedEmbedding.integerLattice K) :=
    ZLattice.covolume_pos _ _
  rw [volume_approxBody hLInf c hQ, ENNReal.toReal_ofReal (by
      refine mul_nonneg (by positivity) (Finset.prod_nonneg fun w _ ↦ pow_nonneg (mul_nonneg
        (inv_nonneg.2 (hdInf w).le) (Finset.prod_nonneg fun i _ ↦
          (Real.rpow_pos_of_pos hQ _).le)) _)),
    covolume_approxLattice hLFin c hQ, approxConst]
  simp_rw [mul_pow, Finset.prod_mul_distrib, inv_pow, Finset.prod_inv_distrib]
  have h1 : ∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ ↦ (pow_pos (hdInf w) _).ne'
  have h2 : ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v hv ↦ (hdFin v hv).ne'
  have h3 : ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ ↦ Finset.prod_ne_zero_iff.2 fun i _ ↦ (ha v i).ne'
  field_simp

open scoped Classical in

theorem approxConst_pos {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) : 0 < approxConst Sfin L := by
  have hdInf : ∀ w : InfinitePlace K, 0 < w (LinearMap.det (LinearMap.pi (L w.1))) := fun w ↦
    w.pos_iff.2 (LinearMap.det_pi_ne_zero (hLInf w))
  have hdFin : ∀ v ∈ Sfin, 0 < v (LinearMap.det (LinearMap.pi (L v.1))) := fun v hv ↦
    FinitePlace.pos_iff.2 (LinearMap.det_pi_ne_zero (hLFin v hv))
  have hO : 0 < ZLattice.covolume (mixedEmbedding.integerLattice K) :=
    ZLattice.covolume_pos _ _
  unfold approxConst
  refine div_pos (by positivity) (mul_pos (mul_pos (pow_pos hO _)
    (Finset.prod_pos fun w _ ↦ pow_pos (hdInf w) _)) (Finset.prod_pos hdFin))

open scoped Classical in

theorem volume_div_covolume_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) ≤
      approxConst Sfin L * Q ^ approxWeight Sfin c := by
  rw [volume_div_covolume_eq hLInf hLFin c hQ, rpow_approxWeight _ _ hQ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun v _ ↦ Finset.prod_nonneg fun i _ ↦
    (v.floorValue_pos _).le) fun v _ ↦ Finset.prod_le_prod (fun i _ ↦ (v.floorValue_pos _).le)
      fun i _ ↦ v.floorValue_le (Real.rpow_pos_of_pos hQ _)) ?_
  exact mul_nonneg (approxConst_pos hLInf hLFin).le (Finset.prod_nonneg fun w _ ↦ pow_nonneg
    (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le) _)

open scoped Classical in

theorem le_volume_div_covolume {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    approxConst Sfin L *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
        Q ^ approxWeight Sfin c ≤
      (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) := by
  rw [volume_div_covolume_eq hLInf hLFin c hQ, rpow_approxWeight _ _ hQ]
  have hN : ∀ v : FinitePlace K, 0 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v ↦
    zero_lt_one.trans v.one_lt_absNorm
  have hle : (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
      ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i ≤ ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun v _ ↦ mul_nonneg (inv_nonneg.2 (pow_pos (hN v) _).le)
      (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le)) fun v _ ↦ ?_
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun i _ ↦ mul_nonneg (inv_nonneg.2 (hN v).le)
      (Real.rpow_pos_of_pos hQ _).le) fun i _ ↦ ?_
    rw [inv_mul_le_iff₀ (hN v)]
    exact (v.lt_mul_floorValue (Real.rpow_pos_of_pos hQ _)).le
  calc approxConst Sfin L *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
        ((∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) * ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i)
      = approxConst Sfin L * (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
          ((∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
            ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (mul_nonneg (approxConst_pos hLInf hLFin).le
        (Finset.prod_nonneg fun w _ ↦ pow_nonneg
          (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le) _))

end Ratio



open MeasureTheory









end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/FieldMinima.lean
section




section

open _root_.Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

open scoped Pointwise Topology

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}


theorem linearIndependent_pi [Finite ι] {κ : Type*} {x : κ → ι → K}
    (hx : LinearIndependent ℚ x) : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (x k j)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set P := Pi.basis fun _ : ι ↦ latticeBasis K
  set Q := Pi.basis fun _ : ι ↦ integralBasis K
  have hc : LinearIndependent ℚ (fun k ↦ Q.equivFun (x k)) :=
    hx.map' Q.equivFun.toLinearMap Q.equivFun.ker
  have hR := (linearIndependent_algebraMap_comp_iff (S := ℝ)).2 hc
  refine LinearIndependent.of_comp P.equivFun.toLinearMap ?_
  convert hR using 1
  ext k ⟨j, r⟩
  simp [P, Q, latticeBasis_repr_apply]
  rfl


theorem finrank_pi [Fintype ι] : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι := by
  rw [Module.finrank_pi_fintype, mixedEmbedding.finrank, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

end NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*}


noncomputable def successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    (B : Set (ι → mixedSpace K)) (i : ℕ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
    (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧ LinearIndependent K x}

variable {Λ : Submodule (𝓞 K) (ι → K)} {B : Set (ι → mixedSpace K)} {i : ℕ}


theorem successiveMinimum_le {t : ℝ} (ht : 0 < t) {x : Fin (i + 1) → ι → K}
    (hx : ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B)
    (hind : LinearIndependent K x) : successiveMinimum Λ B i ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨ht, x, hx, hind⟩


theorem successiveMinimum_nonneg (Λ : Submodule (𝓞 K) (ι → K)) (B : Set (ι → mixedSpace K))
    (i : ℕ) : 0 ≤ successiveMinimum Λ B i :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le



variable [NumberField K]

variable (K) in

noncomputable def integralBasisHouse : ℝ :=
  ⨆ r, house (integralBasis K r)


theorem house_integralBasis_le (r : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    house (integralBasis K r) ≤ integralBasisHouse K :=
  le_ciSup (f := fun r ↦ house (integralBasis K r)) (Set.finite_range _).bddAbove r


theorem apply_integralBasis_le (w : InfinitePlace K) (r : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    w (integralBasis K r) ≤ integralBasisHouse K := by
  rw [← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (house_integralBasis_le r)

variable (K) in

theorem one_le_integralBasisHouse : 1 ≤ integralBasisHouse K := by
  obtain ⟨r⟩ := (integralBasis K).index_nonempty
  refine le_trans ?_ (house_integralBasis_le r)
  refine one_le_house_of_isIntegral ?_ ((integralBasis K).ne_zero r)
  rw [integralBasis_apply]
  exact (RingOfIntegers.basis K r).isIntegral_coe


private noncomputable def embedQ : (ι → K) →ₗ[ℚ] (ι → mixedSpace K) :=
  LinearMap.pi fun j ↦ (mixedEmbedding K).toRatAlgHom.toLinearMap ∘ₗ LinearMap.proj j

private theorem embedQ_apply (x : ι → K) :
    (embedQ x : ι → mixedSpace K) = fun j ↦ mixedEmbedding K (x j) := rfl


private theorem exists_linearIndependent_comp {m : ℕ} {u : Fin (finrank ℚ K * m) → ι → K}
    (h : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (u k j))) :
    ∃ s : Fin m → Fin (finrank ℚ K * m), LinearIndependent K (u ∘ s) ∧
      ∀ j, (s j).val ≤ finrank ℚ K * j.val := by
  have h' : LinearIndependent ℝ (embedQ ∘ u) := by
    have : (embedQ ∘ u : Fin _ → ι → mixedSpace K) = fun k j ↦ mixedEmbedding K (u k j) :=
      _root_.funext fun k ↦ embedQ_apply (u k)
    rw [this]
    exact h
  exact LinearIndependent.exists_linearIndependent_comp_finrank_mul (F := ℚ) (E := ℝ) (K := K)
    (V := ι → K) (W := ι → mixedSpace K) embedQ h'

section Lattice

variable [Fintype ι]

open scoped Classical in

private theorem exists_extraction (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    ∃ y : Fin (Fintype.card ι) → ι → K, LinearIndependent K y ∧ ∀ k, y k ∈ Λ ∧
      gauge B (fun j ↦ mixedEmbedding K (y k j)) ≤
        ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * k) := by
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMinimum Λ.mixedImage hB₀ hB₁ hB₂ hB₃
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  choose u huΛ hu using fun j ↦ Submodule.mem_mixedImage.1 (hvL j)
  set u' : Fin (finrank ℚ K * Fintype.card ι) → ι → K := fun j ↦ u (Fin.cast hdim.symm j)
  have hu' : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (u' k j)) := by
    have : (fun k j ↦ mixedEmbedding K (u' k j)) = v ∘ Fin.cast hdim.symm := by
      ext j : 1
      simp only [Function.comp_apply, u', hu]
    rw [this]
    exact hvind.comp _ (Fin.cast_injective _)
  obtain ⟨s, hsind, hsle⟩ := exists_linearIndependent_comp hu'
  refine ⟨u' ∘ s, hsind, fun k ↦ ⟨huΛ _, ?_⟩⟩
  have hk : finrank ℚ K * k < finrank ℝ (ι → mixedSpace K) := by
    rw [hdim]
    exact Nat.mul_lt_mul_of_pos_left k.isLt Module.finrank_pos
  calc gauge B (fun j ↦ mixedEmbedding K ((u' ∘ s) k j))
      = ZLattice.successiveMinimum Λ.mixedImage B (Fin.cast hdim.symm (s k)) := by
        rw [← hvg, ← hu]; rfl
    _ ≤ ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * k) :=
        ZLattice.successiveMinimum_le_of_le (by simpa using hsle k) hk hB₀ hB₁ hB₂

open scoped Classical in

private theorem exists_mem_admissible (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    ∃ t : ℝ, 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧ LinearIndependent K x := by
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨y, hyind, hy⟩ := exists_extraction Λ hB₀ hB₁ hB₂ hB₃
  set x : Fin (i + 1) → ι → K := fun k ↦ y (Fin.castLE hi k)
  set t : ℝ := 1 + ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j))
  have hlt : ∀ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) < t := fun k ↦ by
    have : gauge B (fun j ↦ mixedEmbedding K (x k j)) ≤
        ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) :=
      Finset.single_le_sum (f := fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j)))
        (fun k _ ↦ gauge_nonneg _) (Finset.mem_univ k)
    linarith
  refine ⟨t, ?_, x, fun k ↦ ⟨(hy _).1, mem_smul_of_gauge_lt hB₀ h₀ (hlt k)⟩, ?_⟩
  · have : (0 : ℝ) ≤ ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) :=
      Finset.sum_nonneg fun k _ ↦ gauge_nonneg _
    linarith
  · exact hyind.comp _ (Fin.castLE_injective hi)

open scoped Classical in

theorem le_successiveMinimum (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) (hi : i < Fintype.card ι)
    {c : ℝ} (H : ∀ t : ℝ, 0 < t → ∀ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) → LinearIndependent K x →
        c ≤ t) :
    c ≤ successiveMinimum Λ B i :=
  le_csInf (exists_mem_admissible Λ hB₀ hB₁ hB₂ hB₃ hi) fun _ ht ↦
    H _ ht.1 _ ht.2.choose_spec.1 ht.2.choose_spec.2

open scoped Classical in

theorem successiveMinimum_le_of_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    {j : ℕ} (hij : i ≤ j) (hj : j < Fintype.card ι) :
    successiveMinimum Λ B i ≤ successiveMinimum Λ B j := by
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hj fun t ht x hx hind ↦ ?_
  have hle : i + 1 ≤ j + 1 := by omega
  exact successiveMinimum_le ht (x := fun k ↦ x (k.castLE hle)) (fun k ↦ hx _)
    (hind.comp _ (Fin.castLE_injective hle))

open scoped Classical in

theorem successiveMinimum_mixedImage_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    ZLattice.successiveMinimum Λ.mixedImage B i ≤ successiveMinimum Λ B i := by
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hi fun t ht x hx hind ↦ ?_
  exact ZLattice.successiveMinimum_le ht (v := fun k j ↦ mixedEmbedding K (x k j))
    (fun k ↦ ⟨(hx k).2, Submodule.mem_mixedImage.2 ⟨x k, (hx k).1, rfl⟩⟩)
    (mixedEmbedding.linearIndependent_pi (hind.restrict_scalars' ℚ))

open scoped Classical in

theorem successiveMinimum_pos (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) : 0 < successiveMinimum Λ B i := by
  have hi' : i < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    nlinarith [Module.finrank_pos (R := ℚ) (M := K)]
  exact (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ hi').trans_le
    (successiveMinimum_mixedImage_le Λ hB₀ hB₁ hB₂ hB₃ hi)

open scoped Classical in

theorem successiveMinimum_le_successiveMinimum_mixedImage (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    successiveMinimum Λ B i ≤ ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * i) := by
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨y, hyind, hy⟩ := exists_extraction Λ hB₀ hB₁ hB₂ hB₃
  have hdi : finrank ℚ K * i < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    exact Nat.mul_lt_mul_of_pos_left hi Module.finrank_pos
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  have htpos : 0 < t := (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ hdi).trans ht
  refine successiveMinimum_le htpos (x := fun k ↦ y (Fin.castLE hi k)) (fun k ↦ ⟨(hy _).1, ?_⟩)
    (hyind.comp _ (Fin.castLE_injective hi))
  refine mem_smul_of_gauge_lt hB₀ h₀ (lt_of_le_of_lt ((hy _).2.trans ?_) ht)
  refine ZLattice.successiveMinimum_le_of_le ?_ hdi hB₀ hB₁ hB₂
  have : (Fin.castLE hi k : ℕ) ≤ i := by simpa using Nat.lt_succ_iff.1 k.isLt
  exact Nat.mul_le_mul_left _ this

open scoped Classical in

theorem successiveMinimum_mixedImage_le_mul (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) →
      (fun j ↦ a * z j) ∈ B) (hi : i < Fintype.card ι) :
    ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * (i + 1) - 1) ≤
      integralBasisHouse K * successiveMinimum Λ B i := by
  set c := integralBasisHouse K with hc
  have hc0 : 0 < c := zero_lt_one.trans_le (one_le_integralBasisHouse K)
  rw [← div_le_iff₀' hc0]
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hi fun t ht x hx hind ↦ ?_
  rw [div_le_iff₀' hc0]
  set ω := integralBasis K
  set y : Free.ChooseBasisIndex ℤ (𝓞 K) × Fin (i + 1) → ι → K := fun p ↦ ω p.1 • x p.2
  have hyind : LinearIndependent ℚ y := linearIndependent_smul ω.linearIndependent hind
  have hcard : Fintype.card (Fin (finrank ℚ K * (i + 1) - 1 + 1)) =
      Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K) × Fin (i + 1)) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, ← finrank_eq_card_basis ω]
    have : 1 ≤ finrank ℚ K * (i + 1) := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero Module.finrank_pos.ne' (Nat.succ_ne_zero i))
    omega
  set e := Fintype.equivOfCardEq hcard
  refine ZLattice.successiveMinimum_le (mul_pos hc0 ht)
    (v := fun m j ↦ mixedEmbedding K (y (e m) j)) (fun m ↦ ⟨?_, ?_⟩)
    ((mixedEmbedding.linearIndependent_pi hyind).comp _ e.injective)
  · obtain ⟨z, hz, hzx⟩ := (hx (e m).2).2
    set a : mixedSpace K := c⁻¹ • mixedEmbedding K (ω (e m).1)
    have ha : ∀ w, normAtPlace w a ≤ 1 := fun w ↦ by
      rw [normAtPlace_smul, normAtPlace_apply, abs_of_pos (inv_pos.2 hc0), inv_mul_le_one₀ hc0]
      exact apply_integralBasis_le w _
    have heq : (fun j ↦ mixedEmbedding K (y (e m) j)) = (c * t) • fun j ↦ a * z j := by
      ext1 j
      have hzj := congrFun hzx j
      simp only [Pi.smul_apply] at hzj
      simp only [y, a, Pi.smul_apply, smul_eq_mul, map_mul, ← hzj, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [mul_comm c t, mul_assoc, mul_inv_cancel₀ hc0.ne', mul_one]
    rw [heq]
    exact Set.smul_mem_smul_set (hBbal z hz a ha)
  · refine Submodule.mem_mixedImage.2 ⟨y (e m), ?_, rfl⟩
    have : y (e m) = (RingOfIntegers.basis K (e m).1) • x (e m).2 := by
      simp only [y, ω, integralBasis_apply, algebraMap_smul]
    rw [this]
    exact Λ.smul_mem _ (hx _).1

omit [Fintype ι] in
open scoped Classical in

theorem finite_setOf_mem_of_isBounded [Finite ι] (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] (hB₃ : Bornology.IsBounded B) :
    {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}.Finite := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : (B ∩ (Λ.mixedImage : Set (ι → mixedSpace K))).Finite := by
    refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hB₃ ?_
    have : DiscreteTopology Λ.mixedImage.toAddSubgroup :=
      inferInstanceAs (DiscreteTopology Λ.mixedImage)
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discrete
  refine (hfin.preimage ?_).subset fun x hx ↦ ⟨hx.2, Submodule.mem_mixedImage.2 ⟨x, hx.1, rfl⟩⟩
  intro x _ y _ hxy
  funext j
  exact mixedEmbedding_injective K (congrFun hxy j)

open scoped Classical in

private theorem exists_mem_smul_successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) (hi : i < Fintype.card ι) :
    ∃ x : Fin (i + 1) → ι → K, LinearIndependent K x ∧ ∀ k, x k ∈ Λ ∧
      (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B i • B := by
  set m := successiveMinimum Λ B i with hmdef
  have hm : 0 < m := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ hi
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  have hne := exists_mem_admissible Λ hB₀ hB₁ hB₂ hB₃ hi
  set T := m + 1
  have hmono : ∀ {t : ℝ}, 0 < t → t ≤ T → t • B ⊆ T • B := fun ht htT ↦
    hbal.smul_mono (by rw [Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by linarith)]; exact htT)
  set F := {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ T • B}
  set S : Set (Fin (i + 1) → ι → K) := {x | (∀ k, x k ∈ F) ∧ LinearIndependent K x}
  have hSfin : S.Finite :=
    (Set.Finite.pi fun _ ↦ finite_setOf_mem_of_isBounded Λ (hB₃.smul₀ T)).subset fun x hx ↦
      Set.mem_univ_pi.2 hx.1
  set g : (Fin (i + 1) → ι → K) → ℝ := fun x ↦
    Finset.univ.sup' Finset.univ_nonempty fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j))
  have hSne : S.Nonempty := by
    obtain ⟨t₀, ⟨ht₀, y, hy, hyind⟩, ht₀T⟩ := exists_lt_of_csInf_lt hne (lt_add_one m)
    exact ⟨y, fun k ↦ ⟨(hy k).1, hmono ht₀ ht₀T.le (hy k).2⟩, hyind⟩
  obtain ⟨x, hxS, hxmin⟩ := Set.exists_min_image S g hSfin hSne
  have hgx : g x ≤ m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ⟨ht, y, hy, hyind⟩, htlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_min hcon (lt_add_one m))
    have hyS : y ∈ S :=
      ⟨fun k ↦ ⟨(hy k).1, hmono ht (htlt.le.trans (min_le_right _ _)) (hy k).2⟩, hyind⟩
    have hgy : g y ≤ t := Finset.sup'_le _ _ fun k _ ↦ gauge_le_of_mem ht.le (hy k).2
    linarith [hxmin y hyS, min_le_left (g x) T]
  refine ⟨x, hxS.2, fun k ↦ ⟨(hxS.1 k).1, ?_⟩⟩
  rw [← gauge_le_iff_mem_smul hB₀ hB₄ h₀ hm]
  exact (Finset.le_sup' (fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j)))
    (Finset.mem_univ k)).trans hgx

open scoped Classical in

theorem exists_linearIndependent_mem_smul_successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) :
    ∃ x : Fin (Fintype.card ι) → ι → K, LinearIndependent K x ∧ ∀ k, x k ∈ Λ ∧
      (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B := by
  suffices H : ∀ m ≤ Fintype.card ι, ∃ x : Fin m → ι → K, LinearIndependent K x ∧
      ∀ k : Fin m, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B from
    H _ le_rfl
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨Fin.elim0, linearIndependent_empty_type, fun k ↦ k.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨x, hxind, hx⟩ := ih (by omega)
    obtain ⟨y, hyind, hy⟩ :=
      exists_mem_smul_successiveMinimum (i := m) Λ hB₀ hB₁ hB₂ hB₃ hB₄ (by omega)
    have hex : ∃ j, y j ∉ Submodule.span K (Set.range x) := by
      by_contra hcon
      push Not at hcon
      have hle : Submodule.span K (Set.range y) ≤ Submodule.span K (Set.range x) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 hcon)
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hyind, Fintype.card_fin] at h1
      have h2 : finrank K (Submodule.span K (Set.range x)) ≤ Fintype.card (Fin m) :=
        finrank_range_le_card (R := K) x
      rw [Fintype.card_fin] at h2
      omega
    obtain ⟨j, hj⟩ := hex
    refine ⟨Fin.snoc x (y j), linearIndependent_finSnoc.2 ⟨hxind, hj⟩, Fin.lastCases ?_ fun k ↦ ?_⟩
    · simpa using hy j
    · simpa using hx k

end Lattice

end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/FieldMinkowski.lean
section




section

open _root_.Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {B : Set (ι → mixedSpace K)}

section Minkowski


private theorem prod_range_mul_le_prod_pow {f g : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hg0 : ∀ j, 0 ≤ g j) (d : ℕ) :
    ∀ k, (∀ j r, j < k → r < d → f (d * j + r) ≤ g j) →
      ∏ i ∈ Finset.range (d * k), f i ≤ ∏ j ∈ Finset.range k, g j ^ d := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    rw [Nat.mul_succ, Finset.prod_range_add, Finset.prod_range_succ]
    refine mul_le_mul (ih fun j r hj hr ↦ h j r (by omega) hr) ?_
      (Finset.prod_nonneg fun i _ ↦ hf0 _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hg0 j) d)
    calc ∏ r ∈ Finset.range d, f (d * k + r) ≤ ∏ _r ∈ Finset.range d, g k :=
          Finset.prod_le_prod (fun r _ ↦ hf0 _) fun r hr ↦
            h k r (by omega) (Finset.mem_range.1 hr)
      _ = g k ^ d := by rw [Finset.prod_const, Finset.card_range]

open scoped Classical in

private theorem zlattice_successiveMinimum_nonneg (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (i : ℕ) : 0 ≤ ZLattice.successiveMinimum Λ.mixedImage B i := by
  rcases lt_or_ge i (finrank ℝ (ι → mixedSpace K)) with h | h
  · exact (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ h).le
  · exact (ZLattice.successiveMinimum_eq_zero_of_le Λ.mixedImage B h).ge

open scoped Classical in

theorem prod_successiveMinimum_pow_mul_measure_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K)) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K *
        (μ B).toReal ≤
      2 ^ (finrank ℚ K * Fintype.card ι) * ZLattice.covolume Λ.mixedImage μ := by
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  have hAH := ZLattice.prod_successiveMinimum_mul_measure_le Λ.mixedImage μ hB₀ hB₁ hB₂ hB₃
  rw [hdim] at hAH
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg) hAH
  rw [← Finset.prod_pow]
  refine le_trans ?_ (Finset.prod_pow_le_prod_range
    (f := ZLattice.successiveMinimum Λ.mixedImage B) (N := finrank ℚ K * Fintype.card ι)
    (zlattice_successiveMinimum_nonneg Λ hB₀ hB₁ hB₂ hB₃)
    (fun i j hij hj ↦ ZLattice.successiveMinimum_le_of_le hij (hdim ▸ hj) hB₀ hB₁ hB₂)
    (finrank ℚ K) (Fintype.card ι) le_rfl)
  exact Finset.prod_le_prod (fun i _ ↦ pow_nonneg (successiveMinimum_nonneg _ _ _) _)
    fun i hi ↦ pow_le_pow_left₀ (successiveMinimum_nonneg _ _ _)
      (successiveMinimum_le_successiveMinimum_mixedImage Λ hB₀ hB₁ hB₂ hB₃
        (Finset.mem_range.1 hi)) _

open scoped Classical in

theorem covolume_le_prod_successiveMinimum_pow_mul_measure (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K)) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) →
      (fun j ↦ a * z j) ∈ B) :
    2 ^ (finrank ℚ K * Fintype.card ι) / (finrank ℚ K * Fintype.card ι).factorial *
        ZLattice.covolume Λ.mixedImage μ ≤
      integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) *
        (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K *
          (μ B).toReal := by
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  set c := integralBasisHouse K
  have hc0 : 0 ≤ c := zero_le_one.trans (one_le_integralBasisHouse K)
  have hAH := ZLattice.covolume_le_prod_successiveMinimum_mul_measure Λ.mixedImage μ hB₀ hB₁ hB₂
    hB₃
  rw [hdim] at hAH
  refine hAH.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  calc ∏ i ∈ Finset.range (finrank ℚ K * Fintype.card ι),
        ZLattice.successiveMinimum Λ.mixedImage B i
      ≤ ∏ j ∈ Finset.range (Fintype.card ι), (c * successiveMinimum Λ B j) ^ finrank ℚ K := by
        refine prod_range_mul_le_prod_pow (zlattice_successiveMinimum_nonneg Λ hB₀ hB₁ hB₂ hB₃)
          (fun j ↦ mul_nonneg hc0 (successiveMinimum_nonneg _ _ _)) _ _ fun j r hj hr ↦ ?_
        refine le_trans ?_ (successiveMinimum_mixedImage_le_mul Λ hB₀ hB₁ hB₂ hB₃ hBbal hj)
        refine ZLattice.successiveMinimum_le_of_le ?_ ?_ hB₀ hB₁ hB₂
        · rw [Nat.mul_succ]; omega
        · rw [hdim]
          exact lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos Module.finrank_pos j.succ_pos) one_pos)
            (Nat.mul_le_mul_left _ hj)
    _ = c ^ (finrank ℚ K * Fintype.card ι) *
          (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K := by
        rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          mul_pow, ← pow_mul, mul_comm (Fintype.card ι)]

end Minkowski

section Approximation

open scoped Classical in

theorem prod_successiveMinimum_approx_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K ≤
      2 ^ (finrank ℚ K * Fintype.card ι) *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
          approxConst Sfin L * Q ^ (-approxWeight Sfin c) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hup := prod_successiveMinimum_pow_mul_measure_le (approxModule Sfin L c Q) volume
    (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q)
  have hratio := le_volume_div_covolume hLInf hLFin c hQ
  set V := (volume (approxBody L c Q)).toReal
  set C := ZLattice.covolume (approxLattice Sfin L c Q)
  set P := ∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι
  have hC : 0 < C := ZLattice.covolume_pos _ _
  have hP : 0 < P := Finset.prod_pos fun v _ ↦ pow_pos (zero_lt_one.trans v.one_lt_absNorm) _
  have hA := approxConst_pos hLInf hLFin
  have hQw : 0 < Q ^ approxWeight Sfin c := Real.rpow_pos_of_pos hQ _
  have hV : 0 < V := by
    have : 0 < approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c := by positivity
    exact (div_pos_iff_of_pos_right hC).1 (this.trans_le hratio)
  rw [Real.rpow_neg hQ.le]
  have h1 : (∏ i ∈ Finset.range (Fintype.card ι),
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K ≤
        2 ^ (finrank ℚ K * Fintype.card ι) * C / V := (le_div_iff₀ hV).2 hup
  refine h1.trans ?_
  have h2 : C / V ≤ (approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c)⁻¹ := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hratio
  calc 2 ^ (finrank ℚ K * Fintype.card ι) * C / V
      = 2 ^ (finrank ℚ K * Fintype.card ι) * (C / V) := by ring
    _ ≤ 2 ^ (finrank ℚ K * Fintype.card ι) *
        (approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c)⁻¹ :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

open scoped Classical in

theorem le_prod_successiveMinimum_approx {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    2 ^ (finrank ℚ K * Fintype.card ι) / ((finrank ℚ K * Fintype.card ι).factorial *
        integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L) *
        Q ^ (-approxWeight Sfin c) ≤
      (∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hlow := covolume_le_prod_successiveMinimum_pow_mul_measure (approxModule Sfin L c Q) volume
    (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) fun z hz a ha ↦ mul_mem_approxBody hz ha
  have hratio := volume_div_covolume_le hLInf hLFin c hQ
  set V := (volume (approxBody L c Q)).toReal
  set C := ZLattice.covolume (approxLattice Sfin L c Q)
  set D := finrank ℚ K * Fintype.card ι
  set h := integralBasisHouse K
  set M := (∏ i ∈ Finset.range (Fintype.card ι),
    successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K
  have hC : 0 < C := ZLattice.covolume_pos _ _
  have hA := approxConst_pos hLInf hLFin
  have hQw : 0 < Q ^ approxWeight Sfin c := Real.rpow_pos_of_pos hQ _
  have hh : 0 < h := zero_lt_one.trans_le (one_le_integralBasisHouse K)
  have hDf : (0 : ℝ) < D.factorial := by exact_mod_cast D.factorial_pos
  have hM : 0 ≤ M := pow_nonneg (Finset.prod_nonneg fun i _ ↦ successiveMinimum_nonneg _ _ _) _
  rw [Real.rpow_neg hQ.le]
  have hV' : V ≤ approxConst Sfin L * Q ^ approxWeight Sfin c * C := (div_le_iff₀ hC).1 hratio
  have key : 2 ^ D / D.factorial * C ≤
      h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c * C) :=
    hlow.trans (mul_le_mul_of_nonneg_left hV' (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ hDf] at key
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hkey : 2 ^ D * C ≤
      (h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c) * D.factorial) * C := by
    nlinarith
  have hkey' := le_of_mul_le_mul_right hkey hC
  calc 2 ^ D * (Q ^ approxWeight Sfin c)⁻¹
      ≤ (h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c) * D.factorial) *
          (Q ^ approxWeight Sfin c)⁻¹ :=
        mul_le_mul_of_nonneg_right hkey' (by positivity)
    _ = M * (D.factorial * h ^ D * approxConst Sfin L) := by field_simp

end Approximation















end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/ApproximationRank.lean
section




section

open _root_.Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Filter

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}



variable [Fintype ι]

section Minima

variable {B : Set (ι → mixedSpace K)} {i : ℕ}

open scoped Classical in

theorem successiveMinimum_le_one_iff (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) (hi : i < Fintype.card ι) :
    successiveMinimum Λ B i ≤ 1 ↔
      i < finrank K (Submodule.span K {x | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}) := by
  set S := {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  constructor
  · intro h
    obtain ⟨x, hxind, hx⟩ :=
      exists_linearIndependent_mem_smul_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hB₄
    have hle : i + 1 ≤ Fintype.card ι := hi
    have hyS : ∀ k : Fin (i + 1), x (Fin.castLE hle k) ∈ S := by
      intro k
      refine ⟨(hx _).1, ?_⟩
      have hk : ((Fin.castLE hle k : Fin (Fintype.card ι)) : ℕ) ≤ i := by
        simp only [Fin.val_castLE]; omega
      have hmk := successiveMinimum_le_of_le Λ hB₀ hB₁ hB₂ hB₃ hk hi
      have hpos := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ (Fin.castLE hle k).isLt
      obtain ⟨b, hb, hbz⟩ := Set.mem_smul_set.1 (hx (Fin.castLE hle k)).2
      rw [← hbz]
      exact hbal.smul_mem (by rw [Real.norm_of_nonneg hpos.le]; exact hmk.trans h) hb
    have h1 := Submodule.finrank_mono
      (Submodule.span_mono (Set.range_subset_iff.2 hyS) :
        Submodule.span K (Set.range (x ∘ Fin.castLE hle)) ≤
          Submodule.span K S)
    rw [finrank_span_eq_card (hxind.comp _ (Fin.castLE_injective hle)), Fintype.card_fin] at h1
    omega
  · intro h
    obtain ⟨f, hfS, -, hfind⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
    have hle : i + 1 ≤ finrank K (Submodule.span K S) := h
    refine successiveMinimum_le one_pos (x := fun k ↦ f (Fin.castLE hle k)) (fun k ↦ ?_)
      (hfind.comp _ (Fin.castLE_injective hle))
    exact ⟨(hfS _).1, by rw [one_smul]; exact (hfS _).2⟩



open scoped Classical in

theorem span_setOf_mem_eq_span_image (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) {x : Fin (Fintype.card ι) → ι → K} (hxind : LinearIndependent K x)
    (hx : ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B) :
    Submodule.span K {y | y ∈ Λ ∧ (fun j ↦ mixedEmbedding K (y j)) ∈ B} =
      Submodule.span K (x '' {k | successiveMinimum Λ B k ≤ 1}) := by
  set S := {y : ι → K | y ∈ Λ ∧ (fun j ↦ mixedEmbedding K (y j)) ∈ B}
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  have hsub : x '' {k | successiveMinimum Λ B k ≤ 1} ⊆ S := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨(hx k).1, ?_⟩
    have hpos := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ k.isLt
    obtain ⟨b, hb, hbz⟩ := Set.mem_smul_set.1 (hx k).2
    rw [← hbz]
    exact hbal.smul_mem (by rw [Real.norm_of_nonneg hpos.le]; exact hk) hb
  refine le_antisymm ?_ (Submodule.span_mono hsub)
  set r := finrank K (Submodule.span K S)
  have hr : r ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (finrank_fintype_fun_eq_card K).le
  set y : Fin r → ι → K := x ∘ Fin.castLE hr
  have hy : ∀ k, y k ∈ x '' {k | successiveMinimum Λ B k ≤ 1} := fun k ↦
    ⟨Fin.castLE hr k, (successiveMinimum_le_one_iff Λ hB₀ hB₁ hB₂ hB₃ hB₄
      (Fin.castLE hr k).isLt).2 (by rw [Fin.val_castLE]; exact k.isLt), rfl⟩
  have hyS : Submodule.span K (Set.range y) ≤ Submodule.span K S :=
    Submodule.span_mono ((Set.range_subset_iff.2 hy).trans hsub)
  have heq : Submodule.span K (Set.range y) = Submodule.span K S :=
    Submodule.eq_of_le_of_finrank_eq hyS (by
      rw [finrank_span_eq_card (hxind.comp _ (Fin.castLE_injective hr)), Fintype.card_fin])
  rw [← heq]
  exact Submodule.span_mono (Set.range_subset_iff.2 hy)

end Minima

section Approximation

variable {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

open scoped Classical in

theorem successiveMinimum_approx_le_one_iff
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) {i : ℕ} (hi : i < Fintype.card ι) :
    successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i ≤ 1 ↔
      i < finrank K (approxSpan Sfin L c Q) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  rw [approxSpan, approxDomain_eq Sfin L c hQ.le]
  exact successiveMinimum_le_one_iff _ (convex_approxBody L c Q)
    (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q) hi



open scoped Classical in

theorem approxSpan_eq_span_image (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) {x : Fin (Fintype.card ι) → ι → K} (hxind : LinearIndependent K x)
    (hx : ∀ k, x k ∈ approxModule Sfin L c Q ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k • approxBody L c Q) :
    approxSpan Sfin L c Q = Submodule.span K
      (x '' {k | successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k ≤ 1}) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  rw [approxSpan, approxDomain_eq Sfin L c hQ.le]
  exact span_setOf_mem_eq_span_image _ (convex_approxBody L c Q)
    (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q) hxind hx

open scoped Classical in

theorem le_successiveMinimum_approx_pow [Nonempty ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    2 ^ (finrank ℚ K * Fintype.card ι) / ((finrank ℚ K * Fintype.card ι).factorial *
        integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L) *
        Q ^ (-approxWeight Sfin c) ≤
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (Fintype.card ι - 1) ^
        (finrank ℚ K * Fintype.card ι) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  refine (le_prod_successiveMinimum_approx hLInf hLFin c hQ).trans ?_
  rw [mul_comm, pow_mul]
  refine pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ successiveMinimum_nonneg _ _ _) ?_ _
  have hn : Fintype.card ι - 1 < Fintype.card ι := Nat.sub_lt Fintype.card_pos one_pos
  calc ∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i
      ≤ ∏ _i ∈ Finset.range (Fintype.card ι),
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (Fintype.card ι - 1) :=
        Finset.prod_le_prod (fun i _ ↦ successiveMinimum_nonneg _ _ _) fun i hi ↦
          successiveMinimum_le_of_le _ (convex_approxBody L c Q)
            (fun x hx ↦ neg_mem_approxBody hx)
            ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
            (isBounded_approxBody hLInf c Q) (by rw [Finset.mem_range] at hi; omega) hn
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

open scoped Classical in

theorem eventually_finrank_approxSpan_lt
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) :
    ∀ᶠ Q in atTop, finrank K (approxSpan Sfin L c Q) < Fintype.card ι := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [approxWeight] at hc
  set D := finrank ℚ K * Fintype.card ι
  set A : ℝ := 2 ^ D / (D.factorial * integralBasisHouse K ^ D * approxConst Sfin L)
  have hA : 0 < A := by
    have := approxConst_pos hLInf hLFin
    have := zero_lt_one.trans_le (one_le_integralBasisHouse K)
    positivity
  have hT : Tendsto (fun Q : ℝ ↦ A * Q ^ (-approxWeight Sfin c)) atTop atTop :=
    (tendsto_rpow_atTop (neg_pos.2 hc)).const_mul_atTop hA
  filter_upwards [hT.eventually_gt_atTop 1, eventually_gt_atTop 0] with Q hQ1 hQ
  have hn : Fintype.card ι - 1 < Fintype.card ι := Nat.sub_lt Fintype.card_pos one_pos
  by_contra hcon
  push Not at hcon
  have hle := (successiveMinimum_approx_le_one_iff hLInf hLFin c hQ hn).2 (by omega)
  have hpow := pow_le_one₀ (n := D) (successiveMinimum_nonneg _ _ _) hle
  linarith [le_successiveMinimum_approx_pow hLInf hLFin c hQ]













end Approximation

















end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/WedgeForm.lean
section




section

open _root_.Module

namespace AbsoluteValue

variable {K : Type*} [Field K]


private theorem apply_sign_smul (v : AbsoluteValue K ℝ) {p : ℕ} (σ : Equiv.Perm (Fin p)) (a : K) :
    v (Equiv.Perm.sign σ • a) = v a := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]


theorem apply_det_le (v : AbsoluteValue K ℝ) {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ}
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ p.factorial * b := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin p), v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin p), b := Finset.sum_le_sum fun σ _ ↦ by
        rw [apply_sign_smul, map_prod]; exact h σ
    _ = p.factorial * b := by simp [Fintype.card_perm]


theorem apply_det_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ b := by
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (fun y ↦ v y ≤ b) (fun a c ha hc ↦ (hv a c).trans (max_le ha hc))
    (by simpa using hb) fun σ _ ↦ ?_
  rw [apply_sign_smul, map_prod]
  exact h σ

end AbsoluteValue

namespace Set.powersetCard


@[to_additive /-- A sum over the members of a subset, as a sum over its enumeration in order. -/]
theorem prod_comp_ofFinEmbEquiv_symm {ι : Type*} [LinearOrder ι] {M : Type*} [CommMonoid M]
    {p : ℕ} (T : Set.powersetCard ι p) (g : ι → M) :
    ∏ a, g (Set.powersetCard.ofFinEmbEquiv.symm T a) = ∏ t ∈ (T : Finset ι), g t := by
  refine (Fintype.prod_equiv ((T : Finset ι).orderIsoOfFin T.prop).toEquiv _
    (fun t : (T : Finset ι) ↦ g t) fun a ↦ ?_).trans (Finset.prod_coe_sort _ _)
  exact congrArg g (Finset.coe_orderIsoOfFin_apply _ _ a).symm

variable {ι : Type*} [Fintype ι]


@[to_additive /-- **Double counting**: each member of `ι` lies in `(#ι - 1).choose (p - 1)` of
the `p`-subsets. -/]
theorem prod_prod_mem {M : Type*} [CommMonoid M] (g : ι → M) {p : ℕ} (hp : 0 < p) :
    ∏ T : Set.powersetCard ι p, ∏ t ∈ (T : Finset ι), g t =
      (∏ t, g t) ^ (Fintype.card ι - 1).choose (p - 1) := by
  classical
  rw [← Finset.prod_subtype (Finset.powersetCard p Finset.univ)
    (p := (· ∈ Set.powersetCard ι p)) (fun s ↦ by simp [Set.powersetCard.mem_iff])
    (f := fun s ↦ ∏ t ∈ s, g t)]
  rw [Finset.prod_comm' (t' := Finset.univ)
    (s' := fun t ↦ (Finset.powersetCard p Finset.univ).filter ({t} ⊆ ·))
    (fun s t ↦ by simp)]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_const, Finset.card_filter_powersetCard_subset _ _ _ (by simp)
    (by rw [Finset.card_singleton]; exact hp)]
  simp

end Set.powersetCard

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]


noncomputable def wedgeForm (p : ℕ) (l : Fin p → Dual K (ι → K)) :
    Dual K (Set.powersetCard ι p → K) :=
  ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s • LinearMap.proj s


theorem wedgeForm_apply (p : ℕ) (l : Fin p → Dual K (ι → K)) (z : Set.powersetCard ι p → K) :
    wedgeForm p l z = ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s * z s := by
  simp [wedgeForm]


theorem wedgeForm_plucker (p : ℕ) (l : Fin p → Dual K (ι → K)) (y : Fin p → ι → K) :
    wedgeForm p l (plucker p y) = (Matrix.of fun a b ↦ l a (y b)).det := by
  rw [wedgeForm_apply, sum_plucker_mul_plucker]
  congr 1
  ext a b
  simp only [Matrix.of_apply, dotProduct]
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (y b)]
  simp [map_sum, mul_comm]


noncomputable def wedgeForms {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ) :
    Set.powersetCard κ p → Dual K (Set.powersetCard ι p → K) :=
  fun T ↦ wedgeForm p (l ∘ Set.powersetCard.ofFinEmbEquiv.symm T)


theorem wedgeForms_plucker {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ)
    (T : Set.powersetCard κ p) (y : Fin p → ι → K) :
    wedgeForms l p T (plucker p y) =
      (Matrix.of fun a b ↦ l (Set.powersetCard.ofFinEmbEquiv.symm T a) (y b)).det :=
  wedgeForm_plucker p _ y


theorem wedgeForms_plucker_eq_ite {κ : Type*} [LinearOrder κ] {l : κ → Dual K (ι → K)}
    {y : κ → ι → K} (h : ∀ i j, l i (y j) = if i = j then 1 else 0) (p : ℕ)
    (T T' : Set.powersetCard κ p) :
    wedgeForms l p T (plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm T')) =
      if T = T' then 1 else 0 := by
  rw [wedgeForms_plucker]
  split_ifs with hT
  · subst hT
    convert Matrix.det_one (R := K) (n := Fin p)
    ext a b
    simp only [Matrix.of_apply, Function.comp_apply, h, Matrix.one_apply,
      (Set.powersetCard.ofFinEmbEquiv.symm T).injective.eq_iff]
  · obtain ⟨t, htT, htT'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne T T').1 hT
    obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T t).2 htT
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.of_apply, Function.comp_apply, h, ha]
    rw [ite_eq_right_iff]
    rintro rfl
    exact (htT' ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T' _).1 ⟨b, rfl⟩)).elim



private theorem linearIndependent_of_apply_eq_ite {V κ : Type*} [AddCommGroup V] [Module K V]
    [Finite κ] [DecidableEq κ] {l : κ → Dual K V} {y : κ → V}
    (h : ∀ i j, l i (y j) = if i = j then 1 else 0) : LinearIndependent K l := by
  have := Fintype.ofFinite κ
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  have := congrArg (fun φ : Dual K V ↦ φ (y i)) hg
  simpa [Finset.sum_apply, h] using this


private theorem linearIndependent_of_apply_eq_ite' {V κ : Type*} [AddCommGroup V] [Module K V]
    [Finite κ] [DecidableEq κ] {l : κ → Dual K V} {y : κ → V}
    (h : ∀ i j, l i (y j) = if i = j then 1 else 0) : LinearIndependent K y := by
  have := Fintype.ofFinite κ
  refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
  have := congrArg (l j) hg
  simpa [map_sum, h, eq_comm] using this


private theorem exists_apply_eq_ite_of_linearIndependent {ι : Type*} [Finite ι] [DecidableEq ι]
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ y : ι → ι → K, ∀ i j, l i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  let b : Basis ι K (Dual K (ι → K)) :=
    Basis.mk hl (hl.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨fun j ↦ (Module.evalEquiv K (ι → K)).symm (b.dualBasis j), fun i j ↦ ?_⟩
  have hb : l i = b i := by simp [b]
  rw [hb, Module.apply_evalEquiv_symm_apply, Basis.dualBasis_apply_self]

omit [LinearOrder ι] in

private theorem exists_apply_eq_ite_of_linearIndependent' {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) :
    ∃ f : Fin (Fintype.card ι) → Dual K (ι → K), ∀ i j, f i (x j) = if i = j then 1 else 0 := by
  let b : Basis (Fin (Fintype.card ι)) K (ι → K) :=
    Basis.mk hx (hx.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨b.coord, fun i j ↦ ?_⟩
  have hb : x j = b j := by simp [b]
  rw [hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl



theorem linearIndependent_wedgeForms {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    (p : ℕ) : LinearIndependent K (wedgeForms l p) := by
  classical
  obtain ⟨y, hy⟩ := exists_apply_eq_ite_of_linearIndependent hl
  exact linearIndependent_of_apply_eq_ite (wedgeForms_plucker_eq_ite hy p)


theorem linearIndependent_plucker_comp {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (p : ℕ) :
    LinearIndependent K fun J : Set.powersetCard (Fin (Fintype.card ι)) p ↦
      plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm J) := by
  classical
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent' hx
  exact linearIndependent_of_apply_eq_ite' (wedgeForms_plucker_eq_ite hf p)


theorem apply_plucker_le_one {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {p : ℕ}
    {y : Fin p → ι → K} (hy : ∀ b i, v (y b i) ≤ 1) (s : Set.powersetCard ι p) :
    v (plucker p y s) ≤ 1 := by
  rw [plucker_apply]
  exact AbsoluteValue.apply_det_le_of_isNonarchimedean hv _ zero_le_one fun σ ↦
    Finset.prod_le_one (fun _ _ ↦ v.nonneg _) fun _ _ ↦ hy _ _



section Subspace

variable {N : ℕ}


noncomputable def wedgeSpan (k p : ℕ) (x : Fin N → ι → K) :
    Submodule K (Set.powersetCard ι p → K) :=
  Submodule.span K ((fun J ↦ plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm J)) ''
    {J : Set.powersetCard (Fin N) p | ∃ j ∈ J, (j : ℕ) < k})

omit [Fintype ι] [LinearOrder ι] in

def topBlockEmb {k p : ℕ} (h : k + p = N) : Fin p ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun a ↦ ⟨k + a, by omega⟩) fun _ _ hab ↦
    Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.lt_def.1 hab) k)

omit [Fintype ι] [LinearOrder ι] in

theorem topBlockEmb_apply {k p : ℕ} (h : k + p = N) (a : Fin p) :
    (topBlockEmb h a : ℕ) = k + a := rfl

omit [Fintype ι] [LinearOrder ι] in

def topBlock {k p : ℕ} (h : k + p = N) : Set.powersetCard (Fin N) p :=
  Set.powersetCard.ofFinEmbEquiv (topBlockEmb h)

omit [Fintype ι] [LinearOrder ι] in
private theorem ofFinEmbEquiv_symm_top {k p : ℕ} (h : k + p = N) :
    Set.powersetCard.ofFinEmbEquiv.symm (topBlock h) = topBlockEmb h :=
  Equiv.symm_apply_apply _ _

omit [Fintype ι] [LinearOrder ι] in

theorem mem_topBlock {k p : ℕ} (h : k + p = N) {j : Fin N} : j ∈ topBlock h ↔ k ≤ (j : ℕ) := by
  rw [topBlock, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  refine ⟨?_, fun hj ↦ ⟨⟨j - k, by omega⟩, Fin.ext (by simp [topBlockEmb_apply]; omega)⟩⟩
  rintro ⟨a, rfl⟩
  simp [topBlockEmb_apply]

omit [Fintype ι] [LinearOrder ι] in

theorem exists_lt_of_ne_topBlock {k p : ℕ} (h : k + p = N) {J : Set.powersetCard (Fin N) p}
    (hJ : J ≠ topBlock h) : ∃ j ∈ J, (j : ℕ) < k := by
  by_contra! hc
  exact hJ (Set.powersetCard.eq_iff_subset.2 fun j hj ↦ (mem_topBlock h).2 (hc j hj))

omit [LinearOrder ι] in
private theorem card_powersetCard_fin (p : ℕ) :
    Fintype.card (Set.powersetCard (Fin (Fintype.card ι)) p) =
      Fintype.card (Set.powersetCard ι p) := by
  rw [Fintype.card_eq_nat_card (α := Set.powersetCard (Fin _) p),
    Fintype.card_eq_nat_card (α := Set.powersetCard ι p), Set.powersetCard.card,
    Set.powersetCard.card, Nat.card_fin, Nat.card_eq_fintype_card]

variable {x : Fin (Fintype.card ι) → ι → K} {f : Fin (Fintype.card ι) → Dual K (ι → K)}


private theorem mem_span_iff_forall_wedgeForms_eq_zero (hx : LinearIndependent K x)
    (hf : ∀ i j, f i (x j) = if i = j then 1 else 0) {k p : ℕ} (h : k + p = Fintype.card ι)
    (u : ι → K) :
    u ∈ Submodule.span K (x '' {j | (j : ℕ) < k}) ↔
      ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u →
        wedgeForms f p (topBlock h) (plucker p ω) = 0 := by
  have hform : ∀ ω : Fin p → ι → K, wedgeForms f p (topBlock h) (plucker p ω) =
      (Matrix.of fun a b ↦ f (topBlockEmb h a) (ω b)).det := fun ω ↦ by
    rw [wedgeForms_plucker, ofFinEmbEquiv_symm_top]
  -- the last `p` coordinate forms vanish on the span of the first `k` vectors
  have hvan : ∀ a : Fin p, Submodule.span K (x '' {j | (j : ℕ) < k}) ≤ LinearMap.ker
      (f (topBlockEmb h a)) := fun a ↦ by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hf, ite_eq_right_iff]
    intro hja
    have := topBlockEmb_apply h a
    rw [hja] at this
    simp only [Set.mem_ofPred_eq] at hj
    omega
  refine ⟨fun hu ω b hb ↦ ?_, fun H ↦ ?_⟩
  · rw [hform]
    refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
    rw [Matrix.of_apply, hb]
    exact hvan a hu
  · by_contra hu
    -- some coordinate of `u` beyond the first `k` is nonzero
    have hsum : u = ∑ j, f j u • x j := by
      have hsp := hx.span_eq_top_of_card_eq_finrank' (by simp)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
        (hsp ▸ Submodule.mem_top : u ∈ Submodule.span K (Set.range x))
      have hcf : ∀ i, f i u = c i := fun i ↦ by
        rw [← hc, map_sum]
        simp [hf]
      simp_rw [hcf]
      exact hc.symm
    obtain ⟨j₀, hj₀k, hj₀⟩ : ∃ j₀ : Fin (Fintype.card ι), k ≤ (j₀ : ℕ) ∧ f j₀ u ≠ 0 := by
      by_contra! hc
      refine hu ?_
      rw [hsum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [hc j (by omega), zero_smul]
        exact Submodule.zero_mem _
    set a₀ : Fin p := ⟨j₀ - k, by omega⟩ with ha₀
    have htop : topBlockEmb h a₀ = j₀ := Fin.ext (by simp [topBlockEmb_apply, ha₀]; omega)
    have H₀ := H (Function.update (x ∘ topBlockEmb h) a₀ u) a₀ (Function.update_self _ _ _)
    rw [hform] at H₀
    have hmat : (Matrix.of fun a b ↦
          f (topBlockEmb h a) (Function.update (x ∘ topBlockEmb h) a₀ u b)) =
        (1 : Matrix (Fin p) (Fin p) K).updateCol a₀ fun a ↦ f (topBlockEmb h a) u := by
      ext a b
      by_cases hb : b = a₀
      · subst hb
        simp
      · simp [Function.update_of_ne hb, Matrix.updateCol_ne hb, hf, Matrix.one_apply,
          (topBlockEmb h).injective.eq_iff]
    rw [hmat, ← Matrix.cramer_apply, Matrix.cramer_one] at H₀
    exact hj₀ (htop ▸ H₀)


theorem wedgeSpan_eq_ker (hx : LinearIndependent K x)
    (hf : ∀ i j, f i (x j) = if i = j then 1 else 0) {k p : ℕ} (h : k + p = Fintype.card ι) :
    wedgeSpan k p x = LinearMap.ker (wedgeForms f p (topBlock h)) := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun z hz ↦ ?_
  · rintro _ ⟨J, ⟨j, hjJ, hjk⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, wedgeForms_plucker_eq_ite hf, ite_eq_right_iff]
    rintro rfl
    exact absurd ((mem_topBlock h).1 hjJ) (by omega)
  · have hind := linearIndependent_plucker_comp hx p
    have hsp := hind.span_eq_top_of_card_eq_finrank'
      (by rw [card_powersetCard_fin, Module.finrank_fintype_fun_eq_card])
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
      (hsp ▸ Submodule.mem_top : z ∈ Submodule.span K (Set.range _))
    have hc₀ : c (topBlock h) = 0 := by
      rw [LinearMap.mem_ker, ← hc, map_sum] at hz
      simpa [wedgeForms_plucker_eq_ite hf] using hz
    rw [← hc]
    refine Submodule.sum_mem _ fun J _ ↦ ?_
    by_cases hJ : J = topBlock h
    · rw [hJ, hc₀, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, exists_lt_of_ne_topBlock h hJ, rfl⟩)


theorem mem_span_iff_forall_plucker_mem_wedgeSpan (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) (u : ι → K) :
    u ∈ Submodule.span K (x '' {j | (j : ℕ) < k}) ↔
      ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u → plucker p ω ∈ wedgeSpan k p x := by
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent' hx
  rw [wedgeSpan_eq_ker hx hf h]
  exact mem_span_iff_forall_wedgeForms_eq_zero hx hf h u






theorem finrank_wedgeSpan_add_one (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) :
    Module.finrank K (wedgeSpan k p x) + 1 = Fintype.card (Set.powersetCard ι p) := by
  classical
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent' hx
  rw [wedgeSpan_eq_ker hx hf h]
  have hrange : LinearMap.range (wedgeForms f p (topBlock h)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun a ↦ ⟨a • plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (topBlock h)), ?_⟩
    simp [wedgeForms_plucker_eq_ite hf]
  have := LinearMap.finrank_range_add_finrank_ker (wedgeForms f p (topBlock h))
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at this
  omega

end Subspace

end exteriorPower

open exteriorPower













end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/SIntegerApproximation.lean
section




section

open NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace FinitePlace


theorem exists_apply_add_le_one (v₀ : FinitePlace K) (γ : K) :
    ∃ ξ : K, v₀ (ξ + γ) ≤ 1 ∧ ∀ w : FinitePlace K, w ≠ v₀ → w ξ ≤ 1 := by
  classical
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact ⟨0, by simp, fun w _ ↦ by simp⟩
  set T : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hγ).toFinset.erase v₀
    with hT
  obtain ⟨s, hs₀, hsT⟩ := exists_apply_eq_one_forall_apply_le v₀ T (Finset.notMem_erase v₀ _)
    (ε := fun w ↦ (w γ)⁻¹) fun w _ ↦ inv_pos.2 ((pos_iff).2 hγ)
  have hsnot : s ∉ v₀.maximalIdeal.asIdeal := by
    rw [← FinitePlace.mk_eq_one_iff_notMem, ← apply_eq_mk_maximalIdeal]
    exact hs₀
  obtain ⟨a, p, hp, hap⟩ := v₀.maximalIdeal.isMaximal.exists_inv hsnot
  have hpv : v₀ (p : K) < 1 := by
    rw [apply_eq_mk_maximalIdeal]
    exact (FinitePlace.mk_lt_one_iff_mem _ _).2 hp
  have hγpos : 0 < v₀ γ := (pos_iff).2 hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hγpos) hpv
  set e : 𝓞 K := s * (a * ∑ i ∈ Finset.range N, p ^ i) with he
  have he1 : 1 - e = p ^ N := by
    rw [he, ← mul_assoc, mul_comm s a, show a * s = 1 - p by linear_combination hap,
      mul_neg_geom_sum]
    ring
  refine ⟨-(γ * e), ?_, fun w hw ↦ ?_⟩
  · have : -(γ * (e : K)) + γ = γ * ((p : K) ^ N) := by
      have := congrArg (fun z : 𝓞 K ↦ (z : K)) he1
      push_cast at this
      rw [← this]; ring
    rw [this, map_mul, map_pow]
    calc v₀ γ * v₀ (p : K) ^ N ≤ v₀ γ * (v₀ γ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hγpos.ne'
  · rw [FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply, map_mul, he]
    push_cast
    rw [map_mul]
    have hint : w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i) ≤ 1 := by
      have := apply_le_one w (a * ∑ i ∈ Finset.range N, p ^ i)
      push_cast at this
      exact this
    by_cases hwT : w ∈ T
    · have := hsT w hwT
      calc w γ * (w (s : K) * w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i))
          ≤ w γ * ((w γ)⁻¹ * 1) := by gcongr
        _ = 1 := by rw [mul_one, mul_inv_cancel₀ ((pos_iff).2 hγ).ne']
    · have hw1 : w γ = 1 := by
        by_contra h
        exact hwT (Finset.mem_erase.2 ⟨hw, (Set.Finite.mem_toFinset _).2 h⟩)
      rw [hw1, one_mul]
      calc w (s : K) * w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i) ≤ 1 * 1 := by
            gcongr
            exact apply_le_one w s
        _ = 1 := one_mul 1


theorem exists_forall_apply_add_le_one (Sfin : Finset (FinitePlace K)) (γ : FinitePlace K → K) :
    ∃ ξ : K, (∀ v : FinitePlace K, v ∉ Sfin → v ξ ≤ 1) ∧ ∀ v ∈ Sfin, v (ξ + γ v) ≤ 1 := by
  classical
  choose ξ hξ using fun v : FinitePlace K ↦ exists_apply_add_le_one v (γ v)
  refine ⟨∑ u ∈ Sfin, ξ u, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · exact apply_sum_le_of_forall_le v zero_le_one fun u hu ↦
      (hξ u).2 v fun h ↦ hv (h ▸ hu)
  · rw [← Finset.add_sum_erase Sfin ξ hv, add_right_comm]
    refine (v.add_le _ _).trans (max_le (hξ v).1 ?_)
    exact apply_sum_le_of_forall_le v zero_le_one fun u hu ↦
      (hξ u).2 v (Finset.ne_of_mem_erase hu).symm

end FinitePlace

namespace mixedEmbedding

open scoped Classical in

theorem normAtPlace_le_norm (w : InfinitePlace K) (z : mixedSpace K) :
    normAtPlace w z ≤ ‖z‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w ↦ normAtPlace w z) (Finset.mem_univ w)

end mixedEmbedding


theorem exists_integer_forall_infinitePlace_add_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : InfinitePlace K → K, ∃ a : 𝓞 K, ∀ w : InfinitePlace K,
      w ((a : K) + t w) ≤ A := by
  classical
  refine ⟨∑ i, ‖latticeBasis K i‖, Finset.sum_nonneg fun i _ ↦ norm_nonneg _, fun t ↦ ?_⟩
  let z : mixedSpace K := (fun w ↦ (mixedEmbedding K (t w.1)).1 w,
    fun w ↦ (mixedEmbedding K (t w.1)).2 w)
  have hfl := (mem_span_latticeBasis K).1 (ZSpan.floor (latticeBasis K) z).2
  obtain ⟨a, ha⟩ := hfl
  refine ⟨-a, fun w ↦ ?_⟩
  have hz : normAtPlace w (z - mixedEmbedding K (a : K)) = w ((-a : 𝓞 K) + t w) := by
    have h' : ((-a : 𝓞 K) : K) + t w = t w - a := by push_cast; ring
    rw [h', ← normAtPlace_apply, map_sub (mixedEmbedding K)]
    rcases w.isReal_or_isComplex with hw | hw
    · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw]
      rfl
    · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw]
      rfl
  have hfr : z - mixedEmbedding K (a : K) = ZSpan.fract (latticeBasis K) z := by
    rw [ZSpan.fract_apply, ← ha]
    rfl
  rw [← hz, hfr]
  exact (normAtPlace_le_norm w _).trans (ZSpan.norm_fract_le _ _)


theorem exists_forall_apply_add_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Sfin : Finset (FinitePlace K)) (γ : AbsoluteValue K ℝ → K),
      ∃ ξ : K, (∀ v : FinitePlace K, v ∉ Sfin → v ξ ≤ 1) ∧ (∀ v ∈ Sfin, v (ξ + γ v.1) ≤ 1) ∧
        ∀ w : InfinitePlace K, w (ξ + γ w.1) ≤ A := by
  obtain ⟨A, hA, hInf⟩ := exists_integer_forall_infinitePlace_add_le (K := K)
  refine ⟨A, hA, fun Sfin γ ↦ ?_⟩
  obtain ⟨ξ₀, hξ₀, hξ₀S⟩ := FinitePlace.exists_forall_apply_add_le_one Sfin fun v ↦ γ v.1
  obtain ⟨a, ha⟩ := hInf fun w ↦ ξ₀ + γ w.1
  refine ⟨ξ₀ + a, fun v hv ↦ ?_, fun v hv ↦ ?_, fun w ↦ ?_⟩
  · exact (v.add_le _ _).trans (max_le (hξ₀ v hv) (FinitePlace.apply_le_one v a))
  · rw [add_right_comm]
    exact (v.add_le _ _).trans (max_le (hξ₀S v hv) (FinitePlace.apply_le_one v a))
  · convert ha w using 2
    ring

end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/EvertseLemma.lean
section




section

open _root_.Module

section Core

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]

namespace AbsoluteValue


private theorem apply_sum_fin_le_mul (v : AbsoluteValue K ℝ) {n : ℕ} (f : Fin n → K) {b : ℝ}
    (h : ∀ i, v (f i) ≤ b) : v (∑ i, f i) ≤ n * b := by
  calc v (∑ i, f i) ≤ ∑ i, v (f i) := v.sum_le _ _
    _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ ↦ h i
    _ = n * b := by simp


private theorem apply_sum_fin_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v)
    {n : ℕ} (f : Fin n → K) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, v (f i) ≤ b) :
    v (∑ i, f i) ≤ b :=
  Finset.sum_induction f (fun y ↦ v y ≤ b) (fun a c ha hc ↦ (hv a c).trans (max_le ha hc))
    (by simpa using hb) fun i _ ↦ h i


private theorem exists_reduction {m : ℕ} (v : AbsoluteValue K ℝ) {a : Fin (m + 1) → Fin (m + 1) → K}
    (ha : LinearIndependent K a) {ν : Fin (m + 1) → ℝ} (hν : ∀ k, 0 < ν k) :
    ∃ k₀ : Fin (m + 1), ∃ β : Fin m → K,
      (∀ j : Fin m, a k₀ j.castSucc = ∑ i, β i * a (k₀.succAbove i) j.castSucc) ∧
      (∀ i, v (β i) * ν (k₀.succAbove i) ≤ ν k₀) ∧
      LinearIndependent K fun i (j : Fin m) ↦ a (k₀.succAbove i) j.castSucc := by
  set ρ : (Fin (m + 1) → K) →ₗ[K] (Fin m → K) := LinearMap.funLeft K K Fin.castSucc with hρ
  set r : Fin (m + 1) → Fin m → K := fun k j ↦ a k j.castSucc with hr
  have hr' : r = ρ ∘ a := rfl
  have hnot : ¬ LinearIndependent K r := fun h ↦ by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨α, hα, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hnot
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k ↦ v (α k) * ν k)
    Finset.univ_nonempty
  have hα₀ : α k₀ ≠ 0 := by
    intro h0
    have h1 := hk₀ i₀ (Finset.mem_univ _)
    rw [h0, map_zero, zero_mul] at h1
    have : 0 < v (α i₀) * ν i₀ := mul_pos (v.pos hi₀) (hν i₀)
    linarith
  have hv₀ : 0 < v (α k₀) := v.pos hα₀
  have hrel : ∀ j : Fin m, a k₀ j.castSucc =
      ∑ i, -α (k₀.succAbove i) / α k₀ * a (k₀.succAbove i) j.castSucc := by
    intro j
    have hj := congrFun hα j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hr] at hj
    rw [Fin.sum_univ_succAbove _ k₀] at hj
    have : ∑ i, -α (k₀.succAbove i) / α k₀ * a (k₀.succAbove i) j.castSucc =
        -(∑ i, α (k₀.succAbove i) * a (k₀.succAbove i) j.castSucc) / α k₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, eq_div_iff hα₀]
    linear_combination hj
  refine ⟨k₀, fun i ↦ -α (k₀.succAbove i) / α k₀, hrel, fun i ↦ ?_, ?_⟩
  · simp only
    rw [map_div₀, v.map_neg, div_mul_eq_mul_div, div_le_iff₀ hv₀]
    have := hk₀ (k₀.succAbove i) (Finset.mem_univ _)
    linarith
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    have htop : Submodule.span K (Set.range r) = ⊤ := by
      rw [hr', Set.range_comp, Submodule.span_image,
        ha.span_eq_top_of_card_eq_finrank (by simp), Submodule.map_top,
        LinearMap.range_eq_top]
      exact LinearMap.funLeft_surjective_of_injective K K _ (Fin.castSucc_injective m)
    rw [← htop]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove k₀ k with rfl | ⟨i, rfl⟩
    · have : r k = ∑ i, (-α (k.succAbove i) / α k) • r (k.succAbove i) := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hr]
        exact hrel j
      rw [this]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.subset_span ⟨i, rfl⟩


private theorem exists_solve {m : ℕ} (L : Fin m → E →ₗ[K] K) {x y : Fin m → E}
    (hxy : ∀ j, x j ∈ Submodule.span K (Set.range y))
    (hL : LinearIndependent K fun i j ↦ L i (x j)) (x₀ : E) :
    ∃ γ : Fin m → K, ∀ i, L i x₀ = ∑ j, γ j * L i (y j) := by
  classical
  set M : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ L i (x j)
  have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hL
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM fun i ↦ L i x₀
  have hu : ∑ j, c j • x j ∈ Submodule.span K (Set.range y) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hxy j)
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
  refine ⟨γ, fun i ↦ ?_⟩
  have h1 := congrFun hc i
  simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at h1
  have h2 := congrArg (L i) hγ
  simp only [map_sum, map_smul, smul_eq_mul] at h2
  rw [← h1, h2]
  exact Finset.sum_congr rfl fun j _ ↦ by ring


private theorem step_bounds (v : AbsoluteValue K ℝ) (τ : ℕ → ℝ) (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : ∀ (n : ℕ) (f : Fin n → K) (b : ℝ), 0 ≤ b → (∀ i, v (f i) ≤ b) → v (∑ i, f i) ≤ τ n * b)
    {m : ℕ} {Av Cv : ℝ} (hAv : 0 ≤ Av) (hCv : 0 ≤ Cv)
    {L₀ : E →ₗ[K] K} {L' : Fin m → E →ₗ[K] K} {β : Fin m → K} {V : Submodule K E}
    (hrel : ∀ u ∈ V, L₀ u = ∑ i, β i * L' i u)
    {y' : Fin m → E} (hy'V : ∀ j, y' j ∈ V) {x₀ : E} {γ ξ : Fin m → K}
    (hγ : ∀ i, L' i x₀ = ∑ j, γ j * L' i (y' j)) (hξ : ∀ j, v (ξ j + γ j) ≤ Av)
    {ν₀ μ₀ : ℝ} {ν' μ' : Fin m → ℝ} (hν₀ : 0 < ν₀) (hν' : ∀ i, 0 < ν' i)
    (hμ' : ∀ j, 0 ≤ μ' j) (hμ₀ : ∀ j, μ' j ≤ μ₀)
    (hβ : ∀ i, v (β i) * ν' i ≤ ν₀)
    (hL'y' : ∀ i j, v (L' i (y' j)) ≤ Cv * ν' i * min (μ' i) (μ' j))
    (hL₀x₀ : v (L₀ x₀) ≤ ν₀ * μ₀) (hL'x₀ : ∀ i, v (L' i x₀) ≤ ν' i * μ₀) :
    (∀ j, v (L₀ (y' j)) ≤ τ m * Cv * ν₀ * μ' j) ∧
    (∀ i, v (L' i (x₀ + ∑ j, ξ j • y' j)) ≤ τ m * Av * Cv * ν' i * μ' i) ∧
    v (L₀ (x₀ + ∑ j, ξ j • y' j)) ≤
      τ 2 * max 1 (τ m * (τ 2 * max (τ m * Av * Cv) 1)) * ν₀ * μ₀ := by
  have hμ₀0 : 0 ≤ μ₀ := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact (mul_nonneg_iff_of_pos_left hν₀).1 ((v.nonneg _).trans hL₀x₀)
    · exact (hμ' ⟨0, Nat.pos_of_ne_zero hm⟩).trans (hμ₀ _)
  -- the vectors `y' j` and the removed form
  have ha : ∀ j, v (L₀ (y' j)) ≤ τ m * Cv * ν₀ * μ' j := by
    intro j
    rw [hrel _ (hy'V j), mul_assoc, mul_assoc]
    refine hτ m _ _ (mul_nonneg hCv (mul_nonneg hν₀.le (hμ' j))) fun i ↦ ?_
    rw [map_mul]
    calc v (β i) * v (L' i (y' j)) ≤ v (β i) * (Cv * ν' i * μ' j) :=
          mul_le_mul_of_nonneg_left ((hL'y' i j).trans (mul_le_mul_of_nonneg_left
            (min_le_right _ _) (mul_nonneg hCv (hν' i).le))) (v.nonneg _)
      _ = Cv * (v (β i) * ν' i) * μ' j := by ring
      _ ≤ Cv * ν₀ * μ' j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ i) hCv) (hμ' j)
      _ = Cv * (ν₀ * μ' j) := by ring
  -- the new vector and the forms kept
  have hsum : ∀ i, L' i (x₀ + ∑ j, ξ j • y' j) = ∑ j, (ξ j + γ j) * L' i (y' j) := by
    intro i
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hγ i, add_mul, Finset.sum_add_distrib]
    ring
  have hb : ∀ i, v (L' i (x₀ + ∑ j, ξ j • y' j)) ≤ τ m * Av * Cv * ν' i * μ' i := by
    intro i
    rw [hsum i, mul_assoc, mul_assoc, mul_assoc]
    refine hτ m _ _ (by have := hν' i; have := hμ' i; positivity) fun j ↦ ?_
    rw [map_mul]
    calc v (ξ j + γ j) * v (L' i (y' j)) ≤ Av * (Cv * ν' i * μ' i) :=
          mul_le_mul (hξ j) ((hL'y' i j).trans (mul_le_mul_of_nonneg_left
            (min_le_left _ _) (mul_nonneg hCv (hν' i).le))) (v.nonneg _) hAv
      _ = Av * (Cv * (ν' i * μ' i)) := by ring
  -- the new vector and the removed form
  refine ⟨ha, hb, ?_⟩
  set y₀ := x₀ + ∑ j, ξ j • y' j with hy₀
  have hV : y₀ - x₀ ∈ V := by
    rw [hy₀, add_sub_cancel_left]
    exact V.sum_mem fun j _ ↦ V.smul_mem _ (hy'V j)
  set D := max (τ m * Av * Cv) 1 with hD
  have hD0 : 0 ≤ D := le_max_of_le_right zero_le_one
  have hdiff : ∀ i, v (L' i y₀ - L' i x₀) ≤ τ 2 * D * ν' i * μ₀ := by
    intro i
    have h2 : L' i y₀ - L' i x₀ = ∑ k : Fin 2, ![L' i y₀, -L' i x₀] k := by
      simp [sub_eq_add_neg]
    rw [h2, mul_assoc, mul_assoc]
    refine hτ 2 _ _ (by have := hν' i; positivity) fun k ↦ ?_
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc v (L' i y₀) ≤ τ m * Av * Cv * ν' i * μ' i := hb i
        _ ≤ D * ν' i * μ₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν' i).le) (hμ₀ i)
              (hμ' i) (mul_nonneg hD0 (hν' i).le)
        _ = D * (ν' i * μ₀) := by ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        v.map_neg]
      calc v (L' i x₀) ≤ ν' i * μ₀ := hL'x₀ i
        _ ≤ D * (ν' i * μ₀) := by
            have := hν' i
            exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  have hlast : L₀ y₀ = ∑ k : Fin 2, ![L₀ x₀, ∑ i, β i * (L' i y₀ - L' i x₀)] k := by
    have := hrel _ hV
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib] at this
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_sub, Finset.sum_sub_distrib]
    linear_combination this
  rw [hlast, mul_assoc, mul_assoc]
  refine hτ 2 _ _ (by positivity) fun k ↦ ?_
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    calc v (L₀ x₀) ≤ ν₀ * μ₀ := hL₀x₀
      _ ≤ max 1 (τ m * (τ 2 * D)) * (ν₀ * μ₀) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc v (∑ i, β i * (L' i y₀ - L' i x₀)) ≤ τ m * (τ 2 * D * (ν₀ * μ₀)) := by
          refine hτ m _ _ (mul_nonneg (mul_nonneg (hτ0 2) hD0) (mul_nonneg hν₀.le hμ₀0))
            fun i ↦ ?_
          rw [map_mul]
          calc v (β i) * v (L' i y₀ - L' i x₀) ≤ v (β i) * (τ 2 * D * ν' i * μ₀) :=
                mul_le_mul_of_nonneg_left (hdiff i) (v.nonneg _)
            _ = τ 2 * D * (v (β i) * ν' i) * μ₀ := by ring
            _ ≤ τ 2 * D * ν₀ * μ₀ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ i)
                  (mul_nonneg (hτ0 2) hD0)) hμ₀0
            _ = τ 2 * D * (ν₀ * μ₀) := by ring
      _ = τ m * (τ 2 * D) * (ν₀ * μ₀) := by ring
      _ ≤ max 1 (τ m * (τ 2 * D)) * (ν₀ * μ₀) := by
          gcongr
          exact le_max_right _ _


theorem exists_evertse_of_approx {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (R : Subring K) (P N : Set (AbsoluteValue K ℝ)), (∀ v ∈ N, IsNonarchimedean v) →
    (∀ γ : AbsoluteValue K ℝ → K, ∃ ξ ∈ R, (∀ v ∈ P, v (ξ + γ v) ≤ A) ∧
      ∀ v ∈ N, v (ξ + γ v) ≤ 1) →
    ∀ (x : Fin m → E) (L : AbsoluteValue K ℝ → Fin m → E →ₗ[K] K)
      (μ ν : AbsoluteValue K ℝ → Fin m → ℝ),
    (∀ v ∈ P ∪ N, LinearIndependent K fun k j ↦ L v k (x j)) → (∀ v, Monotone (μ v)) →
    (∀ v k, 0 < ν v k) → (∀ v ∈ P ∪ N, ∀ k j, v (L v k (x j)) ≤ ν v k * μ v j) →
    ∃ y : Fin m → E, (∀ j, y j - x j ∈ Submodule.span R (x '' Set.Iio j)) ∧
      (∀ j, x j ∈ Submodule.span K (Set.range y)) ∧
      ∃ π : AbsoluteValue K ℝ → Equiv.Perm (Fin m),
        (∀ v ∈ P, ∀ i j, v (L v (π v i) (y j)) ≤ C * ν v (π v i) * min (μ v i) (μ v j)) ∧
        ∀ v ∈ N, ∀ i j, v (L v (π v i) (y j)) ≤ ν v (π v i) * min (μ v i) (μ v j) := by
  induction m with
  | zero =>
    exact ⟨1, one_pos, fun R P N _ _ x L μ ν _ _ _ _ ↦
      ⟨x, fun j ↦ j.elim0, fun j ↦ j.elim0, fun _ ↦ 1, fun _ _ i ↦ i.elim0,
        fun _ _ i ↦ i.elim0⟩⟩
  | succ m ih =>
    obtain ⟨C, hC, ih⟩ := ih
    set C' : ℝ := max C (max (m * C) (max (m * A * C)
      (2 * max 1 (m * (2 * max (m * A * C) 1))))) with hC'
    refine ⟨C', lt_max_of_lt_left hC, ?_⟩
    intro R P N hN happrox x L μ ν hL hμ hν hLx
    classical
    have hμ0 : ∀ v ∈ P ∪ N, ∀ j, 0 ≤ μ v j := fun v hv j ↦
      (mul_nonneg_iff_of_pos_left (hν v 0)).1 ((v.nonneg _).trans (hLx v hv 0 j))
    have hred : ∀ v : AbsoluteValue K ℝ, ∃ k₀ : Fin (m + 1), ∃ β : Fin m → K, v ∈ P ∪ N →
        (∀ j : Fin m, L v k₀ (x j.castSucc) =
          ∑ i, β i * L v (k₀.succAbove i) (x j.castSucc)) ∧
        (∀ i, v (β i) * ν v (k₀.succAbove i) ≤ ν v k₀) ∧
        LinearIndependent K fun i (j : Fin m) ↦ L v (k₀.succAbove i) (x j.castSucc) := by
      intro v
      by_cases hv : v ∈ P ∪ N
      · obtain ⟨k₀, β, h⟩ := exists_reduction v (hL v hv) (hν v)
        exact ⟨k₀, β, fun _ ↦ h⟩
      · exact ⟨0, 0, fun h ↦ (hv h).elim⟩
    choose k₀ β hred using hred
    set x' : Fin m → E := fun j ↦ x j.castSucc with hx'
    set L' : AbsoluteValue K ℝ → Fin m → E →ₗ[K] K := fun v i ↦ L v ((k₀ v).succAbove i)
      with hL'
    obtain ⟨y', hy'x, hxy', π', hπ'P, hπ'N⟩ := ih R P N hN happrox x' L'
      (fun v j ↦ μ v j.castSucc) (fun v i ↦ ν v ((k₀ v).succAbove i))
      (fun v hv ↦ (hred v hv).2.2) (fun v ↦ (hμ v).comp Fin.strictMono_castSucc.monotone)
      (fun v i ↦ hν v _) (fun v hv i j ↦ hLx v hv _ _)
    -- the span of the first `m` vectors
    set V := Submodule.span K (Set.range x') with hV
    have hy'V : ∀ j, y' j ∈ V := by
      intro j
      have h1 : y' j - x' j ∈ V :=
        Submodule.span_mono (Set.image_subset_range _ _)
          (Submodule.span_le_restrictScalars R K (x' '' Set.Iio j) (hy'x j))
      have h2 : x' j ∈ V := Submodule.subset_span ⟨j, rfl⟩
      simpa using V.add_mem h1 h2
    have hrelV : ∀ v ∈ P ∪ N, ∀ u ∈ V, L v (k₀ v) u = ∑ i, β v i * L' v i u := by
      intro v hv u hu
      induction hu using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        exact (hred v hv).1 j
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, ha, hb, mul_add, Finset.sum_add_distrib]
      | smul c a _ ha =>
        simp only [map_smul, smul_eq_mul, ha, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    -- solving for the last vector
    have hsolve : ∀ v : AbsoluteValue K ℝ, ∃ γ : Fin m → K, v ∈ P ∪ N →
        ∀ i, L' v (π' v i) (x (Fin.last m)) = ∑ j, γ j * L' v (π' v i) (y' j) := by
      intro v
      by_cases hv : v ∈ P ∪ N
      · obtain ⟨γ, h⟩ := exists_solve (fun i ↦ L' v (π' v i)) hxy'
          ((hred v hv).2.2.comp _ (π' v).injective) (x (Fin.last m))
        exact ⟨γ, fun _ ↦ h⟩
      · exact ⟨0, fun h ↦ (hv h).elim⟩
    choose γ hγ using hsolve
    choose ξ hξR hξP hξN using fun j : Fin m ↦ happrox fun v ↦ γ v j
    -- the new vectors and bijections
    set y : Fin (m + 1) → E :=
      Fin.snoc (α := fun _ ↦ E) y' (x (Fin.last m) + ∑ j, ξ j • y' j) with hy
    set π : AbsoluteValue K ℝ → Equiv.Perm (Fin (m + 1)) := fun v ↦
      finSuccEquivLast.trans ((Equiv.optionCongr (π' v)).trans (finSuccEquiv' (k₀ v)).symm)
      with hπ
    have hπc : ∀ v i, π v i.castSucc = (k₀ v).succAbove (π' v i) := by
      intro v i; simp [hπ]
    have hπl : ∀ v, π v (Fin.last m) = k₀ v := by
      intro v; simp [hπ]
    have hyc : ∀ j, y j.castSucc = y' j := fun j ↦ by simp [hy]
    have hyl : y (Fin.last m) = x (Fin.last m) + ∑ j, ξ j • y' j := by simp [hy]
    have hrelπ : ∀ v ∈ P ∪ N, ∀ u ∈ V,
        L v (k₀ v) u = ∑ i, β v (π' v i) * L' v (π' v i) u := fun v hv u hu ↦ by
      rw [hrelV v hv u hu]
      exact (Equiv.sum_comp (π' v) fun i ↦ β v i * L' v i u).symm
    refine ⟨y, ?_, ?_, π, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hyl, add_sub_cancel_left]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hmem : y' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) := by
          have h1 : y' j - x' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) := by
            refine Submodule.span_mono ?_ (hy'x j)
            rintro _ ⟨l, -, rfl⟩
            exact ⟨l.castSucc, Fin.castSucc_lt_last l, rfl⟩
          have h2 : x' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) :=
            Submodule.subset_span ⟨j.castSucc, Fin.castSucc_lt_last j, rfl⟩
          simpa using Submodule.add_mem _ h1 h2
        exact Submodule.smul_mem _ (⟨ξ j, hξR j⟩ : R) hmem
      · rw [hyc]
        refine Submodule.span_mono ?_ (hy'x j)
        rintro _ ⟨l, hl, rfl⟩
        exact ⟨l.castSucc, Fin.castSucc_lt_castSucc_iff.2 hl, rfl⟩
    · have hsub : Submodule.span K (Set.range y') ≤ Submodule.span K (Set.range y) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨j.castSucc, hyc j⟩
      intro j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · have : x (Fin.last m) = y (Fin.last m) - ∑ j, ξ j • y' j := by rw [hyl]; abel
        rw [this]
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) ?_
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (hsub (Submodule.subset_span ⟨j, rfl⟩))
      · exact hsub (hxy' j)
    · intro v hvP i j
      have hv : v ∈ P ∪ N := Or.inl hvP
      obtain ⟨ha, hb, hc⟩ := step_bounds v (fun n ↦ n) (fun n ↦ Nat.cast_nonneg n)
        (fun n f b _ h ↦ apply_sum_fin_le_mul v f h) hA hC.le
        (L₀ := L v (k₀ v)) (L' := fun i ↦ L' v (π' v i)) (β := fun i ↦ β v (π' v i))
        (hrelπ v hv) hy'V (hγ v hv) (fun j ↦ hξP j v hvP)
        (ν' := fun i ↦ ν v ((k₀ v).succAbove (π' v i))) (μ' := fun j ↦ μ v j.castSucc)
        (hν v _) (fun i ↦ hν v _) (fun j ↦ hμ0 v hv _) (fun j ↦ hμ v (Fin.le_last _))
        (fun i ↦ (hred v hv).2.1 (π' v i)) (fun i j ↦ hπ'P v hvP i j)
        (hLx v hv _ _) (fun i ↦ hLx v hv _ _)
      have hνk : 0 ≤ ν v (k₀ v) := (hν v _).le
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hπl, hyl, min_self]
        refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hνk)
          (hμ0 v hv _))
        push_cast
        exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
      · rw [hπl, hyc, min_eq_right (hμ v (Fin.le_last _))]
        refine (ha j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hνk)
          (hμ0 v hv _))
        exact le_max_of_le_right (le_max_left _ _)
      · rw [hπc, hyl, min_eq_left (hμ v (Fin.le_last _))]
        refine (hb i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (hν v _).le) (hμ0 v hv _))
        exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · rw [hπc, hyc]
        refine (hπ'P v hvP i j).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν v _).le)
          (le_min (hμ0 v hv _) (hμ0 v hv _)))
    · intro v hvN i j
      have hv : v ∈ P ∪ N := Or.inr hvN
      obtain ⟨ha, hb, hc⟩ := step_bounds v (fun _ ↦ 1) (fun _ ↦ zero_le_one)
        (fun n f b hb h ↦ by
          rw [one_mul]; exact apply_sum_fin_le_of_isNonarchimedean (hN v hvN) f hb h)
        zero_le_one zero_le_one
        (L₀ := L v (k₀ v)) (L' := fun i ↦ L' v (π' v i)) (β := fun i ↦ β v (π' v i))
        (hrelπ v hv) hy'V (hγ v hv) (fun j ↦ hξN j v hvN)
        (ν' := fun i ↦ ν v ((k₀ v).succAbove (π' v i))) (μ' := fun j ↦ μ v j.castSucc)
        (hν v _) (fun i ↦ hν v _) (fun j ↦ hμ0 v hv _) (fun j ↦ hμ v (Fin.le_last _))
        (fun i ↦ (hred v hv).2.1 (π' v i)) (fun i j ↦ by rw [one_mul]; exact hπ'N v hvN i j)
        (hLx v hv _ _) (fun i ↦ hLx v hv _ _)
      simp only [one_mul, max_self] at ha hb hc
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hπl, hyl, min_self]
        exact hc
      · rw [hπl, hyc, min_eq_right (hμ v (Fin.le_last _))]
        exact ha j
      · rw [hπc, hyl, min_eq_left (hμ v (Fin.le_last _))]
        exact hb i
      · rw [hπc, hyc]
        exact hπ'N v hvN i j

end AbsoluteValue

end Core


theorem LinearIndependent.apply_of_span_eq_top {K V κ : Type*} [Field K] [AddCommGroup V]
    [Module K V] {l : κ → Dual K V} (hl : LinearIndependent K l) {n : ℕ} {x : Fin n → V}
    (hx : Submodule.span K (Set.range x) = ⊤) : LinearIndependent K fun k j ↦ l k (x j) := by
  set Φ : Dual K V →ₗ[K] (Fin n → K) := LinearMap.pi fun j ↦ Dual.eval K V (x j) with hΦ
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro φ hφ
    exact LinearMap.ext_on_range hx fun j ↦ by simpa [hΦ] using congrFun hφ j
  exact hl.map' Φ hker

namespace NumberField

variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]


theorem exists_evertse : ∃ C : ℝ, 0 < C ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ (μ : AbsoluteValue K ℝ → Fin (Fintype.card ι) → ℝ) (ν : AbsoluteValue K ℝ → ι → ℝ),
    (∀ v, Monotone (μ v)) → (∀ v i, 0 < ν v i) →
    (∀ (w : InfinitePlace K) i j, w (L w.1 i (x j)) ≤ ν w.1 i * μ w.1 j) →
    (∀ v ∈ Sfin, ∀ i j, v (L v.1 i (x j)) ≤ ν v.1 i * μ v.1 j) →
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι,
        (∀ (w : InfinitePlace K) i j,
          w (L w.1 (π w.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            C * ν w.1 (π w.1 i) * min (μ w.1 i) (μ w.1 j)) ∧
        ∀ v ∈ Sfin, ∀ i j,
          v (L v.1 (π v.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            ν v.1 (π v.1 i) * min (μ v.1 i) (μ v.1 j) := by
  classical
  obtain ⟨A, hA, happ⟩ := exists_forall_apply_add_le (K := K)
  obtain ⟨C, hC, hcore⟩ :=
    AbsoluteValue.exists_evertse_of_approx (K := K) (E := ι → K) hA (Fintype.card ι)
  refine ⟨C, hC, fun Sfin L hLInf hLFin x hx μ ν hμ hν hInf hFin ↦ ?_⟩
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with he
  -- the `Sfin`-integers
  let R : Subring K :=
    { carrier := {z | ∀ v : FinitePlace K, v ∉ Sfin → v z ≤ 1}
      mul_mem' := fun {a b} ha hb v hv ↦ by
        rw [map_mul]
        calc v a * v b ≤ 1 * 1 := mul_le_mul (ha v hv) (hb v hv) (apply_nonneg _ _) zero_le_one
          _ = 1 := one_mul 1
      one_mem' := fun v _ ↦ by rw [map_one]
      add_mem' := fun {a b} ha hb v hv ↦ (v.add_le a b).trans (max_le (ha v hv) (hb v hv))
      zero_mem' := fun v _ ↦ by rw [map_zero]; exact zero_le_one
      neg_mem' := fun {a} ha v hv ↦ by
        rw [FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
        exact ha v hv }
  set P : Set (AbsoluteValue K ℝ) := Set.range fun w : InfinitePlace K ↦ w.1 with hP
  set N : Set (AbsoluteValue K ℝ) := (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set _) with hN
  have hNna : ∀ v ∈ N, IsNonarchimedean v := by
    rintro _ ⟨u, -, rfl⟩ a b
    exact u.add_le a b
  have happrox : ∀ γ : AbsoluteValue K ℝ → K, ∃ ξ ∈ R, (∀ v ∈ P, v (ξ + γ v) ≤ A) ∧
      ∀ v ∈ N, v (ξ + γ v) ≤ 1 := by
    intro γ
    obtain ⟨ξ, h1, h2, h3⟩ := happ Sfin γ
    refine ⟨ξ, h1, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact h3 w
    · rintro _ ⟨u, hu, rfl⟩
      exact h2 u hu
  have hspan : Submodule.span K (Set.range x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hx]; simp)
  have hrows : ∀ v ∈ P ∪ N, LinearIndependent K fun k j ↦ L v (e k) (x j) := by
    rintro _ (⟨w, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ((hLInf w).comp e e.injective).apply_of_span_eq_top hspan
    · exact ((hLFin u hu).comp e e.injective).apply_of_span_eq_top hspan
  have hbd : ∀ v ∈ P ∪ N, ∀ k j, v (L v (e k) (x j)) ≤ ν v (e k) * μ v j := by
    rintro _ (⟨w, rfl⟩ | ⟨u, hu, rfl⟩) k j
    · exact hInf w (e k) j
    · exact hFin u hu (e k) j
  obtain ⟨y, hyx, -, π, hπP, hπN⟩ := hcore R P N hNna happrox x (fun v k ↦ L v (e k)) μ
    (fun v k ↦ ν v (e k)) hrows hμ (fun v k ↦ hν v _) hbd
  -- the coefficients of `y j` in the `x l`, `l < j`
  have hcoef : ∀ j, ∃ c : Fin (Fintype.card ι) → K,
      (∀ l, ∀ v : FinitePlace K, v ∉ Sfin → v (c l) ≤ 1) ∧
        y j = x j + ∑ l ∈ Finset.Iio j, c l • x l := by
    intro j
    obtain ⟨f, hf, hfx⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 (hyx j)
    refine ⟨fun l ↦ (f l : K), fun l ↦ (f l).2, ?_⟩
    have hsum : ∑ l ∈ Finset.Iio j, (f l : K) • x l = ∑ l, (f l : K) • x l :=
      Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by
        rw [(Finsupp.mem_supported' R f).1 hf l (by simpa using hl)]
        simp
    rw [hsum, ← sub_eq_iff_eq_add', ← hfx, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    rfl
  choose ξ hξ hyξ using hcoef
  refine ⟨ξ, fun i j v hv ↦ hξ i j v hv, fun v ↦ (π v).trans e, fun w i j ↦ ?_,
    fun v hv i j ↦ ?_⟩
  · rw [← hyξ j]
    exact hπP w.1 ⟨w, rfl⟩ i j
  · rw [← hyξ j]
    exact hπN v.1 ⟨v, hv, rfl⟩ i j



end NumberField





































end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/WedgeDomain.lean
section




section

open _root_.Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace exteriorPower

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [NumberField K] in

theorem InfinitePlace.not_isNonarchimedean (w : InfinitePlace K) : ¬ IsNonarchimedean w.1 := by
  intro h
  have h2 := h 1 1
  have : w.1 (1 + 1) = 2 := by
    have := w.map_natCast 2
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at this
    rw [one_add_one_eq_two]
    exact this
  rw [this, map_one, max_self] at h2
  norm_num at h2

omit [NumberField K] [LinearOrder ι] in

theorem linearIndependent_add_sum_smul {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K) :
    LinearIndependent K fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l := by
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l
  have hmem : ∀ n, ∀ j : Fin (Fintype.card ι), (j : ℕ) < n →
      x j ∈ Submodule.span K (Set.range y) := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      have hxj : x j = y j - ∑ l ∈ Finset.Iio j, ξ j l • x l := by simp [y]
      rw [hxj]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.sum_mem _ fun l hl ↦ ?_)
      exact Submodule.smul_mem _ _ (ih l (by rw [Finset.mem_Iio] at hl; omega))
  have hsp : Submodule.span K (Set.range x) = ⊤ :=
    hx.span_eq_top_of_card_eq_finrank' (by simp)
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
  rw [← hsp, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact hmem _ j (Nat.lt_succ_self _)


open scoped Classical in

noncomputable def wedgeExponent (c : AbsoluteValue K ℝ → ι → ℝ)
    (π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι) (μ : ℕ → ℝ) (C Q : ℝ) (k p : ℕ)
    (v : AbsoluteValue K ℝ) (T : Set.powersetCard ι p) : ℝ :=
  ∑ t ∈ (T : Finset ι), c v t + if IsNonarchimedean v then 0 else Real.logb Q
    (C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1)

section Exponent

variable {c : AbsoluteValue K ℝ → ι → ℝ} {π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι}
  {μ : ℕ → ℝ} {C Q : ℝ} {k p : ℕ}

omit [NumberField K] in
private theorem rpow_wedgeExponent_of_isNonarchimedean (hQ : 0 < Q) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (T : Set.powersetCard ι p) :
    Q ^ wedgeExponent c π μ C Q k p v T = ∏ t ∈ (T : Finset ι), Q ^ c v t := by
  simp only [wedgeExponent, hv, ↓reduceIte, add_zero]
  exact Real.rpow_sum_of_pos hQ _ _

omit [NumberField K] in
private theorem rpow_wedgeExponent_of_not_isNonarchimedean (hQ : 0 < Q) (hQ1 : Q ≠ 1)
    {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) (T : Set.powersetCard ι p)
    (hpos : 0 < C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1) :
    Q ^ wedgeExponent c π μ C Q k p v T = (∏ t ∈ (T : Finset ι), Q ^ c v t) *
      (C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
        if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1) := by
  classical
  simp only [wedgeExponent, hv, ↓reduceIte]
  rw [Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_logb hQ hQ1 hpos]

end Exponent


private theorem prod_min_le {N k p : ℕ} {μ : ℕ → ℝ} (hμm : MonotoneOn μ (Set.Iio N))
    (hμp : ∀ j < N, 0 < μ j) {i j : Fin p → ℕ} (hi : ∀ b, i b < N) (hj : ∀ b, j b < N)
    (hk : ∃ b, j b < k) (P : Prop) [Decidable P] (hP : P → ∀ b, k ≤ i b) :
    ∏ b, min (μ (i b)) (μ (j b)) ≤ (if P then μ (k - 1) / μ k else 1) * ∏ b, μ (i b) := by
  have hm0 : ∀ b, 0 ≤ min (μ (i b)) (μ (j b)) := fun b ↦
    le_min (hμp _ (hi b)).le (hμp _ (hj b)).le
  split_ifs with hPt
  · have htop := hP hPt
    obtain ⟨b₀, hb₀⟩ := hk
    have hkN : k < N := (htop b₀).trans_lt (hi b₀)
    have hk0 : 0 < μ k := hμp k hkN
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀),
      ← Finset.mul_prod_erase _ (fun b ↦ μ (i b)) (Finset.mem_univ b₀), ← mul_assoc]
    refine mul_le_mul ?_ (Finset.prod_le_prod (fun b _ ↦ hm0 b) fun b _ ↦ min_le_left _ _)
      (Finset.prod_nonneg fun b _ ↦ hm0 b) ?_
    · calc min (μ (i b₀)) (μ (j b₀)) ≤ μ (j b₀) := min_le_right _ _
        _ ≤ μ (k - 1) := hμm (hj b₀) (by simp only [Set.mem_Iio]; omega) (by omega)
        _ = μ (k - 1) / μ k * μ k := by field_simp
        _ ≤ μ (k - 1) / μ k * μ (i b₀) := by
          refine mul_le_mul_of_nonneg_left (hμm hkN (hi b₀) (htop b₀)) ?_
          exact div_nonneg (hμp _ (by omega)).le hk0.le
    · exact mul_nonneg (div_nonneg (hμp _ (by omega)).le hk0.le) (hμp _ (hi b₀)).le
  · rw [one_mul]
    exact Finset.prod_le_prod (fun b _ ↦ hm0 b) fun b _ ↦ min_le_left _ _


variable (K ι) in

theorem exists_plucker_mem_approxDomain_wedgeForms : ∃ C : ℝ, 0 < C ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ μ : ℕ → ℝ, MonotoneOn μ (Set.Iio (Fintype.card ι)) →
    (∀ j < Fintype.card ι, 0 < μ j) →
    (∀ j, x j ∈ approxModule Sfin L c Q ∧
      (fun i ↦ mixedEmbedding K (x j i)) ∈ μ j • approxBody L c Q) →
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι, ∀ k p : ℕ,
        ∀ J : Set.powersetCard (Fin (Fintype.card ι)) p, (∃ j ∈ J, (j : ℕ) < k) →
          plucker p ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) ∘
              Set.powersetCard.ofFinEmbEquiv.symm J) ∈
            approxDomain Sfin (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π μ C Q k p) Q := by
  obtain ⟨CE, hCE, hev⟩ := exists_evertse K ι
  refine ⟨(Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι, by positivity, ?_⟩
  intro Sfin L hLInf hLFin c Q hQ x hx μ hμm hμp hxm
  classical
  have hQ0 : 0 < Q := by linarith
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  set μ' : AbsoluteValue K ℝ → Fin (Fintype.card ι) → ℝ :=
    fun v j ↦ if IsNonarchimedean v then 1 else μ j with hμ'
  set ν : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦ Q ^ c v i with hν
  have hmono : ∀ v, Monotone (μ' v) := fun v i j hij ↦ by
    by_cases hv : IsNonarchimedean v
    · simp [hμ', hv]
    · simp only [hμ', hv, ↓reduceIte]
      exact hμm i.2 j.2 hij
  have hinf : ∀ (w : InfinitePlace K) i j, w (L w.1 i (x j)) ≤ ν w.1 i * μ' w.1 j := by
    intro w i j
    have h := ((mem_smul_approxBody_iff (hμp j j.2)).1 (hxm j).2) w i
    rw [normAtPlace_sum_mixedEmbedding] at h
    simp only [hμ', hν, InfinitePlace.not_isNonarchimedean w, ↓reduceIte]
    linarith
  have hfin : ∀ v ∈ Sfin, ∀ i j, v (L v.1 i (x j)) ≤ ν v.1 i * μ' v.1 j := by
    intro v hv i j
    have h := (hxm j).1.1 v hv i
    simp only [hμ', hν, hna v, ↓reduceIte, mul_one]
    rwa [abs_of_pos hQ0] at h
  obtain ⟨ξ, hξ, π, hπinf, hπfin⟩ := hev Sfin L hLInf hLFin x hx μ' ν hmono
    (fun v i ↦ Real.rpow_pos_of_pos hQ0 _) hinf hfin
  refine ⟨ξ, hξ, π, fun k p J hJ ↦ ?_⟩
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l with hy
  set eJ := Set.powersetCard.ofFinEmbEquiv.symm J with heJ
  obtain ⟨j₀, hj₀J, hj₀k⟩ := hJ
  obtain ⟨b₀, hb₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j₀).2 hj₀J
  have hbJ : ∃ b, ((eJ b : Fin (Fintype.card ι)) : ℕ) < k := ⟨b₀, by rw [heJ, hb₀]; exact hj₀k⟩
  have hpN : p ≤ Fintype.card ι := by
    have := Finset.card_le_univ (J : Finset (Fin (Fintype.card ι)))
    rwa [Set.powersetCard.card_eq, Fintype.card_fin] at this
  -- the products over `σ` of a subset in order, as products over the subset
  have hperm : ∀ (T : Set.powersetCard ι p) (σ : Equiv.Perm (Fin p)) (g : ι → ℝ),
      ∏ b, g (Set.powersetCard.ofFinEmbEquiv.symm T (σ b)) = ∏ t ∈ (T : Finset ι), g t :=
    fun T σ g ↦ (Equiv.prod_comp σ fun a ↦ g (Set.powersetCard.ofFinEmbEquiv.symm T a)).trans
      (Set.powersetCard.prod_comp_ofFinEmbEquiv_symm T g)
  refine ⟨fun w T ↦ ?_, fun v hv T ↦ ?_, fun v hv s ↦ ?_⟩
  · -- an infinite place: Evertse's bound, a sum of `p!` terms, and the top block
    set eT := Set.powersetCard.ofFinEmbEquiv.symm T with heT
    have hTne : ∀ t ∈ (T : Finset ι), ∃ a, eT a = t := fun t ht ↦
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T t).2 ht
    set P : Prop := ∀ t ∈ (T : Finset ι), k ≤ ((π w.1).symm t : ℕ) with hPdef
    have hμT : 0 < ∏ t ∈ (T : Finset ι), μ ((π w.1).symm t) :=
      Finset.prod_pos fun t _ ↦ hμp _ ((π w.1).symm t).2
    have hρ : 0 < if P then μ (k - 1) / μ k else 1 := by
      split_ifs with hP
      · obtain ⟨a, -⟩ : ∃ a : Fin p, True := ⟨⟨0, by
          have := b₀.2; omega⟩, trivial⟩
        have hk := hP (eT a) ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1
          ⟨a, rfl⟩)
        have hkN := ((π w.1).symm (eT a)).2
        exact div_pos (hμp _ (by omega)) (hμp _ (by omega))
      · exact one_pos
    have hC0 : 0 < (Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι := by positivity
    rw [wedgeForms_plucker, rpow_wedgeExponent_of_not_isNonarchimedean hQ0 hQ.ne'
      (InfinitePlace.not_isNonarchimedean w) T (by positivity)]
    have hterm : ∀ σ : Equiv.Perm (Fin p),
        ∏ b, w.1 ((Matrix.of fun a b ↦ L w.1 (eT a) ((y ∘ eJ) b)) (σ b) b) ≤
          max 1 CE ^ p * ((∏ t ∈ (T : Finset ι), Q ^ c w.1 t) *
            ((if P then μ (k - 1) / μ k else 1) * ∏ t ∈ (T : Finset ι), μ ((π w.1).symm t))) := by
      intro σ
      have hb : ∀ b, w.1 ((Matrix.of fun a b ↦ L w.1 (eT a) ((y ∘ eJ) b)) (σ b) b) ≤
          CE * Q ^ c w.1 (eT (σ b)) * min (μ ((π w.1).symm (eT (σ b)))) (μ (eJ b)) := by
        intro b
        have h := hπinf w ((π w.1).symm (eT (σ b))) (eJ b)
        simp only [Equiv.apply_symm_apply, hμ', hν, InfinitePlace.not_isNonarchimedean w,
          ↓reduceIte] at h
        exact h
      refine (Finset.prod_le_prod (fun b _ ↦ w.1.nonneg _) fun b _ ↦ hb b).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hperm T σ fun t ↦ Q ^ c w.1 t,
        ← hperm T σ fun t ↦ μ ((π w.1).symm t)]
      have hmin := prod_min_le (N := Fintype.card ι) hμm hμp
        (i := fun b ↦ (((π w.1).symm (eT (σ b)) : Fin (Fintype.card ι)) : ℕ))
        (j := fun b ↦ ((eJ b : Fin (Fintype.card ι)) : ℕ)) (fun b ↦ Fin.is_lt _)
        (fun b ↦ Fin.is_lt _) hbJ P fun hP b ↦
          hP _ ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1 ⟨σ b, rfl⟩)
      have hQT : 0 ≤ ∏ t ∈ (T : Finset ι), Q ^ c w.1 t :=
        Finset.prod_nonneg fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le
      calc CE ^ p * (∏ t ∈ (T : Finset ι), Q ^ c w.1 t) *
            ∏ b, min (μ ((π w.1).symm (eT (σ b)))) (μ (eJ b))
          ≤ CE ^ p * (∏ t ∈ (T : Finset ι), Q ^ c w.1 t) * ((if P then μ (k - 1) / μ k else 1) *
              ∏ b, μ ((π w.1).symm (eT (σ b)))) :=
            mul_le_mul_of_nonneg_left hmin (mul_nonneg (by positivity) hQT)
        _ ≤ max 1 CE ^ p * ((∏ t ∈ (T : Finset ι), Q ^ c w.1 t) *
              ((if P then μ (k - 1) / μ k else 1) * ∏ b, μ ((π w.1).symm (eT (σ b))))) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hCE.le (le_max_right _ _) _) ?_
            rw [hperm T σ fun t ↦ μ ((π w.1).symm t)]
            positivity
    refine (w.1.apply_det_le _ hterm).trans ?_
    have hfac : ((p.factorial : ℕ) : ℝ) * max 1 CE ^ p ≤
        (Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι := by
      gcongr
      · exact le_max_left _ _
    calc (p.factorial : ℝ) * (max 1 CE ^ p * ((∏ t ∈ (T : Finset ι), Q ^ c w.1 t) *
          ((if P then μ (k - 1) / μ k else 1) * ∏ t ∈ (T : Finset ι), μ ((π w.1).symm t))))
        = (p.factorial * max 1 CE ^ p) * ((∏ t ∈ (T : Finset ι), Q ^ c w.1 t) *
          ((if P then μ (k - 1) / μ k else 1) * ∏ t ∈ (T : Finset ι), μ ((π w.1).symm t))) := by
          ring
      _ ≤ ((Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι) *
          ((∏ t ∈ (T : Finset ι), Q ^ c w.1 t) *
            ((if P then μ (k - 1) / μ k else 1) * ∏ t ∈ (T : Finset ι), μ ((π w.1).symm t))) := by
          refine mul_le_mul_of_nonneg_right hfac ?_
          have hQT : 0 ≤ ∏ t ∈ (T : Finset ι), Q ^ c w.1 t :=
            Finset.prod_nonneg fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le
          positivity
      _ = _ := by ring
  · -- a place of `Sfin`: the ultrametric bound, exactly
    rw [wedgeForms_plucker, rpow_wedgeExponent_of_isNonarchimedean hQ0 (hna v) T]
    refine AbsoluteValue.apply_det_le_of_isNonarchimedean (hna v) _
      (Finset.prod_nonneg fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le) fun σ ↦ ?_
    rw [← hperm T σ fun t ↦ Q ^ c v.1 t]
    refine Finset.prod_le_prod (fun b _ ↦ v.1.nonneg _) fun b _ ↦ ?_
    have h := hπfin v hv ((π v.1).symm (Set.powersetCard.ofFinEmbEquiv.symm T (σ b))) (eJ b)
    simp only [Equiv.apply_symm_apply, hμ', hν, hna v, ↓reduceIte, min_self, mul_one] at h
    exact h
  · -- outside `Sfin`: the wedge of integral vectors is integral
    have hyint : ∀ j i, v (y j i) ≤ 1 := fun j i ↦ by
      simp only [hy, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (hna v _ _).trans (max_le ((hxm j).1.2 v hv i) ?_)
      refine Finset.sum_induction _ (fun z ↦ v z ≤ 1)
        (fun a b ha hb ↦ (hna v a b).trans (max_le ha hb)) (by simp) fun l _ ↦ ?_
      rw [map_mul]
      calc v (ξ j l) * v (x l i) ≤ 1 * 1 :=
            mul_le_mul (hξ j l v hv) ((hxm l).1.2 v hv i) (v.1.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact apply_plucker_le_one (hna v) (fun b i ↦ hyint _ i) s


open scoped Classical in

private theorem prod_ite_topBlock (σ : Fin (Fintype.card ι) ≃ ι) {k p : ℕ}
    (h : k + p = Fintype.card ι) (r : ℝ) :
    ∏ T : Set.powersetCard ι p,
      (if ∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ) then r else 1) = r := by
  set T₀ := Set.powersetCard.map p σ.toEmbedding (topBlock h) with hT₀
  have hT : ∀ T : Set.powersetCard ι p, (∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ)) ↔ T = T₀ := by
    intro T
    constructor
    · intro hT
      refine Set.powersetCard.eq_iff_subset.2 fun t ht ↦ ?_
      exact (Set.powersetCard.mem_map_iff_mem_range p σ.toEmbedding (topBlock h) t).2
        ⟨σ.symm t, (mem_topBlock h).2 (hT t ht), by simp⟩
    · rintro rfl t ht
      obtain ⟨j, hj, rfl⟩ := (Set.powersetCard.mem_map_iff_mem_range p σ.toEmbedding _ t).1 ht
      simpa using (mem_topBlock h).1 hj
  simp [hT]

omit [LinearOrder ι] in

private theorem prod_symm_eq_prod_range (σ : Fin (Fintype.card ι) ≃ ι) (μ : ℕ → ℝ) :
    ∏ t, μ (σ.symm t) = ∏ j ∈ Finset.range (Fintype.card ι), μ j := by
  rw [Equiv.prod_comp σ.symm (fun j ↦ μ j), Fin.prod_univ_eq_prod_range]


theorem rpow_approxWeight_wedgeExponent (Sfin : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι)
    {μ : ℕ → ℝ} {C Q : ℝ} {k p : ℕ} (hQ : 1 < Q) (hC : 0 < C)
    (hμ : ∀ j < Fintype.card ι, 0 < μ j) (h : k + p = Fintype.card ι) (hp : 0 < p) :
    Q ^ approxWeight Sfin (wedgeExponent c π μ C Q k p) =
      Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
        (C ^ Fintype.card (Set.powersetCard ι p) *
          (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ (Fintype.card ι - 1).choose (p - 1) *
            (μ (k - 1) / μ k)) ^ finrank ℚ K := by
  classical
  have hQ0 : 0 < Q := by linarith
  set e := (Fintype.card ι - 1).choose (p - 1) with he
  set r := μ (k - 1) / μ k with hr
  have hr0 : 0 < r := div_pos (hμ _ (by omega)) (hμ _ (by omega))
  set X : ℝ := C ^ Fintype.card (Set.powersetCard ι p) *
    (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ e * r with hX
  have hprod : 0 < ∏ j ∈ Finset.range (Fintype.card ι), μ j :=
    Finset.prod_pos fun j hj ↦ hμ j (Finset.mem_range.1 hj)
  have hX0 : 0 < X := by positivity
  have hB : ∀ (v : AbsoluteValue K ℝ) (T : Set.powersetCard ι p),
      0 < C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
        (if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then r else 1) := fun v T ↦ by
    have : 0 < ∏ t ∈ (T : Finset ι), μ ((π v).symm t) :=
      Finset.prod_pos fun t _ ↦ hμ _ ((π v).symm t).2
    split_ifs <;> positivity
  have hprodB : ∀ v : AbsoluteValue K ℝ, ∏ T : Set.powersetCard ι p,
      (C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
        (if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then r else 1)) = X := fun v ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Set.powersetCard.prod_prod_mem _ hp, prod_symm_eq_prod_range, prod_ite_topBlock _ h]
  have hfin : ∀ v : FinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponent c π μ C Q k p v.1 T = e * ∑ i, c v.1 i := fun v ↦ by
    have hna : IsNonarchimedean v.1 := fun a b ↦ v.add_le a b
    simp only [wedgeExponent, hna, ↓reduceIte, add_zero]
    rw [Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul]
  have hinf : ∀ w : InfinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponent c π μ C Q k p w.1 T = e * ∑ i, c w.1 i + Real.logb Q X := fun w ↦ by
    simp only [wedgeExponent, InfinitePlace.not_isNonarchimedean w, ↓reduceIte]
    rw [Finset.sum_add_distrib, Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul, ← hprodB w.1,
      Real.logb_prod _ _ fun T _ ↦ (hB w.1 T).ne']
  have hw : approxWeight Sfin (wedgeExponent c π μ C Q k p) =
      e * approxWeight Sfin c + Real.logb Q X * finrank ℚ K := by
    have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (e * ∑ i, c w.1 i + Real.logb Q X) =
        e * (w.mult * ∑ i, c w.1 i) + Real.logb Q X * w.mult := fun w ↦ by ring
    simp only [approxWeight, hinf, hfin, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum]
    ring
  rw [hw, Real.rpow_add hQ0, Real.rpow_mul_natCast hQ0.le, Real.rpow_logb hQ0 hQ.ne' hX0]


open scoped Classical in

theorem rpow_approxWeight_wedgeExponent_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι) {C Q : ℝ} {k p : ℕ} (hQ : 1 < Q)
    (hC : 0 < C) (h : k + p = Fintype.card ι) (hp : 0 < p) :
    Q ^ approxWeight Sfin (wedgeExponent c π
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) ≤
      C ^ (Fintype.card (Set.powersetCard ι p) * finrank ℚ K) *
        (2 ^ (finrank ℚ K * Fintype.card ι) *
          (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
            approxConst Sfin L) ^ (Fintype.card ι - 1).choose (p - 1) *
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ finrank ℚ K := by
  have hQ0 : 0 < Q := by linarith
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set e := (Fintype.card ι - 1).choose (p - 1) with he
  set d := finrank ℚ K with hd
  set a₂ : ℝ := 2 ^ (d * Fintype.card ι) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
      approxConst Sfin L with ha₂
  set lam := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hlam
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  have hlampos : ∀ j < Fintype.card ι, 0 < lam j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hj
  have hup := prod_successiveMinimum_approx_le hLInf hLFin c hQ0
  have hwt := rpow_approxWeight_wedgeExponent Sfin c π (μ := lam) hQ hC hlampos h hp
  set Pr := ∏ j ∈ Finset.range (Fintype.card ι), lam j with hPr
  set r := lam (k - 1) / lam k with hr
  have hr0 : 0 < r := div_pos (hlampos _ (by omega)) (hlampos _ (by omega))
  have hPr0 : 0 < Pr := Finset.prod_pos fun j hj ↦ hlampos j (Finset.mem_range.1 hj)
  have hQw : Q ^ ((e : ℝ) * approxWeight Sfin c) * (Q ^ (-approxWeight Sfin c)) ^ e = 1 := by
    rw [← Real.rpow_mul_natCast hQ0.le, ← Real.rpow_add hQ0]
    ring_nf
    exact Real.rpow_zero Q
  have hPre : (Pr ^ d) ^ e ≤ (a₂ * Q ^ (-approxWeight Sfin c)) ^ e :=
    pow_le_pow_left₀ (by positivity) hup e
  rw [hwt, mul_pow, mul_pow, pow_right_comm Pr e d, pow_mul C M d]
  calc Q ^ ((e : ℝ) * approxWeight Sfin c) * ((C ^ M) ^ d * (Pr ^ d) ^ e * r ^ d)
      ≤ Q ^ ((e : ℝ) * approxWeight Sfin c) * ((C ^ M) ^ d *
          (a₂ * Q ^ (-approxWeight Sfin c)) ^ e * r ^ d) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPre (by positivity)) (by positivity)) (by positivity)
    _ = (C ^ M) ^ d * a₂ ^ e * r ^ d *
          (Q ^ ((e : ℝ) * approxWeight Sfin c) * (Q ^ (-approxWeight Sfin c)) ^ e) := by ring
    _ = (C ^ M) ^ d * a₂ ^ e * r ^ d := by rw [hQw, mul_one]




omit [NumberField K] [Fintype ι] [LinearOrder ι] in

private theorem prod_Ico_div {μ : ℕ → ℝ} {R N : ℕ} (hR : 0 < R) (hμ : ∀ j < N, 0 < μ j) :
    ∀ n, R + n ≤ N → ∏ k ∈ Finset.Ico R (R + n), μ (k - 1) / μ k = μ (R - 1) / μ (R + n - 1) := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [add_zero, Finset.Ico_self, Finset.prod_empty, div_self (hμ _ (by omega)).ne']
  | succ n ih =>
    intro h
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), ih (by omega),
      show R + n + 1 - 1 = R + n by omega]
    have h1 := hμ (R + n - 1) (by omega)
    have h2 := hμ (R + n) (by omega)
    field_simp

omit [NumberField K] [Fintype ι] [LinearOrder ι] in

theorem exists_div_pow_le_inv {μ : ℕ → ℝ} {R N : ℕ} (hR : 0 < R) (hRN : R < N)
    (hμ : ∀ j < N, 0 < μ j) (hR1 : μ (R - 1) ≤ 1) :
    ∃ k, R ≤ k ∧ k < N ∧ (μ (k - 1) / μ k) ^ (N - R) ≤ (μ (N - 1))⁻¹ := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Ico R N) (fun k ↦ μ (k - 1) / μ k)
    ⟨R, Finset.mem_Ico.2 ⟨le_rfl, hRN⟩⟩
  obtain ⟨hRk, hkN⟩ := Finset.mem_Ico.1 hk
  refine ⟨k, hRk, hkN, ?_⟩
  have hpos : ∀ j ∈ Finset.Ico R N, 0 < μ (j - 1) / μ j := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
    exact div_pos (hμ _ (by omega)) (hμ _ h2)
  calc (μ (k - 1) / μ k) ^ (N - R) = ∏ _j ∈ Finset.Ico R N, μ (k - 1) / μ k := by
        rw [Finset.prod_const, Nat.card_Ico]
    _ ≤ ∏ j ∈ Finset.Ico R N, μ (j - 1) / μ j :=
        Finset.prod_le_prod (fun _ _ ↦ (hpos k hk).le) fun j hj ↦ hmin j hj
    _ = μ (R - 1) / μ (N - 1) := by
        have := prod_Ico_div hR hμ (N - R) (by omega)
        rwa [show R + (N - R) = N by omega] at this
    _ ≤ (μ (N - 1))⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_pos.2 (hμ _ (by omega))).le hR1






end NumberField













end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/LinearFormValue.lean
section




section

noncomputable section

open Finset Real Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section FiniteSupport

variable {ι : Type*} [Finite ι]






theorem finprod_le_prod_of_le_one_outside {α : Type*} {f : α → ℝ} (s : Finset α)
    (hf0 : ∀ a, 0 ≤ f a) (hf : ∀ a ∉ s, f a ≤ 1) (hfin : Function.HasFiniteMulSupport f) :
    ∏ᶠ a, f a ≤ ∏ a ∈ s, f a := by
  have h1 : Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
    refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
    simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
    exact ha.1
  have h2 : (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
    rw [← finprod_mem_def, finprod_mem_coe_finset]
  rw [← h2]
  refine finprod_le_finprod hfin hf0 h1 fun a ↦ ?_
  by_cases ha : a ∈ s
  · rw [Set.mulIndicator_of_mem (by exact_mod_cast ha)]
  · rw [Set.mulIndicator_of_notMem (by exact_mod_cast ha)]
    exact hf a ha

end FiniteSupport



































end NumberField









end
end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/SubspaceHeightBounds.lean
section




section

noncomputable section

open Finset Module exteriorPower Matrix Real NumberField Height

namespace Finset




theorem exists_one_le_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ s, f a ≤ C := by
  classical
  have hnn : (0 : ℝ) ≤ ∑ a ∈ s, |f a| := Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  refine ⟨1 + ∑ a ∈ s, |f a|, by linarith, fun a ha ↦ ?_⟩
  have h1 : |f a| ≤ ∑ b ∈ s, |f b| :=
    Finset.single_le_sum (f := fun b ↦ |f b|) (fun b _ ↦ abs_nonneg _) ha
  have := le_abs_self (f a)
  linarith

end Finset

namespace LinearMap

variable {K : Type*} [Field K] {ι : Type*} [Finite ι]


theorem exists_inverse_forms {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ e : ι → Dual K (ι → K), ∀ (x : ι → K) (i : ι), e i (fun k ↦ l k x) = x i := by
  obtain ⟨u, hu⟩ : IsUnit (LinearMap.pi l : Module.End K (ι → K)) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl))
  refine ⟨fun i ↦ (Pi.basisFun K ι).coord i ∘ₗ (↑u⁻¹ : Module.End K (ι → K)), fun x i ↦ ?_⟩
  have hx : (fun k ↦ l k x) = (u : Module.End K (ι → K)) x := by rw [hu]; rfl
  have h1 : (↑u⁻¹ : Module.End K (ι → K)) ((u : Module.End K (ι → K)) x) = x := by
    calc (↑u⁻¹ : Module.End K (ι → K)) ((u : Module.End K (ι → K)) x)
        = ((↑u⁻¹ * ↑u : Module.End K (ι → K))) x := rfl
      _ = x := by rw [u.inv_mul]; rfl
  simp [hx, h1]

end LinearMap

namespace AbsoluteValue

variable {K : Type*} [Field K] {ρ : Type*} [Fintype ρ] [Nonempty ρ]

omit [Nonempty ρ] in

theorem apply_sum_mul_le (v : AbsoluteValue K ℝ) (a z : ρ → K) :
    v (∑ s, a s * z s) ≤ (Fintype.card ρ : ℝ) * ((⨆ s, v (a s)) * ⨆ s, v (z s)) := by
  have hb : ∀ s, v (a s) * v (z s) ≤ (⨆ t, v (a t)) * ⨆ t, v (z t) := fun s ↦
    mul_le_mul (Finite.le_ciSup_of_le s le_rfl) (Finite.le_ciSup_of_le s le_rfl) (v.nonneg _)
      (le_trans (v.nonneg (a s)) (Finite.le_ciSup_of_le s le_rfl))
  calc v (∑ s, a s * z s) ≤ ∑ s, v (a s * z s) := v.sum_le _ _
    _ = ∑ s, v (a s) * v (z s) := by simp [map_mul]
    _ ≤ ∑ _s : ρ, (⨆ t, v (a t)) * ⨆ t, v (z t) := Finset.sum_le_sum fun s _ ↦ hb s
    _ = (Fintype.card ρ : ℝ) * ((⨆ s, v (a s)) * ⨆ s, v (z s)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]



end AbsoluteValue


theorem Module.Dual.apply_eq_sum {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Dual K (ι → K)) (x : ι → K) : f x = ∑ k, x k * f (Pi.single k 1) := by
  conv_lhs => rw [← (Pi.basisFun K ι).sum_repr x]
  simp [map_sum]


theorem NumberField.exists_one_le_forall_apply_le {K : Type*} [Field K] {ι : Type*} [Finite ι]
    [Nonempty ι] (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (x : ι → K) (b : ℝ), 0 ≤ b → (∀ k, v (l k x) ≤ b) →
      ∀ i, v (x i) ≤ B * b := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := LinearMap.exists_inverse_forms hl
  obtain ⟨B₀, hB₀, hB⟩ := Finset.exists_one_le_forall_le (univ : Finset (ι × ι))
    fun p ↦ v (e p.1 (Pi.single p.2 1))
  refine ⟨(Fintype.card ι : ℝ) * B₀, ?_, fun x b hb hx i ↦ ?_⟩
  · have : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
    nlinarith
  · have hxi : x i = ∑ k, (l k x) * e i (Pi.single k 1) := by
      rw [← Module.Dual.apply_eq_sum (e i) (fun k ↦ l k x), he x i]
    rw [hxi]
    refine (AbsoluteValue.apply_sum_mul_le v (fun k ↦ l k x) (fun k ↦ e i (Pi.single k 1))).trans ?_
    have h1 : (⨆ k, v (l k x)) ≤ b := Real.iSup_le hx hb
    have h2 : (⨆ k, v (e i (Pi.single k 1))) ≤ B₀ :=
      Real.iSup_le (fun k ↦ hB (i, k) (mem_univ _)) (le_trans zero_le_one hB₀)
    have h3 : (0 : ℝ) ≤ ⨆ k, v (l k x) :=
      le_trans (v.nonneg (l (Classical.ofNonempty) x)) (Finite.le_ciSup_of_le _ le_rfl)
    have h5 : (0 : ℝ) ≤ ⨆ k, v (e i (Pi.single k 1)) :=
      le_trans (v.nonneg (e i (Pi.single Classical.ofNonempty 1)))
        (Finite.le_ciSup_of_le _ le_rfl)
    have hkey : (⨆ s, v (l s x)) * (⨆ s, v (e i (Pi.single s 1))) ≤ b * B₀ :=
      mul_le_mul h1 h2 h5 hb
    have h4 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card ι : ℝ) * ((⨆ s, v (l s x)) * ⨆ s, v (e i (Pi.single s 1)))
        ≤ (Fintype.card ι : ℝ) * (b * B₀) := by nlinarith
      _ = (Fintype.card ι : ℝ) * B₀ * b := by ring


namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
  [Nonempty ι] {n : ℕ} {S₀ : Finset (FinitePlace K)}
  {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ}








theorem prod_mul_rpow_pow {A Q : ℝ} (hQ : 0 < Q) {α : Type*} (s : Finset α) (f : α → ℝ)
    (m : α → ℕ) :
    ∏ a ∈ s, (A * Q ^ f a) ^ m a = A ^ (∑ a ∈ s, m a) * Q ^ (∑ a ∈ s, f a * m a) := by
  rw [Real.rpow_sum_of_pos hQ, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [mul_pow, ← Real.rpow_natCast (Q ^ f a) (m a), ← Real.rpow_mul hQ.le]















end NumberField

end
end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/MinimaBounds.lean
section




section

open Finset Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Nonempty ι]
  {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}


theorem exists_pos_forall_one_le_mul_pow_rpow [Finite ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∃ W : ℝ, ∀ Q t : ℝ, 1 ≤ Q → 0 < t → ∀ x : ι → K, x ≠ 0 →
      (∀ (w : InfinitePlace K) (i : ι), w (L w.1 i x) ≤ t * Q ^ c w.1 i) →
      (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ Q ^ c v.1 i) →
      (∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1) →
      1 ≤ A * t ^ finrank ℚ K * Q ^ W := by
  classical
  choose AI hAI1 hAI using fun w : InfinitePlace K ↦
    NumberField.exists_one_le_forall_apply_le w.1 (hLInf w)
  choose AF hAF1 hAF using fun v : {v : FinitePlace K // v ∈ Sfin} ↦
    NumberField.exists_one_le_forall_apply_le v.1.1 (hLFin v.1 v.2)
  obtain ⟨A₁, hA₁, hA₁le⟩ := Finset.exists_one_le_forall_le (univ : Finset (InfinitePlace K)) AI
  obtain ⟨A₂, hA₂, hA₂le⟩ :=
    Finset.exists_one_le_forall_le (univ : Finset {v : FinitePlace K // v ∈ Sfin}) AF
  set A' : ℝ := A₁ * A₂ with hA'
  have hA'1 : 1 ≤ A' := by nlinarith
  refine ⟨A' ^ (finrank ℚ K + #Sfin), by positivity,
    ∑ w : InfinitePlace K, (w.mult : ℝ) * (⨆ i, c w.1 i) + ∑ v ∈ Sfin, (⨆ i, c v.1 i), ?_⟩
  intro Q t hQ ht x hx hinf hfin hout
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ i, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun i ↦ v.nonneg _
  have hcle : ∀ (v : AbsoluteValue K ℝ) (i : ι), Q ^ c v i ≤ Q ^ (⨆ i, c v i) := fun v i ↦
    Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le i le_rfl)
  have hI : ∀ w : InfinitePlace K, (⨆ i, w (x i)) ≤ A' * (t * Q ^ (⨆ i, c w.1 i)) := by
    intro w
    have hb : ∀ k, w.1 (L w.1 k x) ≤ t * Q ^ (⨆ i, c w.1 i) := fun k ↦
      (hinf w k).trans (by nlinarith [hcle w.1 k, Real.rpow_nonneg hQ0.le (c w.1 k)])
    have hb0 : (0 : ℝ) ≤ t * Q ^ (⨆ i, c w.1 i) := by positivity
    refine Real.iSup_le (fun i ↦ le_trans (hAI w x _ hb0 hb i) ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (le_trans (hA₁le w (mem_univ w)) (le_mul_of_one_le_right (by linarith) hA₂)) hb0
  have hF : ∀ v ∈ Sfin, (⨆ i, v (x i)) ≤ A' * Q ^ (⨆ i, c v.1 i) := by
    intro v hv
    have hb : ∀ k, v.1 (L v.1 k x) ≤ Q ^ (⨆ i, c v.1 i) := fun k ↦ (hfin v hv k).trans (hcle v.1 k)
    have hb0 : (0 : ℝ) ≤ Q ^ (⨆ i, c v.1 i) := Real.rpow_nonneg hQ0.le _
    refine Real.iSup_le (fun i ↦ le_trans (hAF ⟨v, hv⟩ x _ hb0 hb i) ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (le_trans (hA₂le ⟨v, hv⟩ (mem_univ _)) (le_mul_of_one_le_left (by linarith) hA₁)) hb0
  have hO : ∀ v : FinitePlace K, v ∉ Sfin → (⨆ i, v (x i)) ≤ 1 := fun v hv ↦
    Real.iSup_le (fun i ↦ hout v hv i) zero_le_one
  have hkey : Height.mulHeight x ≤ A' ^ (finrank ℚ K + #Sfin) * t ^ finrank ℚ K *
      Q ^ (∑ w : InfinitePlace K, (w.mult : ℝ) * (⨆ i, c w.1 i) + ∑ v ∈ Sfin, (⨆ i, c v.1 i)) := by
    rw [NumberField.mulHeight_eq hx]
    have h1 : (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult)
        ≤ ∏ w : InfinitePlace K, (A' * t * Q ^ (⨆ i, c w.1 i)) ^ w.mult :=
      Finset.prod_le_prod (fun w _ ↦ pow_nonneg (hnn w.1) _)
        fun w _ ↦ pow_le_pow_left₀ (hnn w.1) (by rw [mul_assoc]; exact hI w) _
    have h2 : (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ≤ ∏ v ∈ Sfin, A' * Q ^ (⨆ i, c v.1 i) := by
      refine le_trans (finprod_le_prod_of_le_one_outside Sfin (fun v ↦ hnn v.1) hO
        (FinitePlace.hasFiniteMulSupport_iSup hx)) ?_
      exact Finset.prod_le_prod (fun v _ ↦ hnn v.1) fun v hv ↦ hF v hv
    have h3 : (0 : ℝ) ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := finprod_nonneg fun v ↦ hnn v.1
    have h4 : (0 : ℝ) ≤ ∏ w : InfinitePlace K, (A' * t * Q ^ (⨆ i, c w.1 i)) ^ w.mult :=
      Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _
    refine le_trans (mul_le_mul h1 h2 h3 h4) ?_
    rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ ⨆ i, c w.1 i) (fun w ↦ w.mult),
      show (∏ v ∈ Sfin, A' * Q ^ (⨆ i, c v.1 i))
          = ∏ v ∈ Sfin, (A' * Q ^ (⨆ i, c v.1 i)) ^ (fun _ : FinitePlace K ↦ 1) v from by simp,
      prod_mul_rpow_pow hQ0 Sfin (fun v : FinitePlace K ↦ ⨆ i, c v.1 i) (fun _ ↦ 1)]
    rw [mul_mul_mul_comm, ← Real.rpow_add hQ0]
    have hmult : ∑ w : InfinitePlace K, w.mult = finrank ℚ K := by
      rw [← NumberField.totalWeight_eq_sum_mult K, NumberField.totalWeight_eq_finrank]
    have hcard : ∑ _v ∈ Sfin, 1 = #Sfin := by simp
    have he1 : (∑ a : InfinitePlace K, (⨆ i, c a.1 i) * (a.mult : ℝ))
        = ∑ w : InfinitePlace K, (w.mult : ℝ) * ⨆ i, c w.1 i :=
      Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
    have he2 : (∑ a ∈ Sfin, (⨆ i, c a.1 i) * (((1 : ℕ) : ℝ))) = ∑ v ∈ Sfin, ⨆ i, c v.1 i :=
      Finset.sum_congr rfl fun v _ ↦ by push_cast; ring
    rw [hmult, hcard, he1, he2, mul_pow, pow_add]
    exact le_of_eq (by ring)
  linarith [Height.one_le_mulHeight x, hkey]

variable [Fintype ι]

open scoped Classical in

theorem exists_pos_forall_rpow_le_successiveMinimum
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∃ Q₁ : ℝ, 1 ≤ Q₁ ∧ ∀ Q : ℝ, Q₁ ≤ Q →
      Q ^ (-B) ≤ successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) 0 := by
  obtain ⟨A, hA, W, hW⟩ := exists_pos_forall_one_le_mul_pow_rpow hLInf hLFin c
  have hd : 0 < finrank ℚ K := finrank_pos
  have hd0 : ((finrank ℚ K : ℝ)) ≠ 0 := by positivity
  refine ⟨(max W 0 + 1) / finrank ℚ K, by positivity, max 1 A, le_max_left _ _, fun Q hQ ↦ ?_⟩
  set B : ℝ := (max W 0 + 1) / finrank ℚ K with hB
  have hQ1 : (1 : ℝ) ≤ Q := le_trans (le_max_left _ _) hQ
  have hQA : A ≤ Q := le_trans (le_max_right _ _) hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ1
  have hBd : B * finrank ℚ K = max W 0 + 1 := div_mul_cancel₀ _ hd0
  have hprod : A * Q ^ (W - B * finrank ℚ K) ≤ 1 := by
    have h1 : Q ^ (W - B * finrank ℚ K) ≤ Q ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [hBd]; linarith [le_max_left W 0])
    rw [Real.rpow_neg hQ0.le, Real.rpow_one] at h1
    have h2 : A * Q⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hQ0, one_mul]
      exact hQA
    nlinarith [Real.rpow_nonneg hQ0.le (W - B * finrank ℚ K)]
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  refine le_successiveMinimum _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
    (isBounded_approxBody hLInf c Q) Fintype.card_pos ?_
  intro t ht x hx hind
  by_contra hcon
  push Not at hcon
  have hne : x 0 ≠ 0 := hind.ne_zero 0
  have hinf : ∀ (w : InfinitePlace K) (i : ι), w (L w.1 i (x 0)) ≤ t * Q ^ c w.1 i := by
    intro w i
    have h := (mem_smul_approxBody_iff ht).1 (hx 0).2 w i
    rwa [normAtPlace_sum_mixedEmbedding] at h
  have hfin : ∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i (x 0)) ≤ Q ^ c v.1 i := by
    intro v hv i
    have h := (hx 0).1.1 v hv i
    rwa [abs_of_pos hQ0] at h
  have hkey := hW Q t hQ1 ht (x 0) hne hinf hfin (hx 0).1.2
  have hpow : t ^ finrank ℚ K < Q ^ (-(B * finrank ℚ K)) := by
    have h1 : t ^ finrank ℚ K < (Q ^ (-B)) ^ finrank ℚ K :=
      pow_lt_pow_left₀ hcon ht.le hd.ne'
    rwa [← Real.rpow_natCast (Q ^ (-B)) (finrank ℚ K), ← Real.rpow_mul hQ0.le,
      show -B * (finrank ℚ K : ℝ) = -(B * finrank ℚ K) by ring] at h1
  have hQW : (0 : ℝ) < Q ^ W := Real.rpow_pos_of_pos hQ0 _
  have hchain : A * t ^ finrank ℚ K * Q ^ W < A * Q ^ (W - B * finrank ℚ K) := by
    have heq : A * Q ^ (-(B * (finrank ℚ K : ℝ))) * Q ^ W = A * Q ^ (W - B * finrank ℚ K) := by
      rw [mul_assoc, ← Real.rpow_add hQ0]
      ring_nf
    have h1 : A * t ^ finrank ℚ K < A * Q ^ (-(B * (finrank ℚ K : ℝ))) :=
      mul_lt_mul_of_pos_left hpow hA
    have h2 := mul_lt_mul_of_pos_right h1 hQW
    rwa [heq] at h2
  linarith

theorem _root_.Real.rpow_le_of_pow_le_rpow {x Q a b : ℝ} {d : ℕ} (hQ : 1 ≤ Q) (hx : 0 ≤ x)
    (hd : d ≠ 0) (h : x ^ d ≤ Q ^ a) (hab : a ≤ b * d) : x ≤ Q ^ b := by
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ
  have h1 : Q ^ a ≤ (Q ^ b) ^ d := by
    rw [← Real.rpow_natCast (Q ^ b) d, ← Real.rpow_mul hQ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hQ hab
  exact (pow_le_pow_iff_left₀ hx (Real.rpow_nonneg hQ0.le b) hd).1 (h.trans h1)

open scoped Classical in

theorem exists_pos_forall_rpow_le_successiveMinimum_le
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∃ Q₁ : ℝ, 1 ≤ Q₁ ∧ ∀ Q : ℝ, Q₁ ≤ Q → ∀ j < Fintype.card ι,
      Q ^ (-B) ≤ successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ∧
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ≤ Q ^ B := by
  obtain ⟨B₀, hB₀, Q₁, hQ₁, hlow⟩ := exists_pos_forall_rpow_le_successiveMinimum hLInf hLFin c
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  have hd0 : 0 < d := finrank_pos
  have hN0 : 0 < N := Fintype.card_pos
  set A₂ : ℝ := 2 ^ (d * N) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N) / approxConst Sfin L with hA₂
  set m : ℕ := N - 1 with hm
  have hmN : m + 1 = N := by omega
  set W : ℝ := approxWeight Sfin c with hW
  set B : ℝ := max B₀ ((|W| + B₀ * m * d + 1) / d) with hBdef
  have hB : 0 < B := lt_of_lt_of_le hB₀ (le_max_left _ _)
  refine ⟨B, hB, max Q₁ (max A₂ 1), le_trans hQ₁ (le_max_left _ _), fun Q hQ j hj ↦ ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ
  have hQA₂ : A₂ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
  have hQQ₁ : Q₁ ≤ Q := le_trans (le_max_left _ _) hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ1
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  set μ : ℕ → ℝ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hmono : ∀ i j : ℕ, i ≤ j → j < N → μ i ≤ μ j := fun i j hij hjN ↦
    successiveMinimum_le_of_le _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
      ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
      (isBounded_approxBody hLInf c Q) hij hjN
  have hlow0 : Q ^ (-B₀) ≤ μ 0 := hlow Q hQQ₁
  have hlowj : ∀ i, i < N → Q ^ (-B₀) ≤ μ i := fun i hi ↦ le_trans hlow0 (hmono 0 i (by omega) hi)
  have hnneg : ∀ i, 0 ≤ μ i := fun i ↦ successiveMinimum_nonneg _ _ _
  have hupper : μ m ≤ Q ^ B := by
    have hprod := prod_successiveMinimum_approx_le hLInf hLFin c hQ0
    have hsplit : ∏ i ∈ Finset.range N, μ i = (∏ i ∈ Finset.range m, μ i) * μ m := by
      conv_lhs => rw [← hmN]
      rw [Finset.prod_range_succ]
    have hge : (Q ^ (-B₀)) ^ m ≤ ∏ i ∈ Finset.range m, μ i := by
      have := Finset.prod_le_prod (s := Finset.range m) (f := fun _ ↦ Q ^ (-B₀)) (g := μ)
        (fun i _ ↦ Real.rpow_nonneg hQ0.le _)
        (fun i hi ↦ hlowj i (by rw [Finset.mem_range] at hi; omega))
      rwa [Finset.prod_const, Finset.card_range] at this
    have hmid : (Q ^ (-B₀)) ^ m * μ m ≤ ∏ i ∈ Finset.range N, μ i := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hge (hnneg _)
    have hpowle : ((Q ^ (-B₀)) ^ m * μ m) ^ d ≤ A₂ * Q ^ (-W) :=
      le_trans (pow_le_pow_left₀
        (mul_nonneg (pow_nonneg (Real.rpow_nonneg hQ0.le _) _) (hnneg _)) hmid d) hprod
    have hQpow : ((Q ^ (-B₀)) ^ m) ^ d = Q ^ (-(B₀ * m * d)) := by
      rw [← Real.rpow_natCast (Q ^ (-B₀)) m, ← Real.rpow_mul hQ0.le,
        ← Real.rpow_natCast (Q ^ (-B₀ * (m : ℝ))) d, ← Real.rpow_mul hQ0.le]
      ring_nf
    have h1 : Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d ≤ A₂ * Q ^ (-W) := by
      rw [← hQpow, ← mul_pow]
      exact hpowle
    have h2 : A₂ * Q ^ (-W) ≤ Q ^ (1 + |W|) := by
      have hle : Q ^ (-W) ≤ Q ^ |W| := Real.rpow_le_rpow_of_exponent_le hQ1 (neg_le_abs _)
      have h := mul_le_mul hQA₂ hle (Real.rpow_nonneg hQ0.le _) hQ0.le
      rwa [show Q * Q ^ |W| = Q ^ (1 + |W|) by rw [Real.rpow_add hQ0, Real.rpow_one]] at h
    have hkey : μ m ^ d ≤ Q ^ (|W| + B₀ * m * d + 1) := by
      have h4 : μ m ^ d = Q ^ (B₀ * (m : ℝ) * d) * (Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d) := by
        rw [← mul_assoc, ← Real.rpow_add hQ0, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [h4]
      have h5 : Q ^ (B₀ * (m : ℝ) * d) * (Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d)
          ≤ Q ^ (B₀ * (m : ℝ) * d) * Q ^ (1 + |W|) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.rpow_nonneg hQ0.le _)
      refine le_trans h5 (le_of_eq ?_)
      rw [← Real.rpow_add hQ0]
      ring_nf
    refine Real.rpow_le_of_pow_le_rpow hQ1 (hnneg _) hd0.ne' hkey ?_
    have hle : (|W| + B₀ * m * d + 1) / d ≤ B := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at hle
    linarith
  refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le hQ1 ?_) (hlowj j hj),
    le_trans (hmono j m (by omega) (by omega)) hupper⟩
  have : B₀ ≤ B := le_max_left _ _
  linarith

end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/WedgeExponentBound.lean
section




section

open Finset Module NumberField NumberField.mixedEmbedding exteriorPower

namespace Real


theorem abs_logb_le {Q X G : ℝ} (hQ : 1 < Q) (hX : 0 < X) (h1 : Q ^ (-G) ≤ X) (h2 : X ≤ Q ^ G) :
    |Real.logb Q X| ≤ G := by
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [Real.logb, le_div_iff₀ hlogQ]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hQ0 (-G)) h1
    rwa [Real.log_rpow hQ0] at h
  · rw [Real.logb, div_le_iff₀ hlogQ]
    have h := Real.log_le_log hX h2
    rwa [Real.log_rpow hQ0] at h


theorem le_div_of_rpow_pow_le {a W Q C : ℝ} {s N : ℕ} (hQ : 1 < Q) (hs : 0 < s)
    (hsN : s ≤ N ^ 2) (hW : W < 0) (hC : 1 ≤ C)
    (hlogQ : 2 * Real.log C ≤ (-W) * Real.log Q) (h : (Q ^ a) ^ s ≤ C * Q ^ W) :
    a ≤ W / (2 * (N : ℝ) ^ 2) := by
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ
  have hlog : 0 < Real.log Q := Real.log_pos hQ
  have hpow : (Q ^ a) ^ s = Q ^ (a * s) := by
    rw [← Real.rpow_natCast (Q ^ a) s, ← Real.rpow_mul hQ0.le]
  rw [hpow] at h
  have hlogle : a * s * Real.log Q ≤ Real.log C + W * Real.log Q := by
    have hle := Real.log_le_log (Real.rpow_pos_of_pos hQ0 _) h
    rwa [Real.log_rpow hQ0, Real.log_mul (by linarith) (Real.rpow_pos_of_pos hQ0 W).ne',
      Real.log_rpow hQ0] at hle
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsN' : (s : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hsN
  have hN0 : (0 : ℝ) < (N : ℝ) ^ 2 := lt_of_lt_of_le hs0 hsN'
  have hhalf : a * s ≤ W / 2 := by
    have : a * s * Real.log Q ≤ (W / 2) * Real.log Q := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hlog
  have hwc : a < 0 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  have hstep : a * (2 * (N : ℝ) ^ 2) ≤ a * (2 * s) :=
    mul_le_mul_of_nonpos_left (by linarith) hwc.le
  nlinarith

end Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [NumberField K] in
open scoped Classical in

theorem abs_wedgeExponent_sub_sum_le {c : AbsoluteValue K ℝ → ι → ℝ}
    {π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q B : ℝ} {k p : ℕ}
    (hQ : 1 < Q) (hCQ : C ≤ Q) (hQC : 1 ≤ C * Q) (hB : 0 ≤ B)
    (hk : k < Fintype.card ι) (hp : p ≤ Fintype.card ι)
    (hμlow : ∀ j, j < Fintype.card ι → Q ^ (-B) ≤ μ j)
    (hμhigh : ∀ j, j < Fintype.card ι → μ j ≤ Q ^ B)
    (v : AbsoluteValue K ℝ) (T : Set.powersetCard ι p) :
    |wedgeExponent c π μ C Q k p v T - ∑ t ∈ (T : Finset ι), c v t|
      ≤ 1 + B * Fintype.card ι + 2 * B := by
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ
  have hG : (0 : ℝ) ≤ 1 + B * Fintype.card ι + 2 * B := by positivity
  by_cases hv : IsNonarchimedean v
  · simp only [wedgeExponent, hv, ↓reduceIte, add_zero, sub_self, abs_zero]
    exact hG
  · rw [wedgeExponent, add_sub_cancel_left]
    simp only [hv, ↓reduceIte]
    have hμ0 : ∀ j, j < Fintype.card ι → 0 < μ j := fun j hj ↦
      lt_of_lt_of_le (Real.rpow_pos_of_pos hQ0 _) (hμlow j hj)
    set X : ℝ := C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1 with hX
    have hC0 : 0 < C := by nlinarith
    have hprodpos : 0 < ∏ t ∈ (T : Finset ι), μ ((π v).symm t) :=
      Finset.prod_pos fun t _ ↦ hμ0 _ ((π v).symm t).2
    have hcard : (T : Finset ι).card = p := Set.powersetCard.card_eq T
    have hprodle : (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) ≤ Q ^ (B * Fintype.card ι) := by
      have h1 : (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) ≤ ∏ _t ∈ (T : Finset ι), Q ^ B :=
        Finset.prod_le_prod (fun t _ ↦ (hμ0 _ ((π v).symm t).2).le)
          fun t _ ↦ hμhigh _ ((π v).symm t).2
      rw [Finset.prod_const, hcard, ← Real.rpow_natCast (Q ^ B) p, ← Real.rpow_mul hQ0.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hQ.le
        (by have : (p : ℝ) ≤ Fintype.card ι := by exact_mod_cast hp
            nlinarith))
    have hprodge : Q ^ (-(B * Fintype.card ι)) ≤ ∏ t ∈ (T : Finset ι), μ ((π v).symm t) := by
      have h1 : (∏ _t ∈ (T : Finset ι), Q ^ (-B)) ≤ ∏ t ∈ (T : Finset ι), μ ((π v).symm t) :=
        Finset.prod_le_prod (fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le)
          fun t _ ↦ hμlow _ ((π v).symm t).2
      rw [Finset.prod_const, hcard, ← Real.rpow_natCast (Q ^ (-B)) p, ← Real.rpow_mul hQ0.le] at h1
      refine le_trans (Real.rpow_le_rpow_of_exponent_le hQ.le ?_) h1
      have : (p : ℝ) ≤ Fintype.card ι := by exact_mod_cast hp
      nlinarith
    have hρpos : (0 : ℝ) < if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ)
        then μ (k - 1) / μ k else 1 := by
      split_ifs
      · exact div_pos (hμ0 _ (by omega)) (hμ0 _ hk)
      · exact one_pos
    have hρle : (if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1)
        ≤ Q ^ (2 * B) := by
      have h2B : Q ^ B / Q ^ (-B) = Q ^ (2 * B) := by
        rw [← Real.rpow_sub hQ0]
        ring_nf
      split_ifs
      · rw [← h2B, div_le_div_iff₀ (hμ0 k hk) (Real.rpow_pos_of_pos hQ0 _)]
        exact mul_le_mul (hμhigh _ (by omega)) (hμlow k hk) (Real.rpow_nonneg hQ0.le _)
          (Real.rpow_nonneg hQ0.le _)
      · calc (1 : ℝ) = Q ^ (0 : ℝ) := (Real.rpow_zero Q).symm
          _ ≤ Q ^ (2 * B) := Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith)
    have hρge : Q ^ (-(2 * B))
        ≤ if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1 := by
      have h2B : Q ^ (-B) / Q ^ B = Q ^ (-(2 * B)) := by
        rw [← Real.rpow_sub hQ0]
        ring_nf
      split_ifs
      · rw [← h2B, div_le_div_iff₀ (Real.rpow_pos_of_pos hQ0 _) (hμ0 k hk)]
        exact mul_le_mul (hμlow _ (by omega)) (hμhigh k hk) (hμ0 k hk).le
          (hμ0 _ (by omega)).le
      · exact Real.rpow_le_one_of_one_le_of_nonpos hQ.le (by linarith)
    have hX0 : 0 < X := by
      rw [hX]
      exact mul_pos (mul_pos hC0 hprodpos) hρpos
    refine Real.abs_logb_le hQ hX0 ?_ ?_
    · have hCge : Q ^ (-1 : ℝ) ≤ C := by
        rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀ hQ0]
        linarith [hQC]
      have := mul_le_mul (mul_le_mul hCge hprodge (Real.rpow_nonneg hQ0.le _) hC0.le) hρge
        (Real.rpow_nonneg hQ0.le _) (mul_nonneg hC0.le hprodpos.le)
      have hsplit : Q ^ (-(1 + B * (Fintype.card ι : ℝ) + 2 * B))
          = Q ^ (-1 : ℝ) * Q ^ (-(B * Fintype.card ι)) * Q ^ (-(2 * B)) := by
        rw [← Real.rpow_add hQ0, ← Real.rpow_add hQ0]
        ring_nf
      rw [hsplit]
      exact this
    · have := mul_le_mul (mul_le_mul hCQ hprodle hprodpos.le (by linarith)) hρle hρpos.le
        (by positivity)
      have hsplit : Q ^ (1 + B * (Fintype.card ι : ℝ) + 2 * B)
          = Q * Q ^ (B * Fintype.card ι) * Q ^ (2 * B) := by
        rw [Real.rpow_add hQ0, Real.rpow_add hQ0, Real.rpow_one]
      rw [hsplit]
      exact this

open scoped Classical in

theorem exists_forall_approxWeight_wedgeExponent_le [Nonempty ι]
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) {C : ℝ} (hC : 0 < C) {k p : ℕ}
    (hkp : k + p = Fintype.card ι) (hp : 0 < p) :
    ∃ Q₂ : ℝ, 1 < Q₂ ∧ ∀ Q : ℝ, Q₂ ≤ Q → ∀ R : ℕ, 1 ≤ R → R ≤ k →
      (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ (Fintype.card ι - R)
        ≤ (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)
            (Fintype.card ι - 1))⁻¹ →
      ∀ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι,
        approxWeight Sfin (wedgeExponent c π
            (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p)
          ≤ approxWeight Sfin c / (2 * (Fintype.card ι : ℝ) ^ 2) := by
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  set W := approxWeight Sfin c with hW
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set a₂ : ℝ := 2 ^ (d * N) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N) / approxConst Sfin L with ha₂
  set C₁ : ℝ := C ^ (M * d) * a₂ ^ ((N - 1).choose (p - 1)) with hC₁
  set A₃ : ℝ := 2 ^ (d * N) / ((d * N).factorial * integralBasisHouse K ^ (d * N) *
    approxConst Sfin L) with hA₃
  have hconst : 0 < approxConst Sfin L := approxConst_pos hLInf hLFin
  have hA₃0 : 0 < A₃ := by
    have := zero_lt_one.trans_le (one_le_integralBasisHouse K)
    rw [hA₃]
    positivity
  have ha₂0 : 0 ≤ a₂ := by
    rw [ha₂]
    positivity
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    positivity
  set C₂ : ℝ := max (max C₁ 1 ^ (N ^ 2) * A₃⁻¹) 1 with hC₂
  have hC₂1 : 1 ≤ C₂ := le_max_right _ _
  have hC₂0 : 0 < C₂ := lt_of_lt_of_le one_pos hC₂1
  refine ⟨max 2 (Real.exp (2 * Real.log C₂ / (-W))), lt_of_lt_of_le one_lt_two (le_max_left _ _),
    fun Q hQ R hR1 hRk hjump π ↦ ?_⟩
  have hQ2 : (2 : ℝ) ≤ Q := le_trans (le_max_left _ _) hQ
  have hQ1 : (1 : ℝ) < Q := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlogQ : 2 * Real.log C₂ ≤ (-W) * Real.log Q := by
    have hexp : Real.exp (2 * Real.log C₂ / (-W)) ≤ Q := le_trans (le_max_right _ _) hQ
    have hle : 2 * Real.log C₂ / (-W) ≤ Real.log Q := by
      have := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    rw [div_le_iff₀ (by linarith)] at hle
    linarith
  set μ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hNpos : 0 < N := Fintype.card_pos
  have hkN : k < N := by omega
  have hμpos : ∀ j, j < N → 0 < μ j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
      ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
      (isBounded_approxBody hLInf c Q) hj
  set r : ℝ := μ (k - 1) / μ k with hr
  have hr0 : 0 ≤ r := le_of_lt (div_pos (hμpos _ (by omega)) (hμpos k hkN))
  set s : ℕ := N * (N - R) with hs
  have hs0 : 0 < s := Nat.mul_pos hNpos (by omega)
  have hsN : s ≤ N ^ 2 := by
    rw [hs, sq]
    exact Nat.mul_le_mul_left N (by omega)
  have hmink := le_successiveMinimum_approx_pow (Sfin := Sfin) (L := L) hLInf hLFin c hQ0
  have hchain : r ^ (d * s) ≤ A₃⁻¹ * Q ^ W := by
    have h1 : r ^ (d * s) = (r ^ (N - R)) ^ (d * N) := by
      rw [← pow_mul]
      congr 1
      rw [hs]
      ring
    have h2 : (r ^ (N - R)) ^ (d * N) ≤ ((μ (N - 1))⁻¹) ^ (d * N) :=
      pow_le_pow_left₀ (pow_nonneg hr0 _) hjump _
    have h4 : (μ (N - 1) ^ (d * N))⁻¹ ≤ (A₃ * Q ^ (-W))⁻¹ := inv_anti₀ (by positivity) hmink
    calc r ^ (d * s) = (r ^ (N - R)) ^ (d * N) := h1
      _ ≤ ((μ (N - 1))⁻¹) ^ (d * N) := h2
      _ = (μ (N - 1) ^ (d * N))⁻¹ := by rw [inv_pow]
      _ ≤ (A₃ * Q ^ (-W))⁻¹ := h4
      _ = A₃⁻¹ * Q ^ W := by rw [mul_inv, Real.rpow_neg hQ0.le, inv_inv]
  have hwedge := rpow_approxWeight_wedgeExponent_le hLInf hLFin c π hQ1 hC hkp hp
  have hQw0 : (0 : ℝ) ≤ Q ^ approxWeight Sfin (wedgeExponent c π μ C Q k p) :=
    (Real.rpow_pos_of_pos hQ0 _).le
  have hfinal : (Q ^ approxWeight Sfin (wedgeExponent c π μ C Q k p)) ^ s ≤ C₂ * Q ^ W := by
    have h1 : (Q ^ approxWeight Sfin (wedgeExponent c π μ C Q k p)) ^ s ≤ (C₁ * r ^ d) ^ s :=
      pow_le_pow_left₀ hQw0 hwedge s
    have h2 : (C₁ * r ^ d) ^ s = C₁ ^ s * r ^ (d * s) := by
      rw [mul_pow, ← pow_mul]
    have h3 : C₁ ^ s ≤ max C₁ 1 ^ (N ^ 2) :=
      le_trans (pow_le_pow_left₀ hC₁0 (le_max_left _ _) s)
        (pow_le_pow_right₀ (le_max_right _ _) hsN)
    have h4 : C₁ ^ s * r ^ (d * s) ≤ max C₁ 1 ^ (N ^ 2) * (A₃⁻¹ * Q ^ W) :=
      mul_le_mul h3 hchain (pow_nonneg hr0 _) (by positivity)
    have h5 : max C₁ 1 ^ (N ^ 2) * (A₃⁻¹ * Q ^ W) ≤ C₂ * Q ^ W := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)
    rw [h2] at h1
    linarith
  exact Real.le_div_of_rpow_pow_le hQ1 hs0 hsN hc hC₂1 hlogQ hfinal

end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/WedgeRecovery.lean
section




section

open Finset Module

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} {N : ℕ}


theorem image_setOf_lt_eq_range {α : Type*} (x : Fin N → α) {k : ℕ} (hk : k ≤ N) :
    x '' {j : Fin N | (j : ℕ) < k} = Set.range fun i : Fin k ↦ x (Fin.castLE hk i) := by
  ext u
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castLE hk i, by simp, rfl⟩


theorem finrank_span_image_setOf_lt_le (x : Fin N → ι → K) {k : ℕ} (hk : k ≤ N) :
    finrank K (span K (x '' {j : Fin N | (j : ℕ) < k})) ≤ k := by
  rw [image_setOf_lt_eq_range x hk]
  simpa [Set.finrank] using finrank_range_le_card (R := K) fun i : Fin k ↦ x (Fin.castLE hk i)


theorem span_image_setOf_lt_ne_top [Fintype ι] (x : Fin (Fintype.card ι) → ι → K) {k : ℕ}
    (hk : k < Fintype.card ι) : span K (x '' {j | (j : ℕ) < k}) ≠ ⊤ := by
  intro htop
  have h := finrank_span_image_setOf_lt_le x hk.le
  rw [htop, finrank_top, finrank_fintype_fun_eq_card] at h
  omega


theorem span_image_add_sum_smul_eq (x : Fin N → ι → K) (ξ : Fin N → Fin N → K) (k : ℕ) :
    span K ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) '' {j | (j : ℕ) < k})
      = span K (x '' {j | (j : ℕ) < k}) := by
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l with hy
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨j, hj, rfl⟩
    refine add_mem (subset_span ⟨j, hj, rfl⟩) (sum_mem fun l hl ↦ ?_)
    rw [Finset.mem_Iio] at hl
    have hlk : (l : ℕ) < k := lt_trans (Fin.lt_def.1 hl) hj
    exact smul_mem _ _ (subset_span ⟨l, hlk, rfl⟩)
  · have key : ∀ m : ℕ, ∀ j : Fin N, (j : ℕ) < m → (j : ℕ) < k →
        x j ∈ span K (y '' {j | (j : ℕ) < k}) := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hjm hjk
        have hxj : x j = y j - ∑ l ∈ Finset.Iio j, ξ j l • x l := by simp [hy]
        rw [hxj]
        refine sub_mem (subset_span ⟨j, hjk, rfl⟩) (sum_mem fun l hl ↦ ?_)
        rw [Finset.mem_Iio] at hl
        have hlj : (l : ℕ) < (j : ℕ) := Fin.lt_def.1 hl
        exact smul_mem _ _ (ih l (by omega) (by omega))
    rintro _ ⟨j, hj, rfl⟩
    exact key (j + 1) j (by omega) hj

end Submodule

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]


noncomputable def recoverSpan (p : ℕ) (U : Submodule K (Set.powersetCard ι p → K)) :
    Submodule K (ι → K) :=
  Submodule.span K {u : ι → K | ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u → plucker p ω ∈ U}


theorem recoverSpan_wedgeSpan {x : Fin (Fintype.card ι) → ι → K} (hx : LinearIndependent K x)
    {k p : ℕ} (h : k + p = Fintype.card ι) :
    recoverSpan p (wedgeSpan k p x) = Submodule.span K (x '' {j | (j : ℕ) < k}) := by
  have hset : {u : ι → K | ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u →
        plucker p ω ∈ wedgeSpan k p x}
      = (Submodule.span K (x '' {j | (j : ℕ) < k}) : Set (ι → K)) :=
    Set.ext fun u ↦ (mem_span_iff_forall_plucker_mem_wedgeSpan hx h u).symm
  rw [recoverSpan, hset, Submodule.span_eq]

end exteriorPower

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/ExponentGrid.lean
section




section

open Finset Module NumberField NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable {ρ : Type*}

section Grid

variable [Fintype ρ] {Sfin : Finset (FinitePlace K)}
  {L : AbsoluteValue K ℝ → ρ → Dual K (ρ → K)} {f g : AbsoluteValue K ℝ → ρ → ℝ} {Q : ℝ}

omit [Fintype ρ] in

theorem approxDomain_subset_of_le (hQ : 1 ≤ Q)
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxDomain Sfin L f Q ⊆ approxDomain Sfin L g Q := by
  rintro x ⟨h1, h2, h3⟩
  exact ⟨fun w i ↦ (h1 w i).trans (Real.rpow_le_rpow_of_exponent_le hQ (hinf w i)),
    fun v hv i ↦ (h2 v hv i).trans (Real.rpow_le_rpow_of_exponent_le hQ (hfin v hv i)),
    h3⟩


theorem approxWeight_le_of_le {ε : ℝ}
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i + ε)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxWeight Sfin f ≤ approxWeight Sfin g + ε * (finrank ℚ K * Fintype.card ρ) := by
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = finrank ℚ K := by
    rw [← Nat.cast_sum, ← NumberField.totalWeight_eq_sum_mult K,
      NumberField.totalWeight_eq_finrank]
  have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
      ≤ (w.mult : ℝ) * ∑ i, g w.1 i + (w.mult : ℝ) * (ε * Fintype.card ρ) := by
    intro w
    have hsum : ∑ i, f w.1 i ≤ ∑ i, g w.1 i + ε * Fintype.card ρ := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hinf w i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith [this]
    have hm : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
    nlinarith [hsum]
  have h2 : ∀ v ∈ Sfin, ∑ i, f v.1 i ≤ ∑ i, g v.1 i :=
    fun v hv ↦ Finset.sum_le_sum fun i _ ↦ hfin v hv i
  have hA : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
      ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, g w.1 i)
        + ε * (finrank ℚ K * Fintype.card ρ) := by
    have := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) ↦ h1 w)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmult] at this
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
        ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, g w.1 i)
          + finrank ℚ K * (ε * Fintype.card ρ) := this
      _ = _ := by ring
  have hB : ∑ v ∈ Sfin, ∑ i, f v.1 i ≤ ∑ v ∈ Sfin, ∑ i, g v.1 i :=
    Finset.sum_le_sum h2
  rw [approxWeight, approxWeight]
  linarith

end Grid

section GridExponent

variable {γ : ℝ} {cT e : AbsoluteValue K ℝ → ρ → ℝ}

open scoped Classical in

noncomputable def gridExponent (cT : AbsoluteValue K ℝ → ρ → ℝ) (γ : ℝ)
    (g : InfinitePlace K → ρ → ℤ) : AbsoluteValue K ℝ → ρ → ℝ :=
  fun v T ↦ cT v T + γ * ∑ w : InfinitePlace K, if w.1 = v then (g w T : ℝ) else 0

open scoped Classical in

theorem gridExponent_infinitePlace (cT : AbsoluteValue K ℝ → ρ → ℝ)
    (g : InfinitePlace K → ρ → ℤ) (w₀ : InfinitePlace K) (T : ρ) :
    gridExponent cT γ g w₀.1 T = cT w₀.1 T + γ * (g w₀ T : ℝ) := by
  have hsum : (∑ w : InfinitePlace K, if w.1 = w₀.1 then (g w T : ℝ) else 0) = (g w₀ T : ℝ) := by
    rw [Finset.sum_eq_single w₀ (fun w _ hw ↦ ?_) (fun h ↦ absurd (Finset.mem_univ w₀) h)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun hc ↦ absurd (Subtype.ext hc) hw
  rw [gridExponent, hsum]

open scoped Classical in

theorem gridExponent_of_forall_ne (cT : AbsoluteValue K ℝ → ρ → ℝ)
    (g : InfinitePlace K → ρ → ℤ) {v : AbsoluteValue K ℝ} (hv : ∀ w : InfinitePlace K, w.1 ≠ v)
    (T : ρ) : gridExponent cT γ g v T = cT v T := by
  have hsum : (∑ w : InfinitePlace K, if w.1 = v then (g w T : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp only [ite_eq_right_iff]
    exact fun hc ↦ absurd hc (hv w)
  rw [gridExponent, hsum, mul_zero, add_zero]

open scoped Classical in

noncomputable def roundExponent (cT e : AbsoluteValue K ℝ → ρ → ℝ) (γ : ℝ) :
    InfinitePlace K → ρ → ℤ :=
  fun w T ↦ ⌈(e w.1 T - cT w.1 T) / γ⌉


theorem le_gridExponent_roundExponent (hγ : 0 < γ) (w : InfinitePlace K) (T : ρ) :
    e w.1 T ≤ gridExponent cT γ (roundExponent cT e γ) w.1 T := by
  rw [gridExponent_infinitePlace, roundExponent]
  have h := Int.le_ceil ((e w.1 T - cT w.1 T) / γ)
  have := (div_le_iff₀ hγ).1 h
  linarith


theorem gridExponent_roundExponent_le (hγ : 0 < γ) (w : InfinitePlace K) (T : ρ) :
    gridExponent cT γ (roundExponent cT e γ) w.1 T ≤ e w.1 T + γ := by
  rw [gridExponent_infinitePlace, roundExponent]
  have h := Int.ceil_lt_add_one ((e w.1 T - cT w.1 T) / γ)
  have h2 : γ * ((⌈(e w.1 T - cT w.1 T) / γ⌉ : ℤ) : ℝ)
      ≤ γ * ((e w.1 T - cT w.1 T) / γ + 1) :=
    mul_le_mul_of_nonneg_left h.le hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at h2
  linarith

omit [NumberField K] in

theorem abs_roundExponent_le {G : ℝ} (hγ : 0 < γ)
    (h : ∀ (w : InfinitePlace K) (T : ρ), |e w.1 T - cT w.1 T| ≤ G)
    (w : InfinitePlace K) (T : ρ) : |roundExponent cT e γ w T| ≤ ⌈G / γ⌉ := by
  rw [roundExponent, abs_le]
  have habs := abs_le.1 (h w T)
  constructor
  · have h1 : (-G) / γ ≤ (e w.1 T - cT w.1 T) / γ := by
      gcongr
      exact habs.1
    have h2 : ⌈(-G) / γ⌉ ≤ ⌈(e w.1 T - cT w.1 T) / γ⌉ := Int.ceil_mono h1
    have h3 : -⌈G / γ⌉ ≤ ⌈(-G) / γ⌉ := by
      rw [neg_div, Int.ceil_neg, neg_le_neg_iff]
      exact Int.floor_le_ceil _
    omega
  · refine Int.ceil_mono ?_
    gcongr
    exact habs.2


theorem finite_setOf_abs_le (σ : Type*) [Finite σ] (m : ℤ) :
    {g : InfinitePlace K → σ → ℤ | ∀ w T, |g w T| ≤ m}.Finite := by
  refine Set.Finite.subset (Set.Finite.pi fun w ↦ Set.Finite.pi fun T ↦ Set.finite_Icc (-m) m) ?_
  intro g hg
  simp only [Set.mem_pi, Set.mem_univ, forall_const]
  exact fun w ↦ fun T ↦ Set.mem_Icc.2 (abs_le.1 (hg w T))

end GridExponent

end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/ParametricSubspace.lean
section




section

open Filter Finset Module NumberField NumberField.mixedEmbedding exteriorPower

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

section Wedge

variable [LinearOrder ι] [Nonempty ι]

open scoped Classical in

theorem exists_finite_forall_approxSpan_le
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) {k p : ℕ} (hkp : k + p = Fintype.card ι) (hk : 0 < k)
    (hp : 0 < p) :
    ∃ 𝒮 : Set (Submodule K (ι → K)), 𝒮.Finite ∧ ∀ᶠ Q in atTop,
      ∀ R : ℕ, finrank K (approxSpan Sfin L c Q) = R → 1 ≤ R → R ≤ k →
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
            successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^
              (Fintype.card ι - R)
          ≤ (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)
              (Fintype.card ι - 1))⁻¹ →
        ∃ Z ∈ 𝒮, Z ≠ ⊤ ∧ approxSpan Sfin L c Q ≤ Z := by
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  set W := approxWeight Sfin c with hW
  set M := Fintype.card (Set.powersetCard ι p) with hM
  have hNpos : 0 < N := Fintype.card_pos
  have hkN : k < N := by omega
  have hpN : p ≤ N := by omega
  have hd0 : 0 < d := finrank_pos
  -- the wedge forms and the reference exponents
  set L' : AbsoluteValue K ℝ → Set.powersetCard ι p → Dual K (Set.powersetCard ι p → K) :=
    fun v ↦ wedgeForms (L v) p with hL'
  have hL'Inf : ∀ w : InfinitePlace K, LinearIndependent K (L' w.1) :=
    fun w ↦ linearIndependent_wedgeForms (hLInf w) p
  have hL'Fin : ∀ v ∈ Sfin, LinearIndependent K (L' v.1) :=
    fun v hv ↦ linearIndependent_wedgeForms (hLFin v hv) p
  set cT : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ :=
    fun v T ↦ ∑ t ∈ (T : Finset ι), c v t with hcT
  -- the constants
  obtain ⟨C, hC, hplucker⟩ := exists_plucker_mem_approxDomain_wedgeForms K ι
  obtain ⟨B, hB, Q₁, hQ₁, hminima⟩ := exists_pos_forall_rpow_le_successiveMinimum_le hLInf hLFin c
  obtain ⟨Q₂, hQ₂1, hwt⟩ :=
    exists_forall_approxWeight_wedgeExponent_le hLInf hLFin hc hC hkp hp
  have hM2 : 2 ≤ M := by
    have h1 : Nontrivial (Set.powersetCard ι p) := by
      rw [← not_subsingleton_iff_nontrivial, Set.powersetCard.subsingleton_iff]
      push Not
      exact ⟨by omega, by rw [Nat.card_eq_fintype_card]; omega⟩
    exact Fintype.one_lt_card
  have hMpos : 0 < M := by omega
  set δ : ℝ := -(W / (2 * (N : ℝ) ^ 2)) with hδ
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hδ0 : 0 < δ := by
    rw [hδ, neg_pos]
    exact div_neg_of_neg_of_pos hc (by positivity)
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hMpos
  set γ : ℝ := δ / (2 * ((d : ℝ) * (M : ℝ))) with hγ
  have hγ0 : 0 < γ := by
    rw [hγ]
    exact div_pos hδ0 (mul_pos two_pos (mul_pos hd0' hM0'))
  set G : ℝ := 1 + B * N + 2 * B with hG
  set m : ℤ := ⌈G / γ⌉ with hm
  -- the finite pool of grids
  set pool : Set (InfinitePlace K → Set.powersetCard ι p → ℤ) :=
    {g | (∀ w T, |g w T| ≤ m) ∧ approxWeight Sfin (gridExponent cT γ g) ≤ -δ / 2} with hpool
  have hpoolfin : pool.Finite :=
    Set.Finite.subset (finite_setOf_abs_le (Set.powersetCard ι p) m) fun g hg ↦ hg.1
  -- the candidate subspaces
  set 𝒮 : Set (Submodule K (ι → K)) := ⋃ g ∈ pool, recoverSpan p ''
    {V : Submodule K (Set.powersetCard ι p → K) | ∃ Q : ℝ, 1 ≤ Q ∧
      finrank K (approxSpan Sfin L' (gridExponent cT γ g) Q) = M - 1 ∧
      V = approxSpan Sfin L' (gridExponent cT γ g) Q} with h𝒮
  have hne : Nonempty (Set.powersetCard ι p) := Fintype.card_pos_iff.1 hMpos
  let _ : LinearOrder (Set.powersetCard ι p) :=
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  have h𝒮fin : 𝒮.Finite := by
    refine Set.Finite.biUnion hpoolfin fun g hg ↦ Set.Finite.image _ ?_
    exact finite_setOf_approxSpan (n := M - 1) (by omega) (by omega) hL'Inf hL'Fin hδ0 hg.2
  refine ⟨𝒮, h𝒮fin, ?_⟩
  have hrankev : ∀ᶠ Q in atTop, ∀ g ∈ hpoolfin.toFinset,
      finrank K (approxSpan Sfin L' (gridExponent cT γ g) Q) < M := by
    rw [eventually_all_finset]
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact eventually_finrank_approxSpan_lt hL'Inf hL'Fin (lt_of_le_of_lt hg.2 (by linarith))
  filter_upwards [hrankev, eventually_ge_atTop Q₁, eventually_ge_atTop Q₂,
    eventually_gt_atTop (1 : ℝ), eventually_ge_atTop C, eventually_ge_atTop C⁻¹] with
    Q hrank' hQQ₁ hQQ₂ hQ1 hQC hQC'
  intro R hrank hR1 hRk hjump
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ1
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZl : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZl
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  set μ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hμpos : ∀ j, j < N → 0 < μ j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz) hB₂
      (isBounded_approxBody hLInf c Q) hj
  have hmono : MonotoneOn μ (Set.Iio N) := fun i _ j hj hij ↦
    successiveMinimum_le_of_le _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
      hB₂ (isBounded_approxBody hLInf c Q) hij (Set.mem_Iio.1 hj)
  obtain ⟨x, hxind, hx⟩ := exists_linearIndependent_mem_smul_successiveMinimum
    (approxModule Sfin L c Q) (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz) hB₂
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q)
  obtain ⟨ξ, hξ, π, hmem⟩ := hplucker Sfin L hLInf hLFin c Q hQ1 x hxind μ hmono hμpos hx
  set y : Fin N → ι → K := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l with hy
  have hyind : LinearIndependent K y := linearIndependent_add_sum_smul hxind ξ
  set cw := wedgeExponent c π μ C Q k p with hcw
  set g := roundExponent cT cw γ with hg
  set c' := gridExponent cT γ g with hc'
  -- the exponents of the wedge domain stay in the box, and are exact at the finite places
  have hCQ1 : (1 : ℝ) ≤ C * Q := by
    have h := mul_le_mul_of_nonneg_left hQC' hC.le
    rwa [mul_inv_cancel₀ hC.ne'] at h
  have hbox : ∀ (w : InfinitePlace K) (T : Set.powersetCard ι p), |cw w.1 T - cT w.1 T| ≤ G :=
    fun w T ↦ abs_wedgeExponent_sub_sum_le hQ1 hQC hCQ1 hB.le hkN hpN
      (fun j hj ↦ (hminima Q hQQ₁ j hj).1) (fun j hj ↦ (hminima Q hQQ₁ j hj).2) w.1 T
  have hfinex : ∀ v ∈ Sfin, ∀ T : Set.powersetCard ι p, cw v.1 T = cT v.1 T := by
    intro v _ T
    rw [hcw, wedgeExponent]
    simp only [hna v, ↓reduceIte, add_zero]
    rfl
  have hgridfin : ∀ v ∈ Sfin, ∀ T : Set.powersetCard ι p, c' v.1 T = cT v.1 T := by
    intro v _ T
    exact gridExponent_of_forall_ne cT g
      (fun w hcc ↦ InfinitePlace.not_isNonarchimedean w (by rw [hcc]; exact hna v)) T
  -- the rounded exponents are one of the finitely many grids
  have hgpool : g ∈ pool := by
    refine ⟨fun w T ↦ abs_roundExponent_le hγ0 hbox w T, ?_⟩
    have h1 : approxWeight Sfin c' ≤ approxWeight Sfin cw + γ * ((d : ℝ) * (M : ℝ)) :=
      approxWeight_le_of_le (fun w T ↦ gridExponent_roundExponent_le hγ0 w T)
        (fun v hv T ↦ le_of_eq ((hgridfin v hv T).trans (hfinex v hv T).symm))
    have h2 : approxWeight Sfin cw ≤ -δ := by
      have h := hwt Q hQQ₂ R hR1 hRk hjump π
      rwa [hδ, neg_neg]
    have h3 : γ * ((d : ℝ) * (M : ℝ)) = δ / 2 := by
      rw [hγ]
      field_simp
    linarith
  -- the wedges of Evertse's vectors lie in the grid domain
  have hsub : approxDomain Sfin L' cw Q ⊆ approxDomain Sfin L' c' Q :=
    approxDomain_subset_of_le hQ1.le (fun w T ↦ le_gridExponent_roundExponent hγ0 w T)
      (fun v hv T ↦ le_of_eq ((hfinex v hv T).trans (hgridfin v hv T).symm))
  have hwedgele : wedgeSpan k p y ≤ approxSpan Sfin L' c' Q := by
    rw [wedgeSpan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨J, hJ, rfl⟩
    exact Submodule.subset_span (hsub (hmem k p J hJ))
  have hrk : finrank K (wedgeSpan k p y) + 1 = M := finrank_wedgeSpan_add_one hyind hkp
  have hlt : finrank K (approxSpan Sfin L' c' Q) < M := hrank' g (hpoolfin.mem_toFinset.2 hgpool)
  have heq : wedgeSpan k p y = approxSpan Sfin L' c' Q :=
    Submodule.eq_of_le_of_finrank_le hwedgele (by omega)
  have hrankM : finrank K (approxSpan Sfin L' c' Q) = M - 1 := by rw [← heq]; omega
  have hZ : recoverSpan p (approxSpan Sfin L' c' Q)
      = Submodule.span K (x '' {j | (j : ℕ) < k}) := by
    rw [← heq, recoverSpan_wedgeSpan hyind hkp, hy, Submodule.span_image_add_sum_smul_eq]
  refine ⟨recoverSpan p (approxSpan Sfin L' c' Q), ?_, ?_, ?_⟩
  · exact Set.mem_biUnion hgpool ⟨_, ⟨Q, hQ1.le, hrankM, rfl⟩, rfl⟩
  · rw [hZ]
    exact Submodule.span_image_setOf_lt_ne_top x hkN
  · rw [hZ, approxSpan_eq_span_image hLInf hLFin c hQ0 hxind hx]
    refine Submodule.span_mono (Set.image_mono fun j hj ↦ ?_)
    have hjR : (j : ℕ) < finrank K (approxSpan Sfin L c Q) :=
      (successiveMinimum_approx_le_one_iff hLInf hLFin c hQ0 j.2).1 hj
    rw [hrank] at hjR
    exact lt_of_lt_of_le hjR hRk

end Wedge



end NumberField

end
end

section

open Filter Finset Module NumberField NumberField.mixedEmbedding exteriorPower

section

namespace NumberField
end NumberField

open NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

open scoped Classical in
/-- **Layer 6.1, the parametric Subspace Theorem** (Bombieri–Gubler 7.5.30–7.5.32, Steps VIII and
IX; Evertse–Schlickewei for the formulation). For forms with coefficients in `K`, linearly
independent at every infinite place and at every place of `Sfin`, and exponents of negative
weight, there are a finite set `T` of proper subspaces of `Kⁱ` and a level `Q₀` such that every
approximation domain of level at least `Q₀` is contained in a member of `T`. -/
theorem solution [Nontrivial ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ W ∈ T, approxDomain Sfin L c Q ⊆ W := by
  have hne : Nonempty ι := ⟨Classical.arbitrary ι⟩
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)
  set N := Fintype.card ι with hN
  have hN2 : 2 ≤ N := Fintype.one_lt_card
  -- for every `k` in `[1, #ι)` a finite family, by the theorem above
  have hfam : ∀ k : ℕ, ∃ 𝒮 : Set (Submodule K (ι → K)), 𝒮.Finite ∧ (0 < k → k < N →
      ∀ᶠ Q in atTop, ∀ R : ℕ, finrank K (approxSpan Sfin L c Q) = R → 1 ≤ R → R ≤ k →
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
            successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ (N - R)
          ≤ (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (N - 1))⁻¹ →
        ∃ Z ∈ 𝒮, Z ≠ ⊤ ∧ approxSpan Sfin L c Q ≤ Z) := by
    intro k
    by_cases hk : 0 < k ∧ k < N
    · obtain ⟨𝒮, hfin, hev⟩ := exists_finite_forall_approxSpan_le hLInf hLFin hc
        (k := k) (p := N - k) (by omega) hk.1 (by omega)
      exact ⟨𝒮, hfin, fun _ _ ↦ hev⟩
    · exact ⟨∅, Set.finite_empty, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hk⟩
  choose 𝒮 h𝒮fin h𝒮ev using hfam
  set 𝒯 : Set (Submodule K (ι → K)) := insert ⊥ (⋃ k ∈ Finset.range N, 𝒮 k) with h𝒯
  have h𝒯fin : 𝒯.Finite :=
    Set.Finite.insert _ (Set.Finite.biUnion (Finset.range N).finite_toSet fun k _ ↦ h𝒮fin k)
  refine ⟨h𝒯fin.toFinset.filter (· ≠ ⊤), fun W hW ↦ (Finset.mem_filter.1 hW).2, ?_⟩
  rw [← Filter.eventually_atTop]
  have hall : ∀ᶠ Q in atTop, ∀ k ∈ Finset.range N, 0 < k → k < N →
      ∀ R : ℕ, finrank K (approxSpan Sfin L c Q) = R → 1 ≤ R → R ≤ k →
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
            successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ (N - R)
          ≤ (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (N - 1))⁻¹ →
        ∃ Z ∈ 𝒮 k, Z ≠ ⊤ ∧ approxSpan Sfin L c Q ≤ Z := by
    rw [eventually_all_finset]
    intro k _
    by_cases hk : 0 < k ∧ k < N
    · filter_upwards [h𝒮ev k hk.1 hk.2] with Q hQ _ _
      exact hQ
    · filter_upwards with Q h1 h2
      exact absurd ⟨h1, h2⟩ hk
  filter_upwards [hall, eventually_finrank_approxSpan_lt hLInf hLFin hc,
    eventually_gt_atTop (1 : ℝ)] with Q hk hrank hQ1
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ1
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZl : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZl
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  set μ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hμpos : ∀ j, j < N → 0 < μ j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz) hB₂
      (isBounded_approxBody hLInf c Q) hj
  rcases Nat.eq_zero_or_pos (finrank K (approxSpan Sfin L c Q)) with hR0 | hR1
  · refine ⟨⊥, ?_, ?_⟩
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨Set.mem_insert _ _, bot_ne_top⟩
    · have hbot : approxSpan Sfin L c Q = ⊥ := Submodule.finrank_eq_zero.1 hR0
      intro z hz
      have hmem : z ∈ approxSpan Sfin L c Q := Submodule.subset_span hz
      rw [hbot] at hmem
      exact hmem
  · obtain ⟨k, hkR, hkN, hjump⟩ := exists_div_pow_le_inv (μ := μ)
      (R := finrank K (approxSpan Sfin L c Q)) (N := N) hR1 hrank hμpos
      ((successiveMinimum_approx_le_one_iff hLInf hLFin c hQ0 (by omega)).2 (by omega))
    obtain ⟨Z, hZ𝒮, hZtop, hZle⟩ := hk k (Finset.mem_range.2 hkN) (by omega) hkN _ rfl hR1 hkR
      hjump
    refine ⟨Z, ?_, ?_⟩
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨Set.mem_insert_of_mem _ (Set.mem_biUnion (Finset.mem_coe.2
        (Finset.mem_range.2 hkN)) hZ𝒮), hZtop⟩
    · exact Submodule.span_le.1 hZle

end

end
