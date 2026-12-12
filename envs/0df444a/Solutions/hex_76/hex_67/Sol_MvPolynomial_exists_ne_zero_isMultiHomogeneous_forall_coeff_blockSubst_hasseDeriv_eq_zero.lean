-- Prove2me | solution 1 for MvPolynomial.exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T06:55:57.058538+00:00
-- url     : https://prove2.me/submissions/d639bde1-3814-4ace-9ce0-966309803d4b

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data
import Theorems.hex_fd.hex_19.Thm_NumberField_exists_ne_zero_mem_ker_absMulHeight_le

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

-- Source module ArithmeticHeights/Extension.lean
section




section

namespace NumberField

open Finset Function Height InfinitePlace Module

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {ι : Type*} [Finite ι]



section Archimedean

private lemma prod_embeddings_eq {M : Type*} [CommMonoid M] (f : InfinitePlace K → M) :
    ∏ φ : K →+* ℂ, f (InfinitePlace.mk φ) = ∏ w : InfinitePlace K, f w ^ w.mult := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ ↦ f (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Finset.prod_congr rfl (fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, card_filter_mk_eq]

open scoped Classical in

private lemma card_filter_comp_eq (ψ : K →+* ℂ) :
    #{φ : L →+* ℂ | φ.comp (algebraMap K L) = ψ} = finrank K L := by
  let : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K L ℂ]
  refine (Finset.card_nbij AlgHom.toRingHom (fun σ _ ↦ ?_) AlgHom.coe_ringHom_injective.injOn
    (fun φ hφ ↦ ?_)).symm
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    ext r
    simp [RingHom.algebraMap_toAlgebra]
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hφ
    exact ⟨⟨φ, fun r ↦ by simp [RingHom.algebraMap_toAlgebra, ← hφ]⟩, mem_univ _, rfl⟩

open scoped Classical in
private lemma prod_comp_eq_prod_pow (F : (K →+* ℂ) → ℝ) :
    ∏ φ : L →+* ℂ, F (φ.comp (algebraMap K L)) = (∏ ψ : K →+* ℂ, F ψ) ^ finrank K L := by
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L))
    (fun φ ↦ F (φ.comp (algebraMap K L))), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ ↦ ?_
  rw [Finset.prod_congr rfl (fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, card_filter_comp_eq]


theorem prod_infinitePlace_pow_mult_eq (f : InfinitePlace K → ℝ) (g : InfinitePlace L → ℝ)
    (h : ∀ φ : L →+* ℂ, g (InfinitePlace.mk φ) = f (InfinitePlace.mk (φ.comp (algebraMap K L)))) :
    ∏ w : InfinitePlace L, g w ^ w.mult = (∏ v : InfinitePlace K, f v ^ v.mult) ^ finrank K L := by
  rw [← prod_embeddings_eq (K := L) g, ← prod_embeddings_eq (K := K) f,
    ← prod_comp_eq_prod_pow (fun ψ ↦ f (InfinitePlace.mk ψ))]
  exact Finset.prod_congr rfl fun φ _ ↦ h φ

omit [Finite ι] in
private lemma prod_infinitePlace_algebraMap (x : ι → K) :
    ∏ w : InfinitePlace L, (⨆ i, w (algebraMap K L (x i))) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ finrank K L :=
  prod_infinitePlace_pow_mult_eq _ _ fun φ ↦ iSup_congr fun i ↦ by simp [InfinitePlace.apply]

end Archimedean



section NonArchimedean

private lemma absNorm_map_eq (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 K) (𝓞 L))) = Ideal.absNorm I ^ finrank K L := by
  rw [← Ideal.absNorm_relNorm (𝓞 K), Ideal.relNorm_algebraMap, map_pow,
    IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

omit [NumberField K] [NumberField L] in
private lemma coe_algebraMap_ringOfIntegers (a : 𝓞 K) :
    ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) = algebraMap K L (a : K) :=
  (IsScalarTower.algebraMap_apply K K L a).symm

private lemma finprod_finitePlace_algebraMap_int {y : ι → 𝓞 K} (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace L, ⨆ i, w (algebraMap K L (y i : K)) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (y i : K)) ^ finrank K L := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have hy' : (fun i ↦ algebraMap (𝓞 K) (𝓞 L) (y i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (hinj (h.trans (map_zero _).symm))⟩
  have hspan : Ideal.span (Set.range fun i ↦ algebraMap (𝓞 K) (𝓞 L) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hK := absNorm_mul_finprod_finitePlace_eq_one hy
  have hL := absNorm_mul_finprod_finitePlace_eq_one hy'
  rw [hspan, absNorm_map_eq] at hL
  simp_rw [coe_algebraMap_ringOfIntegers (L := L)] at hL
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 := by
    have : Ideal.span (Set.range y) ≠ ⊥ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact fun h ↦ hi (by simpa using (Ideal.span_eq_bot.mp h) (y i) ⟨i, rfl⟩)
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr this
  refine mul_left_cancel₀ (pow_ne_zero (finrank K L) hN) ?_
  rw [← mul_pow, hK, one_pow]
  exact_mod_cast hL

end NonArchimedean




private lemma exists_integer_tuple (x : ι → K) :
    ∃ (d : K) (y : ι → 𝓞 K), d ≠ 0 ∧ ∀ i, (y i : K) = d * x i := by
  have := Fintype.ofFinite ι
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K))
    (Finset.univ : Finset ι) x
  refine ⟨algebraMap (𝓞 K) K (b : 𝓞 K), fun i ↦ (hb i (Finset.mem_univ i)).choose, ?_, fun i ↦ ?_⟩
  · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
      (nonZeroDivisors.coe_ne_zero b)
  · have h := (hb i (Finset.mem_univ i)).choose_spec
    rw [show (((hb i (Finset.mem_univ i)).choose : 𝓞 K) : K)
      = algebraMap (𝓞 K) K (hb i (Finset.mem_univ i)).choose from rfl, h, Algebra.smul_def]

private lemma mulHeight_pow_finrank_int (y : ι → 𝓞 K) :
    Height.mulHeight (fun i ↦ (y i : K)) ^ finrank K L
      = Height.mulHeight (fun i ↦ algebraMap K L (y i : K)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hz : (fun i ↦ (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hz' : (fun i ↦ algebraMap K L (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (FaithfulSMul.algebraMap_injective K L
      (by simpa using h))⟩
  rw [NumberField.mulHeight_eq hz, NumberField.mulHeight_eq hz', mul_pow,
    prod_infinitePlace_algebraMap (L := L), finprod_finitePlace_algebraMap_int hy]


theorem mulHeight_pow_finrank (x : ι → K) :
    Height.mulHeight x ^ finrank K L = Height.mulHeight (algebraMap K L ∘ x) := by
  obtain ⟨d, y, hd, hy⟩ := exists_integer_tuple (K := K) x
  have hd' : algebraMap K L d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K L)).mpr hd
  have h1 : (fun i ↦ (y i : K)) = d • x := _root_.funext fun i ↦ by rw [hy i]; rfl
  have h2 : (fun i ↦ algebraMap K L (y i : K)) = algebraMap K L d • (algebraMap K L ∘ x) := by
    funext i
    simp [hy i]
  have e1 : Height.mulHeight (fun i ↦ (y i : K)) = Height.mulHeight x :=
    h1 ▸ Height.mulHeight_smul_eq_mulHeight x hd
  have e2 : Height.mulHeight (fun i ↦ algebraMap K L (y i : K))
      = Height.mulHeight (algebraMap K L ∘ x) :=
    h2 ▸ Height.mulHeight_smul_eq_mulHeight _ hd'
  rw [← e1, ← e2]
  exact mulHeight_pow_finrank_int y









































end NumberField

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/Absolute.lean
section




section

namespace NumberField

open Function IntermediateField Module



section Def

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]


private lemma numberField_adjoin_range {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) :
    NumberField (adjoin ℚ (Set.range x)) :=
  have : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
    finiteDimensional_adjoin fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact hx i
  {}








private lemma absMulHeight_def {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i))
    [NumberField (adjoin ℚ (Set.range x))] :
    absMulHeight x =
      Height.mulHeight (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
        ^ ((finrank ℚ (adjoin ℚ (Set.range x)) : ℝ))⁻¹ := by
  rw [absMulHeight, dif_pos hx]





end Def













section FieldOfDefinition

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]


private lemma rpow_inv_natCast_mul {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (a ^ n) ^ (((m * n : ℕ) : ℝ))⁻¹ = a ^ ((m : ℝ))⁻¹ := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp



end FieldOfDefinition

section NumberFieldBase

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]


theorem absMulHeight_eq (x : ι → K) :
    absMulHeight x = Height.mulHeight x ^ ((finrank ℚ K : ℝ))⁻¹ := by
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i ↦ Algebra.IsIntegral.isIntegral _
  have := numberField_adjoin_range hint
  have : Module.Finite (adjoin ℚ (Set.range x)) K :=
    Module.Finite.of_restrictScalars_finite ℚ _ K
  have hcomp : (algebraMap (adjoin ℚ (Set.range x)) K) ∘
      (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = x := rfl
  rw [absMulHeight_def hint]
  conv_rhs => rw [← hcomp]
  rw [← mulHeight_pow_finrank, ← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range x)) K,
    rpow_inv_natCast_mul (Height.mulHeight_pos _).le
      (Module.finrank_pos (R := ℚ) (M := adjoin ℚ (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin ℚ (Set.range x)) (M := K)).ne']



end NumberFieldBase






















































































end NumberField



namespace Projectivization

open NumberField Real

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Finite ι]





-- We do not expose the bodies of these definitions so that we can keep the "_aux" lemmas
-- above private.
























end Projectivization



namespace Mathlib.Meta.Positivity

open Lean.Meta Qq









end Mathlib.Meta.Positivity



namespace NumberField

















end NumberField

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/Polynomial.lean
section




section

namespace Finsupp

open Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α : Type*}



omit [AdmissibleAbsValues K] in

lemma bddAbove_range_apply (x : α →₀ K) (v : AbsoluteValue K ℝ) :
    BddAbove (Set.range fun i : α ↦ v (x i)) := by
  classical
  refine (Set.Finite.subset (Finset.finite_toSet
    (insert 0 (x.support.image fun a ↦ v (x a)))) ?_).bddAbove
  rintro _ ⟨i, rfl⟩
  rcases eq_or_ne (x i) 0 with h | h
  · simp [h]
  · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h)))

omit [AdmissibleAbsValues K] in

lemma iSup_apply_eq_iSup_support (x : α →₀ K) (v : AbsoluteValue K ℝ) :
    (⨆ i : α, v (x i)) = ⨆ i : x.support, v (x i.val) := by
  refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (Real.iSup_le (fun i ↦ le_ciSup (bddAbove_range_apply x v) i.val)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  rcases eq_or_ne (x i) 0 with h | h
  · simp only [h, map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · exact Finite.le_ciSup_of_le (⟨i, Finsupp.mem_support_iff.mpr h⟩ : x.support) le_rfl








theorem mulHeight_eq_mulHeight_comp {ι : Type*} [Finite ι] (x : α →₀ K) (f : ι → α)
    (hf : Function.Injective f) (hx : ∀ a ∈ x.support, a ∈ Set.range f) :
    x.mulHeight = Height.mulHeight fun i ↦ x (f i) := by
  have hbij : Function.Bijective
      (fun i : Function.support (fun i ↦ x (f i)) ↦
        (⟨f i.val, Finsupp.mem_support_iff.mpr i.prop⟩ : x.support)) := by
    refine ⟨fun i j h ↦ Subtype.ext (hf (congrArg Subtype.val h)), fun ⟨a, ha⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hx a ha
    exact ⟨⟨i, Finsupp.mem_support_iff.mp ha⟩, rfl⟩
  rw [Height.mulHeight_eq_mulHeight_restrict_support fun i ↦ x (f i), Finsupp.mulHeight,
    ← Height.mulHeight_comp_equiv (Equiv.ofBijective _ hbij)]
  rfl


theorem mulHeight_eq_mulHeight_subtype {s : Finset α} (x : α →₀ K) (hx : x.support ⊆ s) :
    x.mulHeight = Height.mulHeight fun i : s ↦ x i.val :=
  x.mulHeight_eq_mulHeight_comp Subtype.val Subtype.val_injective fun _ ha ↦ ⟨⟨_, hx ha⟩, rfl⟩







theorem mulHeight_pos (x : α →₀ K) : 0 < x.mulHeight :=
  Height.mulHeight_pos _

















end Finsupp

namespace Polynomial

open Height

















































































end Polynomial

namespace MvPolynomial

open Height

section General

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}







theorem logHeight_eq_log_mulHeight (p : MvPolynomial σ K) :
    p.logHeight = Real.log p.mulHeight := rfl



theorem mulHeight_pos (p : MvPolynomial σ K) : 0 < p.mulHeight := Finsupp.mulHeight_pos _































end General












end MvPolynomial



















end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/MvHasseDeriv.lean
section




section

open Nat

noncomputable section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]




theorem choose_add_mul_choose (a b c : ℕ) :
    (a + b).choose b * (a + b + c).choose c
      = (b + c).choose b * (a + (b + c)).choose (b + c) := by
  have e1 : (a + b).choose b * a ! * b ! = (a + b)! :=
    Nat.add_choose_mul_factorial_mul_factorial a b
  have e2 : (a + b + c).choose c * (a + b)! * c ! = (a + b + c)! :=
    Nat.add_choose_mul_factorial_mul_factorial (a + b) c
  have e3 : (b + c).choose c * b ! * c ! = (b + c)! :=
    Nat.add_choose_mul_factorial_mul_factorial b c
  have e4 : (a + (b + c)).choose (b + c) * a ! * (b + c)! = (a + (b + c))! :=
    Nat.add_choose_mul_factorial_mul_factorial a (b + c)
  refine Nat.eq_of_mul_eq_mul_right (m := a ! * b ! * c !)
    (Nat.mul_pos (Nat.mul_pos a.factorial_pos b.factorial_pos) c.factorial_pos) ?_
  calc (a + b).choose b * (a + b + c).choose c * (a ! * b ! * c !)
      = ((a + b).choose b * a ! * b !) * ((a + b + c).choose c * c !) := by ring
    _ = (a + b + c).choose c * (a + b)! * c ! := by rw [e1]; ring
    _ = (a + b + c)! := e2
    _ = (a + (b + c))! := by rw [add_assoc]
    _ = (a + (b + c)).choose (b + c) * a ! * (b + c)! := e4.symm
    _ = (a + (b + c)).choose (b + c) * a ! * ((b + c).choose c * b ! * c !) := by rw [e3]
    _ = (b + c).choose c * (a + (b + c)).choose (b + c) * (a ! * b ! * c !) := by ring
    _ = (b + c).choose b * (a + (b + c)).choose (b + c) * (a ! * b ! * c !) := by
        rw [Nat.choose_symm_add]


theorem prod_choose_eq_zero {μ m : σ →₀ ℕ} (h : ¬ μ ≤ m) :
    (μ.prod fun j k ↦ (m j).choose k) = 0 := by
  rw [Finsupp.le_def] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact Finset.prod_eq_zero (i := j) (Finsupp.mem_support_iff.mpr (by omega))
    (Nat.choose_eq_zero_of_lt hj)






theorem hasseDeriv_apply (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ P = ∑ m ∈ P.support,
      monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * P.coeff m) := by
  rw [hasseDeriv, Module.Basis.constr_apply]
  rw [show (basisMonomials σ R).repr P = AddMonoidAlgebra.coeff P from rfl, sum_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_monomial, smul_eq_mul, mul_comm]


@[simp]
theorem hasseDeriv_monomial (μ m : σ →₀ ℕ) (a : R) :
    hasseDeriv μ (monomial m a) = monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * a) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [hasseDeriv_apply]
    simp [support_monomial, ha, coeff_monomial]


theorem hasseDeriv_coeff (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (n : σ →₀ ℕ) :
    (hasseDeriv μ P).coeff n
      = ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : R) * P.coeff (n + μ) := by
  classical
  rw [hasseDeriv_apply, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single (n + μ)]
  · rw [if_pos (add_tsub_cancel_right n μ)]
    have h : (μ.prod fun j k ↦ ((n + μ) j).choose k) = μ.prod fun j k ↦ (n j + k).choose k :=
      Finsupp.prod_congr fun j _ ↦ by rw [Finsupp.add_apply]
    rw [h]
  · intro m _ hne
    by_cases h : m - μ = n
    · rw [if_pos h]
      have hle : ¬ μ ≤ m := fun hle ↦ hne (by rw [← h, tsub_add_cancel_of_le hle])
      rw [prod_choose_eq_zero hle]
      simp
    · rw [if_neg h]
  · intro h
    rw [notMem_support_iff.mp h]
    simp


@[simp]
theorem hasseDeriv_zero : (hasseDeriv 0 : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) = .id := by
  ext P n
  simp [hasseDeriv_coeff]


theorem hasseDeriv_zero_apply (P : MvPolynomial σ R) : hasseDeriv 0 P = P := by
  rw [hasseDeriv_zero]; rfl




theorem prod_choose_comp (μ ν n : σ →₀ ℕ) :
    (μ.prod fun j k ↦ (n j + k).choose k) * (ν.prod fun j k ↦ ((n + μ) j + k).choose k)
      = (μ.prod fun j k ↦ (k + ν j).choose k) * ((μ + ν).prod fun j k ↦ (n j + k).choose k) := by
  classical
  set s : Finset σ := μ.support ∪ ν.support with hs
  have h1 : (μ.prod fun j k ↦ (n j + k).choose k) = ∏ j ∈ s, (n j + μ j).choose (μ j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
  have h2 : (ν.prod fun j k ↦ ((n + μ) j + k).choose k)
      = ∏ j ∈ s, (n j + μ j + ν j).choose (ν j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_right _ (by simp)
  have h3 : (μ.prod fun j k ↦ (k + ν j).choose k) = ∏ j ∈ s, (μ j + ν j).choose (μ j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
  have h4 : ((μ + ν).prod fun j k ↦ (n j + k).choose k)
      = ∏ j ∈ s, (n j + (μ j + ν j)).choose (μ j + ν j) :=
    Finsupp.prod_of_support_subset _
      (Finsupp.support_add.trans (Finset.union_subset_union subset_rfl subset_rfl)) _ (by simp)
  rw [h1, h2, h3, h4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ choose_add_mul_choose (n j) (μ j) (ν j)


theorem hasseDeriv_comp (μ ν : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P)
      = (μ.prod fun j k ↦ (k + ν j).choose k) • hasseDeriv (μ + ν) P := by
  ext n
  rw [coeff_smul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, nsmul_eq_mul,
    ← add_assoc, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    prod_choose_comp μ ν n]








theorem hasseDeriv_single_one (j : σ) (P : MvPolynomial σ R) :
    hasseDeriv (Finsupp.single j 1) P = pderiv j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
      rw [hasseDeriv_monomial, pderiv_monomial]
      rw [Finsupp.prod_single_index (by simp)]
      rw [Nat.choose_one_right, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq]























end MvPolynomial

end
end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/MvHasseDerivHeight.lean
section




section

open Nat

noncomputable section

namespace AbsoluteValue

variable {K : Type*} [Field K]


theorem apply_natCast_le (v : AbsoluteValue K ℝ) (n : ℕ) : v (n : K) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : ((n + 1 : ℕ) : K) = (n : K) + 1 := by push_cast; ring
      have h2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [h1, h2]
      calc v ((n : K) + 1) ≤ v (n : K) + v 1 := v.add_le _ _
        _ ≤ (n : ℝ) + 1 := by rw [v.map_one]; linarith

end AbsoluteValue

namespace MvPolynomial

variable {σ K : Type*} [Field K]


theorem prod_choose_le_two_pow (μ m : σ →₀ ℕ) :
    (μ.prod fun j k ↦ (m j).choose k) ≤ 2 ^ (m.sum fun _ k ↦ k) := by
  classical
  calc (μ.prod fun j k ↦ (m j).choose k) ≤ ∏ j ∈ μ.support, 2 ^ m j :=
        Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun j _ ↦ Nat.choose_le_two_pow (m j) (μ j)
    _ = 2 ^ ∑ j ∈ μ.support, m j := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ ∑ j ∈ μ.support ∪ m.support, m j :=
        Nat.pow_le_pow_right (by norm_num)
          (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    _ = 2 ^ (m.sum fun _ k ↦ k) := by
        rw [Finsupp.sum]
        congr 1
        exact (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦
          Finsupp.notMem_support_iff.mp hj).symm


theorem sum_le_totalDegree_of_coeff_ne_zero {P : MvPolynomial σ K} {m : σ →₀ ℕ}
    (h : P.coeff m ≠ 0) : (m.sum fun _ k ↦ k) ≤ P.totalDegree :=
  le_totalDegree (mem_support_iff.mpr h)


theorem iSup_coeff_hasseDeriv_le (v : AbsoluteValue K ℝ) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n))
      ≤ 2 ^ P.totalDegree * ⨆ n : σ →₀ ℕ, v (P.coeff n) := by
  have hnn : (0 : ℝ) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun n ↦ ?_) (by positivity)
  rw [hasseDeriv_coeff, map_mul]
  rcases eq_or_ne (P.coeff (n + μ)) 0 with h | h
  · rw [h, map_zero, mul_zero]
    positivity
  · have hc : v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) ≤ 2 ^ P.totalDegree := by
      refine (v.apply_natCast_le _).trans ?_
      have h1 : (μ.prod fun j k ↦ (n j + k).choose k) ≤ 2 ^ ((n + μ).sum fun _ k ↦ k) := by
        refine le_trans (le_of_eq ?_) (prod_choose_le_two_pow μ (n + μ))
        exact Finsupp.prod_congr fun j _ ↦ by rw [Finsupp.add_apply]
      have h2 : ((n + μ).sum fun _ k ↦ k) ≤ P.totalDegree := sum_le_totalDegree_of_coeff_ne_zero h
      calc ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : ℝ)
          ≤ ((2 ^ ((n + μ).sum fun _ k ↦ k) : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ ((2 ^ P.totalDegree : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) h2
        _ = 2 ^ P.totalDegree := by push_cast; ring
    exact mul_le_mul hc (le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v) (n + μ))
      (v.nonneg _) (by positivity)


theorem iSup_coeff_hasseDeriv_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n)) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := by
  have hnn : (0 : ℝ) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun n ↦ ?_) hnn
  rw [hasseDeriv_coeff, map_mul]
  have hc : v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) ≤ 1 :=
    hv.apply_natCast_le_one
  calc v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) * v (P.coeff (n + μ))
      ≤ 1 * v (P.coeff (n + μ)) := by gcongr
    _ = v (P.coeff (n + μ)) := one_mul _
    _ ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) :=
        le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v) (n + μ)







end MvPolynomial

end
end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/GaussLemma.lean
section




section

namespace Finsupp

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] {α β γ : Type*}




lemma exists_min_eq_iSup_apply {δ : Type*} [LinearOrder δ] (f : α → δ) {x : α →₀ K} (hx : x ≠ 0)
    (v : AbsoluteValue K ℝ) :
    ∃ i, v (x i) = (⨆ m : α, v (x m)) ∧ ∀ a, f a < f i → v (x a) < ⨆ m : α, v (x m) := by
  classical
  obtain ⟨i₁, hi₁⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hpos : 0 < ⨆ m : α, v (x m) :=
    lt_of_lt_of_le (v.pos (Finsupp.mem_support_iff.mp hi₁))
      (le_ciSup (bddAbove_range_apply x v) i₁)
  have hne : Nonempty x.support := ⟨⟨i₁, hi₁⟩⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : x.support, v (x i.val) = ⨆ i : x.support, v (x i.val) :=
    exists_eq_ciSup_of_finite
  have hSne : (x.support.filter fun m ↦ v (x m) = ⨆ m : α, v (x m)).Nonempty :=
    ⟨i₀.val, by simp [i₀.prop, hi₀, iSup_apply_eq_iSup_support x]⟩
  obtain ⟨i, hiS, hmin⟩ := Finset.exists_min_image _ f hSne
  refine ⟨i, (Finset.mem_filter.mp hiS).2, fun a ha ↦ ?_⟩
  rcases eq_or_lt_of_le (le_ciSup (bddAbove_range_apply x v) a) with h | h
  · refine absurd (hmin a (Finset.mem_filter.mpr ⟨?_, h⟩)) ha.not_ge
    refine Finsupp.mem_support_iff.mpr fun hc ↦ ?_
    rw [hc, map_zero] at h
    exact hpos.ne h
  · exact h



variable [AdmissibleAbsValues K]













end Finsupp

namespace Polynomial

open Height AdmissibleAbsValues









































end Polynomial

namespace MvPolynomial

open Height AdmissibleAbsValues

section LocalFactor

variable {K : Type*} [Field K] {σ : Type*}




private lemma coeff_ne_zero {R : Type*} {τ : Type*} [CommSemiring R]
    {p : MvPolynomial τ R} (hp : p ≠ 0) :
    AddMonoidAlgebra.coeff p ≠ 0 :=
  Finsupp.support_nonempty_iff.mp (MvPolynomial.support_nonempty.mpr hp)


theorem iSup_coeff_pos {v : AbsoluteValue K ℝ} {p : MvPolynomial σ K} (hp : p ≠ 0) :
    0 < ⨆ m : σ →₀ ℕ, v (p.coeff m) := by
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hp)
  exact lt_of_lt_of_le (v.pos (Finsupp.mem_support_iff.mp hm))
    (le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff p) v) m)

private lemma iSup_coeff_mul_le {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) := by
  classical
  have hbp := Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff p) v
  have hbq := Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff q) v
  have hnp : (0 : ℝ) ≤ ⨆ m : σ →₀ ℕ, v (p.coeff m) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hnq : (0 : ℝ) ≤ ⨆ m : σ →₀ ℕ, v (q.coeff m) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rw [MvPolynomial.coeff_mul]
  refine hv.apply_sum_le.trans (Real.iSup_le ?_ (by positivity))
  rintro ⟨⟨a, b⟩, hab⟩
  rw [map_mul]
  exact mul_le_mul (le_ciSup hbp a) (le_ciSup hbq b) (v.nonneg _) hnp

private lemma le_iSup_coeff_mul [LinearOrder σ] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (⨆ m : σ →₀ ℕ, v (p.coeff m)) * (⨆ m : σ →₀ ℕ, v (q.coeff m))
      ≤ ⨆ m : σ →₀ ℕ, v ((p * q).coeff m) := by
  classical
  have hbp := Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff p) v
  have hbq := Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff q) v
  have hbpq := Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff (p * q)) v
  obtain ⟨i, hi, hilt⟩ :=
    Finsupp.exists_min_eq_iSup_apply (toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) (coeff_ne_zero hp) v
  obtain ⟨j, hj, hjlt⟩ :=
    Finsupp.exists_min_eq_iSup_apply (toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) (coeff_ne_zero hq) v
  have key : v ((p * q).coeff (i + j)) = v (p.coeff i * q.coeff j) := by
    rw [MvPolynomial.coeff_mul]
    refine hv.apply_sum_eq_of_lt (fun x ↦ (v.map_neg x).symm)
      (l := fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.coeff x.1 * q.coeff x.2)
      (k := (i, j)) (Finset.mem_antidiagonal.mpr rfl) ?_
    rintro ⟨a, b⟩ hab hne
    have hsum : a + b = i + j := Finset.mem_antidiagonal.mp hab
    have hane : a ≠ i := by
      rintro rfl
      exact hne (by simp [add_left_cancel hsum])
    rw [map_mul, map_mul]
    change v (AddMonoidAlgebra.coeff p a) * v (AddMonoidAlgebra.coeff q b) <
      v (AddMonoidAlgebra.coeff p i) * v (AddMonoidAlgebra.coeff q j)
    rw [hi, hj]
    rcases lt_or_gt_of_ne (fun h ↦ hane (toLex.injective h)) with h | h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_ciSup hbq b) (v.nonneg _))
        (mul_lt_mul_of_pos_right (hilt a h) (iSup_coeff_pos hq))
    · have hb : toLex b < toLex j := by
        have heq : toLex a + toLex b = toLex i + toLex j := by
          rw [← toLex_add, ← toLex_add, hsum]
        by_contra hcon
        exact absurd heq (ne_of_gt (add_lt_add_of_lt_of_le h (not_lt.mp hcon)))
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_ciSup hbp a) (v.nonneg _))
        (mul_lt_mul_of_pos_left (hjlt b hb) (iSup_coeff_pos hp))
  calc (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)
      = v ((p * q).coeff (i + j)) := by
        rw [key, map_mul]
        change _ = v (AddMonoidAlgebra.coeff p i) * v (AddMonoidAlgebra.coeff q j)
        exact congrArg₂ (· * ·) hi.symm hj.symm
    _ ≤ ⨆ m : σ →₀ ℕ, v ((p * q).coeff m) := le_ciSup hbpq _


theorem iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      = (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  classical
  let _ : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact le_antisymm (iSup_coeff_mul_le hv p q) (le_iSup_coeff_mul hv hp hq)



end LocalFactor



















end MvPolynomial



















end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/Gelfond.lean
section




section

namespace Nat











end Nat

namespace Finsupp

open Finset

variable {K : Type*} [Field K]



private lemma sum_antidiagonal_le {α : Type*} [AddCommMonoid α] [IsCancelAdd α]
    [HasAntidiagonal α] (v : AbsoluteValue K ℝ) (x y : α →₀ K) (m : α) :
    v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ x.support.card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
  classical
  calc v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ ∑ a ∈ antidiagonal m, v (x a.1 * y a.2) := v.sum_le _ _
    _ = ∑ a ∈ (antidiagonal m).filter (fun a ↦ a.1 ∈ x.support), v (x a.1 * y a.2) :=
        (Finset.sum_filter_of_ne fun a _ ha ↦ by
          refine Finsupp.mem_support_iff.mpr fun hc ↦ ha ?_
          rw [hc, zero_mul, map_zero]).symm
    _ ≤ ∑ _a ∈ (antidiagonal m).filter (fun a ↦ a.1 ∈ x.support),
          (⨆ i : α, v (x i)) * ⨆ i : α, v (y i) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [map_mul]
        exact mul_le_mul (le_ciSup (bddAbove_range_apply x v) a.1)
          (le_ciSup (bddAbove_range_apply y v) a.2) (v.nonneg _)
          (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    _ ≤ x.support.card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        · exact mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
            (Real.iSup_nonneg fun _ ↦ v.nonneg _)
        · exact_mod_cast Finset.card_le_card_of_injOn Prod.fst
            (fun a ha ↦ (Finset.mem_filter.mp ha).2)
            (fun a ha b hb hab ↦ Prod.ext hab (by
              have ha' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
              have hb' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hb).1
              rw [← hab] at hb'
              exact add_left_cancel (ha'.trans hb'.symm)))



end Finsupp

namespace Polynomial

open Height AdmissibleAbsValues Finset























































end Polynomial

namespace MvPolynomial

open Height AdmissibleAbsValues Finset

section LocalFactor

variable {K : Type*} [Field K] {σ : Type*}




theorem iSup_coeff_mul_le_card_support (v : AbsoluteValue K ℝ) (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ (min #p.support #q.support : ℕ)
        * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)) := by
  classical
  have hnn : (0 : ℝ) ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rw [Nat.cast_min, min_mul_of_nonneg _ _ hnn]
  refine le_min ?_ ?_
  · rw [coeff_mul]
    exact Finsupp.sum_antidiagonal_le v (AddMonoidAlgebra.coeff p) (AddMonoidAlgebra.coeff q) m
  · rw [mul_comm p q, coeff_mul, mul_comm (⨆ m : σ →₀ ℕ, v (p.coeff m))]
    exact Finsupp.sum_antidiagonal_le v (AddMonoidAlgebra.coeff q) (AddMonoidAlgebra.coeff p) m



end LocalFactor











end MvPolynomial













end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/PolynomialDeterminantHeight.lean
section




section

open Finset Height AdmissibleAbsValues

namespace MvPolynomial















section Local

variable {K : Type*} [Field K] {σ ι : Type*} {v : AbsoluteValue K ℝ}


theorem bddAbove_range_coeff (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) :
    BddAbove (Set.range fun ν ↦ v (P.coeff ν)) :=
  Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v


theorem le_iSup_coeff (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) (ν : σ →₀ ℕ) :
    v (P.coeff ν) ≤ ⨆ ρ, v (P.coeff ρ) :=
  le_ciSup (bddAbove_range_coeff P v) ν






theorem iSup_coeff_one (v : AbsoluteValue K ℝ) :
    (⨆ ν : σ →₀ ℕ, v ((1 : MvPolynomial σ K).coeff ν)) = 1 := by
  classical
  have h0 : v ((1 : MvPolynomial σ K).coeff 0) = 1 := by
    rw [MvPolynomial.coeff_one, if_pos rfl, map_one]
  refine le_antisymm (Real.iSup_le (fun ν ↦ ?_) zero_le_one) (le_of_eq_of_le h0.symm
    (le_iSup_coeff _ v 0))
  rcases eq_or_ne ν 0 with rfl | h
  · exact le_of_eq h0
  · rw [MvPolynomial.coeff_one, if_neg (Ne.symm h), map_zero]
    exact zero_le_one






theorem iSup_coeff_sum_le (s : Finset ι) (f : ι → MvPolynomial σ K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∑ a ∈ s, f a).coeff ν)) ≤ #s * C := by
  refine Real.iSup_le (fun ν ↦ ?_) (by positivity)
  rw [coeff_sum]
  refine le_trans (v.sum_le _ _) ?_
  calc ∑ a ∈ s, v ((f a).coeff ν) ≤ ∑ _a ∈ s, C :=
        Finset.sum_le_sum fun a ha ↦ le_trans (le_iSup_coeff _ v ν) (hf a ha)
    _ = #s * C := by rw [Finset.sum_const, nsmul_eq_mul]


theorem iSup_coeff_sum_le_of_isNonarchimedean (hv : IsNonarchimedean v) (s : Finset ι)
    (f : ι → MvPolynomial σ K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∑ a ∈ s, f a).coeff ν)) ≤ C := by
  refine Real.iSup_le (fun ν ↦ ?_) hC
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  rw [coeff_sum]
  obtain ⟨b, hb, hble⟩ := hv.finset_image_add_of_nonempty (g := fun a ↦ (f a).coeff ν) hs
  exact le_trans hble (le_trans (le_iSup_coeff _ v ν) (hf b hb))

end Local

















end MvPolynomial

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/MultiHomogeneous.lean
section




section

open Finset

namespace MvPolynomial

variable {κ ι R : Type*} [CommRing R] [Fintype ι]



section Weight

variable [Finite κ] [DecidableEq κ]


def blockWeight (κ ι : Type*) [DecidableEq κ] : κ × ι → (κ → ℕ) := fun p ↦ Pi.single p.1 1

theorem weight_blockWeight (ν : κ × ι →₀ ℕ) (h : κ) :
    Finsupp.weight (blockWeight κ ι) ν h = ∑ i, ν (h, i) := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (g := fun h' ↦ if h' = h then ∑ i, ν (h', i) else 0)
    (fun h' _ ↦ ?_), Finset.sum_ite_eq' Finset.univ h]
  · simp
  · by_cases hh : h' = h
    · subst hh
      simp [blockWeight]
    · simp [blockWeight, hh]

theorem isMultiHomogeneous_iff {d : κ → ℕ} {P : MvPolynomial (κ × ι) R} :
    IsMultiHomogeneous d P ↔ IsWeightedHomogeneous (blockWeight κ ι) P d := by
  constructor
  · intro hP ν hν
    funext h
    rw [weight_blockWeight]
    exact hP hν h
  · intro hP ν hν h
    rw [← weight_blockWeight ν h, hP hν]

end Weight



section Aeval

variable {σ M : Type*} [AddCommMonoid M] {w : σ → M}

theorem IsWeightedHomogeneous.finset_prod {α : Type*} {s : Finset α}
    {f : α → MvPolynomial σ R} {m : α → M}
    (h : ∀ a ∈ s, IsWeightedHomogeneous w (f a) (m a)) :
    IsWeightedHomogeneous w (∏ a ∈ s, f a) (∑ a ∈ s, m a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isWeightedHomogeneous_one (R := R) (σ := σ) w
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

theorem IsWeightedHomogeneous.finset_sum {α : Type*} {s : Finset α}
    {f : α → MvPolynomial σ R} {m : M}
    (h : ∀ a ∈ s, IsWeightedHomogeneous w (f a) m) :
    IsWeightedHomogeneous w (∑ a ∈ s, f a) m := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isWeightedHomogeneous_zero (R := R) (σ := σ) w m
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))


theorem IsWeightedHomogeneous.aeval {τ : Type*} {w' : τ → M} {g : σ → MvPolynomial τ R}
    (hg : ∀ s, IsWeightedHomogeneous w' (g s) (w s)) {P : MvPolynomial σ R} {m : M}
    (hP : IsWeightedHomogeneous w P m) :
    IsWeightedHomogeneous w' (MvPolynomial.aeval g P) m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine IsWeightedHomogeneous.finset_sum fun ν hν ↦ ?_
  rw [aeval_monomial]
  have hprod : IsWeightedHomogeneous w' (ν.prod fun s k ↦ g s ^ k) m := by
    rw [Finsupp.prod]
    have := IsWeightedHomogeneous.finset_prod (w := w') (s := ν.support)
      (f := fun s ↦ g s ^ ν s) (m := fun s ↦ ν s • w s)
      (fun s _ ↦ (hg s).pow (ν s))
    have hw : ∑ a ∈ ν.support, ν a • w a = Finsupp.weight w ν := by
      rw [Finsupp.weight_apply, Finsupp.sum]
    rwa [hw, hP (mem_support_iff.mp hν)] at this
  simpa using hprod.C_mul _

end Aeval



section BlockSubst



@[simp]
theorem blockSubst_X (A : Matrix ι ι R) (h : κ) (j : ι) :
    blockSubst A (X (h, j)) = ∑ i, C (A j i) * X ((h, i) : κ × ι) := by
  simp [blockSubst]

theorem blockSubst_comp (A B : Matrix ι ι R) (P : MvPolynomial (κ × ι) R) :
    blockSubst A (blockSubst B P) = blockSubst (B * A) P := by
  have : (blockSubst A).comp (blockSubst B)
      = (blockSubst (B * A) : MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ι) R) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, j⟩ := p
    rw [AlgHom.comp_apply, blockSubst_X, map_sum, blockSubst_X (B * A) h j]
    calc ∑ i, blockSubst A (C (B j i) * X ((h, i) : κ × ι))
        = ∑ i, ∑ l, C (B j i * A i l) * X ((h, l) : κ × ι) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, MvPolynomial.algHom_C, blockSubst_X, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            simp only [MvPolynomial.algebraMap_eq, map_mul]; ring
      _ = ∑ l, ∑ i, C (B j i * A i l) * X ((h, l) : κ × ι) := Finset.sum_comm
      _ = ∑ l, C ((B * A) j l) * X ((h, l) : κ × ι) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mul_apply, ← Finset.sum_mul, ← map_sum]
  exact congrArg (fun f ↦ f P) this

variable [DecidableEq ι]

theorem blockSubst_one (P : MvPolynomial (κ × ι) R) :
    blockSubst (1 : Matrix ι ι R) P = P := by
  have : (blockSubst (1 : Matrix ι ι R)
      : MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ι) R) = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, j⟩ := p
    rw [blockSubst_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  exact congrArg (fun f ↦ f P) this

theorem blockSubst_blockSubst {A M : Matrix ι ι R} (hMA : M * A = 1)
    (P : MvPolynomial (κ × ι) R) : blockSubst A (blockSubst M P) = P := by
  rw [blockSubst_comp, hMA, blockSubst_one]

omit [DecidableEq ι] in
variable [Finite κ] [DecidableEq κ] in
omit [DecidableEq κ] in
theorem IsMultiHomogeneous.blockSubst {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (A : Matrix ι ι R) :
    IsMultiHomogeneous d (MvPolynomial.blockSubst A P) := by
  classical
  rw [isMultiHomogeneous_iff] at hP ⊢
  refine IsWeightedHomogeneous.aeval (fun p ↦ ?_) hP
  obtain ⟨h, j⟩ := p
  refine IsWeightedHomogeneous.finset_sum fun i _ ↦ ?_
  have hX : IsWeightedHomogeneous (blockWeight κ ι)
      (X ((h, i) : κ × ι) : MvPolynomial (κ × ι) R) (blockWeight κ ι (h, i)) :=
    isWeightedHomogeneous_X R (blockWeight κ ι) (h, i)
  simpa [blockWeight] using hX.C_mul (A j i)

end BlockSubst



section ChainRule

theorem pderiv_blockSubst (A : Matrix ι ι R) (h₀ : κ) (k : ι) (Q : MvPolynomial (κ × ι) R) :
    pderiv ((h₀, k) : κ × ι) (blockSubst A Q)
      = ∑ j, A j k • blockSubst A (pderiv ((h₀, j) : κ × ι) Q) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      simp only [map_add, hp, hq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_add]
  | mul_X p s hp =>
      obtain ⟨h₁, j₁⟩ := s
      have hbX : blockSubst A (X ((h₁, j₁) : κ × ι)) = ∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι) :=
        blockSubst_X A h₁ j₁
      have hd : pderiv ((h₀, k) : κ × ι) (∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι))
          = if h₁ = h₀ then C (A j₁ k) else 0 := by
        rw [map_sum]
        by_cases hh : h₁ = h₀
        · subst hh
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            rw [pderiv_C_mul, pderiv_X_of_ne (by simp [hik]), mul_zero]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · rw [if_neg hh, Finset.sum_eq_zero]
          intro i _
          rw [pderiv_C_mul, pderiv_X_of_ne (by simp [hh]), mul_zero]
      rw [map_mul, pderiv_mul, hp, hbX, hd]
      have hrhs : ∀ j : ι,
          A j k • blockSubst A (pderiv ((h₀, j) : κ × ι) (p * X ((h₁, j₁) : κ × ι)))
          = A j k • (blockSubst A (pderiv ((h₀, j) : κ × ι) p)
              * ∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι))
            + A j k • (blockSubst A p * (if (h₁, j₁) = ((h₀, j) : κ × ι) then 1 else 0)) := by
        intro j
        rw [pderiv_mul, map_add, map_mul, map_mul, hbX, smul_add]
        congr 2
        classical
        rw [pderiv_X]
        by_cases hij : (h₁, j₁) = ((h₀, j) : κ × ι) <;> simp [hij]
      rw [Finset.sum_congr rfl fun j _ ↦ hrhs j, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ smul_mul_assoc _ _ _
      · by_cases hh : h₁ = h₀
        · subst hh
          rw [Finset.sum_eq_single j₁]
          · simp [MvPolynomial.smul_eq_C_mul, mul_comm]
          · intro j _ hj
            simp [Ne.symm hj]
          · intro hj; exact absurd (Finset.mem_univ j₁) hj
        · rw [if_neg hh, mul_zero, Finset.sum_eq_zero]
          intro j _
          simp [hh]

end ChainRule



section Vanishing

variable [DecidableEq κ]

theorem sum_single_block (h₀ : κ) (j : ι) (h : κ) :
    ∑ i, (Finsupp.single ((h₀, j) : κ × ι) 1) (h, i) = if h = h₀ then 1 else 0 := by
  by_cases hh : h = h₀
  · subst hh
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [if_neg hh, Finset.sum_eq_zero]
    intro i _
    have hne : ((h₀, j) : κ × ι) ≠ (h, i) := fun hc ↦ hh (congrArg Prod.fst hc).symm
    simp [hne]

variable {K : Type*} [Field K] [CharZero K] [DecidableEq ι] [Fintype κ]

omit [DecidableEq κ] in

theorem coeff_blockSubst_hasseDeriv_eq_zero {A M : Matrix ι ι K} (hAM : A * M = 1) :
    ∀ (N : ℕ) (I : κ × ι →₀ ℕ), ∑ t, I t = N →
      ∀ (Q : MvPolynomial (κ × ι) K) (J : κ × ι →₀ ℕ),
        (∀ I' : κ × ι →₀ ℕ, (∀ h, ∑ i, I' (h, i) = ∑ i, I (h, i)) → Q.coeff (J + I') = 0) →
        (blockSubst M (hasseDeriv I (blockSubst A Q))).coeff J = 0 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro I hIN Q J hQ
    rcases eq_or_ne I 0 with rfl | hI0
    · rw [hasseDeriv_zero_apply, blockSubst_blockSubst hAM]
      simpa using hQ 0 (fun h ↦ rfl)
    · obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hI0
      obtain ⟨h₀, k⟩ := s
      set I'' : κ × ι →₀ ℕ := I - Finsupp.single ((h₀, k) : κ × ι) 1 with hI''def
      have hIs : 1 ≤ I (h₀, k) := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
      have hIeq : I'' + Finsupp.single ((h₀, k) : κ × ι) 1 = I := by
        ext t
        rcases eq_or_ne t ((h₀, k) : κ × ι) with rfl | ht
        · simp only [hI''def, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [hI''def, Ne.symm ht]
      have hblk : ∀ h : κ, ∑ i, I (h, i) = ∑ i, I'' (h, i) + (if h = h₀ then 1 else 0) := by
        intro h
        rw [← hIeq]
        simp only [Finsupp.add_apply]
        rw [Finset.sum_add_distrib, sum_single_block]
      have hsingle : ∑ t : κ × ι, (Finsupp.single ((h₀, k) : κ × ι) 1) t = 1 := by
        rw [Finset.sum_eq_single ((h₀, k) : κ × ι)]
        · simp
        · intro t _ ht
          simp [Ne.symm ht]
        · intro ht; exact absurd (Finset.mem_univ ((h₀, k) : κ × ι)) ht
      have hdeg : ∑ t, I'' t < N := by
        have hsum := congrArg (fun f : κ × ι →₀ ℕ ↦ ∑ t, f t) hIeq
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, hsingle] at hsum
        omega
      set c : ℕ := I''.prod fun j k' ↦ (k' + (Finsupp.single ((h₀, k) : κ × ι) 1) j).choose k'
        with hcdef
      have hc : 0 < c := by
        rw [hcdef, Finsupp.prod]
        exact Finset.prod_pos fun j _ ↦ Nat.choose_pos (Nat.le_add_right _ _)
      have hcomp : hasseDeriv I'' (hasseDeriv (Finsupp.single ((h₀, k) : κ × ι) 1)
          (blockSubst A Q)) = (c : ℕ) • hasseDeriv I (blockSubst A Q) := by
        rw [hasseDeriv_comp, hIeq]
      have hzero : (blockSubst M (hasseDeriv I'' (hasseDeriv (Finsupp.single
          ((h₀, k) : κ × ι) 1) (blockSubst A Q)))).coeff J = 0 := by
        rw [hasseDeriv_single_one, pderiv_blockSubst]
        rw [map_sum, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, map_smul, coeff_smul, smul_eq_mul]
        have hzz := ih (∑ t, I'' t) hdeg I'' rfl (pderiv ((h₀, j) : κ × ι) Q) J ?_
        · rw [hzz, mul_zero]
        · intro I''' hI'''
          rw [← hasseDeriv_single_one, hasseDeriv_coeff]
          have : Q.coeff (J + I''' + Finsupp.single ((h₀, j) : κ × ι) 1) = 0 := by
            rw [add_assoc]
            refine hQ _ fun h ↦ ?_
            simp only [Finsupp.add_apply]
            rw [Finset.sum_add_distrib, sum_single_block, hI''' h, hblk h]
          rw [this, mul_zero]
      rw [hcomp, map_nsmul, coeff_smul, nsmul_eq_mul] at hzero
      have hcK : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
      exact (mul_eq_zero.mp hzero).resolve_left hcK

end Vanishing



section Monomials

theorem IsMultiHomogeneous.coeff_hasseDeriv {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) {I ν : κ × ι →₀ ℕ} (hν : (hasseDeriv I P).coeff ν ≠ 0) (h : κ) :
    ∑ i, ν (h, i) + ∑ i, I (h, i) = d h := by
  rw [hasseDeriv_coeff] at hν
  have hc : P.coeff (ν + I) ≠ 0 := fun hc ↦ hν (by rw [hc, mul_zero])
  rw [← hP hc h, ← Finset.sum_add_distrib]
  rfl


theorem IsMultiHomogeneous.hasseDeriv {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) :
    IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) (hasseDeriv I P) := by
  intro ν hν h
  have h1 := hP.coeff_hasseDeriv hν h
  change ∑ i, ν (h, i) = d h - ∑ i, I (h, i)
  omega

section TotalDegree

variable [Fintype κ]


theorem IsMultiHomogeneous.sum_eq {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) {ν : κ × ι →₀ ℕ} (hν : P.coeff ν ≠ 0) :
    ∑ t, ν t = ∑ h, d h := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun h _ ↦ hP hν h

end TotalDegree

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ]


noncomputable def blockSplit : (κ × ι →₀ ℕ) ≃ (κ → ι →₀ ℕ) :=
  Finsupp.equivFunOnFinite.trans <| (Equiv.curry κ ι ℕ).trans <|
    Equiv.piCongrRight fun _ ↦ Finsupp.equivFunOnFinite.symm

omit [DecidableEq ι] [DecidableEq κ] in
@[simp]
theorem blockSplit_apply (ν : κ × ι →₀ ℕ) (h : κ) (i : ι) : blockSplit ν h i = ν (h, i) := rfl


noncomputable def multiMons (d : κ → ℕ) : Finset (κ × ι →₀ ℕ) :=
  (Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)).map
    (blockSplit (κ := κ) (ι := ι)).symm.toEmbedding

@[simp]
theorem mem_multiMons {d : κ → ℕ} {ν : κ × ι →₀ ℕ} :
    ν ∈ multiMons d ↔ ∀ h, ∑ i, ν (h, i) = d h := by
  rw [multiMons, Finset.mem_map_equiv]
  simp only [Fintype.mem_piFinset, Finset.mem_finsuppAntidiag, Equiv.symm_symm]
  have hsum : ∀ (μ : κ × ι →₀ ℕ) (h : κ),
      (Finset.univ : Finset ι).sum ⇑(blockSplit μ h) = ∑ i, μ (h, i) :=
    fun μ h ↦ Finset.sum_congr rfl fun i _ ↦ blockSplit_apply μ h i
  constructor
  · intro hν h
    rw [← hsum ν h]
    exact (hν h).1
  · intro hν h
    exact ⟨by rw [hsum ν h]; exact hν h, Finset.subset_univ _⟩

theorem card_multiMons (d : κ → ℕ) :
    #(multiMons (ι := ι) d)
      = #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) :=
  Finset.card_map _


theorem mem_multiMons_iff_blockSplit_mem {d : κ → ℕ} {ν : κ × ι →₀ ℕ} :
    ν ∈ multiMons d ↔ blockSplit ν
      ∈ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h) := by
  rw [multiMons, Finset.mem_map_equiv, Equiv.symm_symm]


theorem le_of_mem_multiMons {d : κ → ℕ} {ν : κ × ι →₀ ℕ} (hν : ν ∈ multiMons d) (t : κ × ι) :
    ν t ≤ d t.1 := by
  obtain ⟨h, i⟩ := t
  rw [← mem_multiMons.mp hν h]
  exact Finset.single_le_sum (f := fun i ↦ ν (h, i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)


theorem multiMons_nonempty [Nonempty ι] (d : κ → ℕ) : (multiMons (ι := ι) d).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨blockSplit.symm fun h ↦ Finsupp.single i₀ (d h), mem_multiMons.mpr fun h ↦ ?_⟩
  have hval : ∀ i, (blockSplit.symm fun h ↦ Finsupp.single i₀ (d h) : κ × ι →₀ ℕ) (h, i)
      = Finsupp.single i₀ (d h) i := by
    intro i
    rw [← blockSplit_apply, Equiv.apply_symm_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hval i, Finset.sum_eq_single i₀]
  · exact Finsupp.single_eq_same
  · exact fun i _ hi ↦ Finsupp.single_eq_of_ne hi
  · exact fun hi ↦ absurd (Finset.mem_univ i₀) hi


theorem card_multiMons_le (d : κ → ℕ) :
    #(multiMons (ι := ι) d) ≤ ∏ _t : κ × ι, (d _t.1 + 1) := by
  classical
  have hcard : ∏ t : κ × ι, (d t.1 + 1)
      = #(Fintype.piFinset fun t : κ × ι ↦ Finset.range (d t.1 + 1)) := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun t _ ↦ (Finset.card_range _).symm
  rw [hcard]
  refine Finset.card_le_card_of_injOn (fun ν ↦ (⇑ν : κ × ι → ℕ)) (fun ν hν ↦ ?_)
    (fun a _ b _ hab ↦ DFunLike.coe_injective hab)
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  exact fun t ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_of_mem_multiMons (Finset.mem_coe.mp hν) t))

end Monomials



section OfMulti

variable {K : Type*} [Field K] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : κ → ℕ}


noncomputable def ofMulti (d : κ → ℕ) :
    ((multiMons (ι := ι) d) → K) →ₗ[K] MvPolynomial (κ × ι) K :=
  ∑ ν : (multiMons (ι := ι) d), (monomial (ν : κ × ι →₀ ℕ)).comp (LinearMap.proj ν)

theorem ofMulti_apply (x : (multiMons (ι := ι) d) → K) :
    ofMulti d x = ∑ ν : (multiMons (ι := ι) d), monomial (ν : κ × ι →₀ ℕ) (x ν) := by
  simp [ofMulti, LinearMap.sum_apply]

@[simp]
theorem coeff_ofMulti (x : (multiMons (ι := ι) d) → K) (ν : (multiMons (ι := ι) d)) :
    (ofMulti d x).coeff (ν : κ × ι →₀ ℕ) = x ν := by
  rw [ofMulti_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single ν ?_ (by simp)]
  · simp [coeff_monomial]
  · intro μ _ hμ
    rw [coeff_monomial]
    exact if_neg fun h ↦ absurd (Subtype.ext h) hμ

theorem coeff_ofMulti_of_notMem (x : (multiMons (ι := ι) d) → K) {ν : κ × ι →₀ ℕ}
    (hν : ν ∉ multiMons (ι := ι) d) : (ofMulti d x).coeff ν = 0 := by
  rw [ofMulti_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hne : (μ : κ × ι →₀ ℕ) ≠ ν := fun h ↦ hν (h ▸ μ.2)
  simp [coeff_monomial, hne]

theorem isMultiHomogeneous_ofMulti (x : (multiMons (ι := ι) d) → K) :
    IsMultiHomogeneous d (ofMulti d x) := by
  intro ν hν h
  by_contra hc
  exact hν (coeff_ofMulti_of_notMem x (fun hm ↦ hc (mem_multiMons.mp hm h)))




theorem coeff_blockSubst_ofMulti (M : Matrix ι ι K) (x : (multiMons (ι := ι) d) → K)
    (N : κ × ι →₀ ℕ) :
    (blockSubst M (ofMulti d x)).coeff N
      = ∑ ν : (multiMons (ι := ι) d),
          x ν * (blockSubst M (monomial (ν : κ × ι →₀ ℕ) (1 : K))).coeff N := by
  rw [ofMulti_apply, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [show (monomial (ν : κ × ι →₀ ℕ) (x ν) : MvPolynomial (κ × ι) K)
      = C (x ν) * monomial (ν : κ × ι →₀ ℕ) 1 by rw [C_mul_monomial, mul_one],
    map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, coeff_C_mul]

theorem ofMulti_eq_zero_iff (x : (multiMons (ι := ι) d) → K) :
    ofMulti d x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext ν
    rw [← coeff_ofMulti x ν, h]
    simp
  · rintro rfl
    simp

end OfMulti

end MvPolynomial

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/MonomialDeviation.lean
section




section

open Finset Real

namespace Nat


theorem sum_range_choose_mul_choose (k : ℕ) : ∀ r M : ℕ,
    ∑ a ∈ Finset.range (M + 1), a.choose k * (M - a).choose r = (M + 1).choose (k + r + 1) := by
  intro r
  induction r with
  | zero =>
      intro M
      simp only [Nat.choose_zero_right, mul_one, Nat.add_zero]
      rw [← Nat.sum_Icc_choose M k]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        exact Finset.mem_range.mpr (by omega)
      · intro a ha ha'
        simp only [Finset.mem_range] at ha
        simp only [Finset.mem_Icc] at ha'
        exact Nat.choose_eq_zero_of_lt (by omega)
  | succ r ih =>
      intro M
      induction M with
      | zero => simp [Nat.choose_eq_zero_of_lt]
      | succ M ihM =>
          rw [Finset.sum_range_succ]
          have h0 : (M + 1 - (M + 1)).choose (r + 1) = 0 := by
            rw [Nat.sub_self]; exact Nat.choose_eq_zero_of_lt (by omega)
          rw [h0, mul_zero, Nat.add_zero]
          have key : ∀ a ∈ Finset.range (M + 1),
              a.choose k * (M + 1 - a).choose (r + 1)
                = a.choose k * (M - a).choose r + a.choose k * (M - a).choose (r + 1) := by
            intro a ha
            simp only [Finset.mem_range] at ha
            have : M + 1 - a = (M - a) + 1 := by omega
            rw [this, Nat.choose_succ_succ, Nat.mul_add]
          rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ih M, ihM,
            show k + (r + 1) + 1 = (k + r + 1) + 1 by ring,
            Nat.choose_succ_succ (M + 1) (k + r + 1)]

end Nat

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_fiber_finsuppAntidiag (i₀ : ι) {N a : ℕ} (ha : a ≤ N) :
    #{f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a}
      = #(Finset.finsuppAntidiag (Finset.univ.erase i₀) (N - a)) := by
  have hmem : ∀ f : ι →₀ ℕ, f ∈ {f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a}
      ↔ (∑ x, f x = N ∧ f i₀ = a) := by
    intro f
    simp [Finset.mem_finsuppAntidiag]
  have hmem' : ∀ g : ι →₀ ℕ, g ∈ Finset.finsuppAntidiag (Finset.univ.erase i₀) (N - a)
      ↔ (∑ x ∈ Finset.univ.erase i₀, g x = N - a ∧ g.support ⊆ Finset.univ.erase i₀) := by
    intro g; simp [Finset.mem_finsuppAntidiag]
  refine Finset.card_nbij' (fun f ↦ Finsupp.erase i₀ f) (fun g ↦ Finsupp.update g i₀ a)
    (fun f hf ↦ ?_) (fun g hg ↦ ?_) (fun f hf ↦ ?_) (fun g hg ↦ ?_)
  · rw [Finset.mem_coe, hmem] at hf
    rw [Finset.mem_coe, hmem']
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have : ∑ x ∈ Finset.univ.erase i₀, (Finsupp.erase i₀ f) x
          = ∑ x ∈ Finset.univ.erase i₀, f x :=
        Finset.sum_congr rfl fun x hx ↦ Finsupp.erase_ne (Finset.ne_of_mem_erase hx)
      rw [this]
      have := Finset.add_sum_erase Finset.univ (f ·) (Finset.mem_univ i₀)
      omega
    · rw [Finsupp.support_erase] at hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  · rw [Finset.mem_coe, hmem'] at hg
    rw [Finset.mem_coe, hmem]
    refine ⟨?_, by simp⟩
    change ∑ x, (Finsupp.update g i₀ a) x = N
    have h1 := Finset.add_sum_erase Finset.univ (fun x ↦ (Finsupp.update g i₀ a) x)
      (Finset.mem_univ i₀)
    have h2 : ∑ x ∈ Finset.univ.erase i₀, (Finsupp.update g i₀ a) x
        = ∑ x ∈ Finset.univ.erase i₀, g x :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp [Finsupp.coe_update, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [show ((Finsupp.update g i₀ a) i₀) = a from by simp] at h1
    rw [h2, hg.1] at h1
    omega
  · rw [Finset.mem_coe, hmem] at hf
    ext x
    by_cases hx : x = i₀
    · subst hx; simp [hf.2]
    · simp [hx]
  · rw [Finset.mem_coe, hmem'] at hg
    ext x
    by_cases hx : x = i₀
    · subst hx
      have : g x = 0 := Finsupp.notMem_support_iff.mp
        (fun h ↦ (Finset.mem_erase.mp (hg.2 h)).1 rfl)
      simp [this]
    · simp [hx]

theorem sum_choose_apply_finsuppAntidiag {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (N k : ℕ) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N, (f i₀).choose k
      = (N + n).choose (n + k) := by
  have herase : #(Finset.univ.erase i₀ : Finset ι) = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
    omega
  have hmaps : ∀ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
      f i₀ ∈ Finset.range (N + 1) := by
    intro f hf
    rw [Finset.mem_finsuppAntidiag] at hf
    have : f i₀ ≤ ∑ x, f x := Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    have h1 : ∑ x, f x = N := hf.1
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hstep : ∀ a ∈ Finset.range (N + 1),
      (∑ f ∈ {f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a},
        (f i₀).choose k) = a.choose k * (N + n - 1 - a).choose (n - 1) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.sum_congr rfl (fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]),
      Finset.sum_const, smul_eq_mul, card_fiber_finsuppAntidiag i₀ (by omega), mul_comm]
    congr 1
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, herase]
    have h1 : n + (N - a) - 1 = N + n - 1 - a := by omega
    rw [h1, ← Nat.choose_symm (show N - a ≤ N + n - 1 - a by omega)]
    congr 1
    omega
  rw [Finset.sum_congr rfl hstep]
  have hext : ∑ a ∈ Finset.range (N + 1), a.choose k * (N + n - 1 - a).choose (n - 1)
      = ∑ a ∈ Finset.range (N + n - 1 + 1), a.choose k * (N + n - 1 - a).choose (n - 1) := by
    have hsub : Finset.range (N + 1) ⊆ Finset.range (N + n - 1 + 1) := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    refine Finset.sum_subset hsub (fun a ha ha' ↦ ?_)
    rw [Finset.mem_range] at ha ha'
    have : (N + n - 1 - a).choose (n - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this, Nat.mul_zero]
  rw [hext, Nat.sum_range_choose_mul_choose k (n - 1) (N + n - 1)]
  congr 1 <;> omega


theorem exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h1 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := Real.quadratic_le_exp_of_nonneg ht
  have h2 : (0 : ℝ) < 1 + t + t ^ 2 / 2 := by positivity
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-t), Real.exp_pos t, sq_nonneg t, sq_nonneg (t ^ 2)]

theorem sq_eq_two_mul_choose_add (k : ℕ) : k ^ 2 = 2 * k.choose 2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
      ring_nf
      ring_nf at ih
      omega

variable {n : ℕ}

theorem sum_exp_le (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
        Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) *
        Real.exp (-(lam / (n + 1)) + lam ^ 2 / ((n + 1) * (n + 2))
          + lam ^ 2 / (2 * N * (n + 1))) := by
  set A := Finset.finsuppAntidiag (Finset.univ : Finset ι) N with hA
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  -- the three moments
  have hC : (#A : ℕ) = (N + n).choose n := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 0
  have h1 : ∑ f ∈ A, (f i₀) = (N + n).choose (n + 1) := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 1
  have h2 : ∑ f ∈ A, (f i₀).choose 2 = (N + n).choose (n + 2) :=
    sum_choose_apply_finsuppAntidiag hn hcard i₀ N 2
  -- the two binomial relations, in ℝ
  have e1 : ((N + n).choose (n + 1) : ℝ) * ((n : ℝ) + 1)
      = ((N + n).choose n : ℝ) * N := by
    have := Nat.choose_succ_right_eq (N + n) n
    have h : N + n - n = N := by omega
    rw [h] at this
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) this
  have e2 : ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
      = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by
    have := Nat.choose_succ_right_eq (N + n) (n + 1)
    have h : N + n - (n + 1) = N - 1 := by omega
    rw [h] at this
    have hc : (((N - 1 : ℕ)) : ℝ) = (N : ℝ) - 1 := by
      have : (1 : ℕ) ≤ N := hN
      push_cast [Nat.cast_sub this]
      ring
    calc ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
        = (((N + n).choose (n + 1 + 1) * (n + 1 + 1) : ℕ) : ℝ) := by push_cast; ring
      _ = (((N + n).choose (n + 1) * (N - 1) : ℕ) : ℝ) := by rw [this]
      _ = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by push_cast [hc]; ring
  set C : ℝ := ((N + n).choose n : ℝ) with hCdef
  set S1 : ℝ := ((N + n).choose (n + 1) : ℝ) with hS1def
  set S2 : ℝ := ((N + n).choose (n + 2) : ℝ) with hS2def
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hcardC : (#A : ℝ) = C := by rw [hCdef, hC]
  -- the sum of the quadratic majorants
  have hsum : ∑ f ∈ A, (1 - lam * (f i₀ : ℝ) / N + (lam * (f i₀ : ℝ) / N) ^ 2 / 2)
      = C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1) := by
    have hs1 : ∑ f ∈ A, ((f i₀ : ℕ) : ℝ) = S1 := by
      rw [← Nat.cast_sum, h1]
    have hs2 : ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 = 2 * S2 + S1 := by
      have : ∑ f ∈ A, (f i₀) ^ 2 = 2 * ((N + n).choose (n + 2)) + (N + n).choose (n + 1) := by
        rw [Finset.sum_congr rfl fun f _ ↦ sq_eq_two_mul_choose_add (f i₀),
          Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
      calc ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 = ((∑ f ∈ A, (f i₀) ^ 2 : ℕ) : ℝ) := by push_cast; ring
        _ = 2 * S2 + S1 := by rw [this]; push_cast; ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcardC]
    rw [show ∑ f ∈ A, lam * (f i₀ : ℝ) / N = lam / N * ∑ f ∈ A, ((f i₀ : ℕ) : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring, hs1]
    have hq : ∑ f ∈ A, (lam * (f i₀ : ℝ) / N) ^ 2 / 2
        = lam ^ 2 / (2 * N ^ 2) * ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      field_simp
    rw [hq, hs2]
  -- the algebra
  have hS1eq : S1 = C * N / ((n : ℝ) + 1) := by
    rw [eq_div_iff (ne_of_gt hn1)]; exact e1
  have h3 : S2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) = C * N * ((N : ℝ) - 1) := by
    rw [hS1eq] at e2
    field_simp at e2 ⊢
    linarith
  have key : C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1)
      ≤ C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
        + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))) := by
    rw [← sub_nonneg, hS1eq]
    have expand : C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1))))
        - (C - lam / N * (C * N / ((n : ℝ) + 1))
          + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + C * N / ((n : ℝ) + 1)))
        = lam ^ 2 * (C * N ^ 2 - S2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)))
            / (N ^ 2 * (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
      field_simp
      ring
    rw [expand, h3]
    have : C * (N : ℝ) ^ 2 - C * N * ((N : ℝ) - 1) = C * N := by ring
    rw [this]
    positivity
  calc ∑ f ∈ A, Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ ∑ f ∈ A, (1 - lam * (f i₀ : ℝ) / N + (lam * (f i₀ : ℝ) / N) ^ 2 / 2) :=
        Finset.sum_le_sum fun f _ ↦ exp_neg_le_quadratic (by positivity)
    _ = C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1) := hsum
    _ ≤ C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))) := key
    _ ≤ C * Real.exp (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1))) := by
        gcongr
        linarith [Real.add_one_le_exp (-(lam / ((n : ℝ) + 1))
          + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))]
    _ = _ := by rw [hcardC]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem card_le_of_subset_deviation (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {θ lam : ℝ} (hlam : 0 ≤ lam)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h ≤ θ) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (lam * θ - Fintype.card κ * (lam / ((n : ℝ) + 1))
          + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
          + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹) := by
  set A : κ → Finset (ι →₀ ℕ) :=
    fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h) with hAdef
  set P := Fintype.piFinset A with hPdef
  set g : (κ → ι →₀ ℕ) → ℝ := fun J ↦ Real.exp (lam * (θ - ∑ h, (J h i₀ : ℝ) / d h)) with hgdef
  have hsplit : ∀ J : κ → ι →₀ ℕ,
      g J = Real.exp (lam * θ) * ∏ h, Real.exp (-(lam * (J h i₀ : ℝ) / d h)) := by
    intro J
    rw [← Real.exp_sum, ← Real.exp_add]
    change Real.exp (lam * (θ - ∑ h, (J h i₀ : ℝ) / d h)) = _
    congr 1
    have hneg : ∑ x, -(lam * (J x i₀ : ℝ) / d x) = -(lam * ∑ h, (J h i₀ : ℝ) / d h) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hneg]
    ring
  have step1 : (#E : ℝ) ≤ ∑ J ∈ P, g J := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hE
      (fun J _ _ ↦ (Real.exp_pos _).le))
    have hcast : (#E : ℝ) = ∑ _J ∈ E, (1 : ℝ) := by simp
    rw [hcast]
    exact Finset.sum_le_sum fun J hJ ↦ Real.one_le_exp (mul_nonneg hlam (by linarith [hEθ J hJ]))
  have step2 : ∑ J ∈ P, g J
      = Real.exp (lam * θ) * ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h)) := by
    rw [Finset.prod_univ_sum A (fun h j ↦ Real.exp (-(lam * (j i₀ : ℝ) / d h))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ hsplit J
  have step3 : ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h))
      ≤ ∏ h : κ, ((#(A h) : ℝ) * Real.exp (-(lam / ((n : ℝ) + 1))
          + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * (d h) * ((n : ℝ) + 1)))) := by
    refine Finset.prod_le_prod (fun h _ ↦ Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le)
      (fun h _ ↦ ?_)
    exact sum_exp_le hn hcard i₀ (hd h) hlam
  have hinv : ∀ h : κ, lam ^ 2 / (2 * (d h : ℝ) * ((n : ℝ) + 1))
      = lam ^ 2 / (2 * ((n : ℝ) + 1)) * ((d h : ℝ))⁻¹ := by
    intro h
    rw [show (2 * (d h : ℝ) * ((n : ℝ) + 1)) = 2 * ((n : ℝ) + 1) * (d h : ℝ) from by ring,
      ← div_div, div_eq_mul_inv]
  have hexp : ∑ _h : κ, (-(lam / ((n : ℝ) + 1))
        + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      + ∑ h : κ, lam ^ 2 / (2 * (d h) * ((n : ℝ) + 1))
      = -(Fintype.card κ * (lam / ((n : ℝ) + 1)))
        + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
        + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_congr rfl
      (fun h _ ↦ hinv h), ← Finset.mul_sum]
    ring
  have step4 : ∏ h : κ, ((#(A h) : ℝ) * Real.exp (-(lam / ((n : ℝ) + 1))
        + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) + lam ^ 2 / (2 * (d h) * ((n : ℝ) + 1))))
      = (#P : ℝ) * Real.exp (-(Fintype.card κ * (lam / ((n : ℝ) + 1)))
        + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
        + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, hPdef, Fintype.card_piFinset]
    push_cast
    rw [← hexp, Finset.sum_add_distrib]
  calc (#E : ℝ) ≤ ∑ J ∈ P, g J := step1
    _ = Real.exp (lam * θ) * ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h)) := step2
    _ ≤ Real.exp (lam * θ) * ∏ h : κ, ((#(A h) : ℝ) * Real.exp (-(lam / ((n : ℝ) + 1))
          + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * (d h) * ((n : ℝ) + 1)))) := by
        exact mul_le_mul_of_nonneg_left step3 (Real.exp_pos _).le
    _ = Real.exp (lam * θ) * ((#P : ℝ) * Real.exp (-(Fintype.card κ * (lam / ((n : ℝ) + 1)))
          + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
          + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹)) := by rw [step4]
    _ = (#P : ℝ) * Real.exp (lam * θ - Fintype.card κ * (lam / ((n : ℝ) + 1))
          + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
          + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹) := by
        rw [← mul_assoc, mul_comm (Real.exp (lam * θ)) ((#P : ℝ)), mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem card_le_of_subset_eta (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (-(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
          + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
            * ∑ h, ((d h : ℝ))⁻¹) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hθ : (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2)
        * (Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η)
      - Fintype.card κ * ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) + 1))
      + Fintype.card κ * ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2
          / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      = -(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4) := by
    field_simp
    ring
  refine (card_le_of_subset_deviation hn hcard i₀ d hd
    (show (0:ℝ) ≤ η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 by positivity) E hE hEθ).trans_eq ?_
  rw [hθ]

end Finset

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/SubspaceAuxiliary.lean
section




section

open Finset Height AdmissibleAbsValues Real

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ρ : Type*} [Finite ι] [Finite ρ]


theorem hasFiniteMulSupport_iSup {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hsub : Function.mulSupport (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i))
      ⊆ ⋃ i ∈ {i : ι | x i ≠ 0},
        (fun v : nonarchAbsVal (K := K) ↦ v.val (x i)) ⁻¹' {y | y ≠ 1} := by
    intro v hv
    by_contra hc
    refine hv ?_
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists] at hc
    have hall : ∀ i, v.val (x i) ≤ 1 := by
      intro i
      rcases eq_or_ne (x i) 0 with h | h
      · rw [h, map_zero]; exact zero_le_one
      · exact le_of_eq (not_not.mp (fun hne ↦ hc i h hne))
    have h1 : v.val (x i₀) = 1 := not_not.mp (fun hne ↦ hc i₀ hi₀ hne)
    refine le_antisymm (Real.iSup_le hall zero_le_one) ?_
    rw [← h1]
    exact Finite.le_ciSup_of_le i₀ le_rfl
  exact Set.Finite.subset
    (Set.Finite.biUnion (Set.toFinite _) fun i hi ↦ AdmissibleAbsValues.hasFiniteMulSupport hi)
    hsub


theorem mulHeight_le_pow_mul_mul_pow {τ : Type*} [Finite τ] {x : ι → K} {z : τ → K} {y : ρ → K}
    {C : ℝ} {D : ℕ} (hC : 1 ≤ C) (hz : z ≠ 0) (hy : y ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ i, v (x i)) ≤ C * ((⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ i, v (x i)) ≤ (⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D) :
    mulHeight x ≤ C ^ totalWeight K * (mulHeight z * mulHeight y ^ D) := by
  have hCtw : (1 : ℝ) ≤ C ^ totalWeight K := one_le_pow₀ hC
  have hyD : (1 : ℝ) ≤ mulHeight y ^ D := one_le_pow₀ (one_le_mulHeight y)
  have hz1 : (1 : ℝ) ≤ mulHeight z := one_le_mulHeight z
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
    calc (1 : ℝ) = 1 * (1 * 1) := by ring
      _ ≤ C ^ totalWeight K * (mulHeight z * mulHeight y ^ D) := by gcongr
  rw [mulHeight_eq hx, mulHeight_eq hy, mulHeight_eq hz, mul_pow]
  set az : Multiset ℝ := archAbsVal.map fun v : AbsoluteValue K ℝ ↦ ⨆ t, v (z t) with hazdef
  set ay : Multiset ℝ := archAbsVal.map fun v : AbsoluteValue K ℝ ↦ ⨆ r, v (y r) with haydef
  have hnnz : (0 : ℝ) ≤ az.prod := by
    refine Multiset.prod_nonneg fun a ha ↦ ?_
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hnny : (0 : ℝ) ≤ ay.prod := by
    refine Multiset.prod_nonneg fun a ha ↦ ?_
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  have harch' : (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
      ≤ C ^ totalWeight K * (az.prod * ay.prod ^ D) := by
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        ≤ (archAbsVal.map fun v : AbsoluteValue K ℝ ↦
            C * ((⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _) harch
      _ = (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod
            * (archAbsVal.map fun v : AbsoluteValue K ℝ ↦
                (⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D).prod := Multiset.prod_map_mul
      _ = C ^ totalWeight K * (az.prod * (archAbsVal.map fun v : AbsoluteValue K ℝ ↦
                (⨆ r, v (y r)) ^ D).prod) := by
          rw [Multiset.map_const', Multiset.prod_replicate, Multiset.prod_map_mul, hazdef]
          rfl
      _ = C ^ totalWeight K * (az.prod * ay.prod ^ D) := by
          rw [haydef, ← Multiset.prod_map_pow]
  have hnon' : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)
      ≤ (∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t))
        * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r)) ^ D := by
    have hfy : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ ⨆ r, v.val (y r)) := hasFiniteMulSupport_iSup hy
    have hfz : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ ⨆ t, v.val (z t)) := hasFiniteMulSupport_iSup hz
    have hfx : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)) := hasFiniteMulSupport_iSup hx
    have hfyD : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ (⨆ r, v.val (y r)) ^ D) :=
      Set.Finite.subset hfy fun v hv ↦ by
        simp only [Function.mem_mulSupport] at hv ⊢
        exact fun hc ↦ hv (by rw [hc, one_pow])
    have hfzy : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ (⨆ t, v.val (z t)) * (⨆ r, v.val (y r)) ^ D) :=
      Set.Finite.subset (Set.Finite.union hfz hfyD) (Function.mulSupport_mul _ _)
    rw [finprod_pow hfy D, ← finprod_mul_distrib hfz hfyD]
    exact finprod_le_finprod hfx (fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _)
      hfzy fun v ↦ hnon v.val v.prop
  have hnn1 : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _
  have hnnfz : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _
  have hnnfy : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _
  calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)
      ≤ (C ^ totalWeight K * (az.prod * ay.prod ^ D))
          * ((∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t))
            * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r)) ^ D) := by
        refine mul_le_mul harch' hnon' hnn1 ?_
        have : (0 : ℝ) ≤ C ^ totalWeight K := by positivity
        positivity
    _ = C ^ totalWeight K * ((az.prod * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t))
          * (ay.prod ^ D * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r)) ^ D)) := by ring


theorem mulHeight_le_pow_mul_pow {x : ι → K} {y : ρ → K} {C : ℝ} {D : ℕ}
    (hC : 1 ≤ C) (hy : y ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ i, v (x i)) ≤ C * (⨆ r, v (y r)) ^ D)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), (⨆ i, v (x i)) ≤ (⨆ r, v (y r)) ^ D) :
    mulHeight x ≤ C ^ totalWeight K * mulHeight y ^ D := by
  have hone : ∀ v : AbsoluteValue K ℝ, (⨆ _ : Unit, v ((1 : Unit → K) ())) = 1 := by
    intro v
    rw [ciSup_unique]
    simp
  have hz : (1 : Unit → K) ≠ 0 := by
    intro hc
    exact one_ne_zero (congrFun hc ())
  have := mulHeight_le_pow_mul_mul_pow (x := x) (z := (1 : Unit → K)) (y := y) hC hz hy
    (fun v hv ↦ by rw [hone v, one_mul]; exact harch v hv)
    (fun v hv ↦ by rw [hone v, one_mul]; exact hnon v hv)
  rwa [mulHeight_one, one_mul] at this

end Height

namespace MvPolynomial

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in

theorem card_support_blockSubst_X_le (A : Matrix ι ι K) (h : κ) (j : ι) :
    #(blockSubst A (X ((h, j) : κ × ι))).support ≤ Fintype.card ι := by
  classical
  have hsub : (blockSubst A (X ((h, j) : κ × ι))).support
      ⊆ Finset.univ.image fun l : ι ↦ Finsupp.single ((h, l) : κ × ι) 1 := by
    rw [blockSubst_X]
    refine (MvPolynomial.support_sum).trans (Finset.biUnion_subset.mpr fun l _ ↦ ?_)
    rw [C_mul_X_eq_monomial]
    refine (MvPolynomial.support_monomial_subset).trans ?_
    simp only [Finset.singleton_subset_iff, Finset.mem_image]
    exact ⟨l, Finset.mem_univ l, rfl⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (le_of_eq Finset.card_univ))

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem coeff_blockSubst_X_apply (A : Matrix ι ι K) (h : κ) (j : ι) (m : κ × ι →₀ ℕ) :
    (blockSubst A (X ((h, j) : κ × ι))).coeff m
      = ∑ l, A j l * ((X ((h, l) : κ × ι) : MvPolynomial (κ × ι) K)).coeff m := by
  rw [blockSubst_X, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [coeff_C_mul]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in

theorem iSup_coeff_blockSubst_X_le (v : AbsoluteValue K ℝ) (A : Matrix ι ι K) (h : κ) (j : ι) :
    (⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X ((h, j) : κ × ι))).coeff m))
      ≤ (⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1 := by
  classical
  have hbd : ∀ p : ι × ι, v (A p.1 p.2) ≤ (⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1 := fun p ↦
    le_sup_of_le_left
      (le_ciSup (f := fun q : ι × ι ↦ v (A q.1 q.2)) (Finite.bddAbove_range _) p)
  refine Real.iSup_le (fun m ↦ ?_) (le_sup_of_le_right zero_le_one)
  rw [coeff_blockSubst_X_apply]
  by_cases hm : ∃ l : ι, m = Finsupp.single ((h, l) : κ × ι) 1
  · obtain ⟨l₀, rfl⟩ := hm
    rw [Finset.sum_eq_single l₀]
    · simp only [coeff_X, ↓reduceIte, mul_one]
      exact hbd (j, l₀)
    · intro l _ hl
      have hne : Finsupp.single ((h, l) : κ × ι) 1 ≠ Finsupp.single ((h, l₀) : κ × ι) 1 := by
        intro hc
        exact hl (Prod.ext_iff.mp
          (Finsupp.single_left_injective (b := (1 : ℕ)) one_ne_zero hc)).2
      rw [coeff_X, if_neg hne, mul_zero]
    · intro hl; exact absurd (Finset.mem_univ l₀) hl
  · rw [Finset.sum_eq_zero, map_zero]
    · exact le_sup_of_le_right zero_le_one
    · intro l _
      have hne : Finsupp.single ((h, l) : κ × ι) 1 ≠ m := fun hc ↦ hm ⟨l, hc.symm⟩
      rw [coeff_X, if_neg hne, mul_zero]

omit [DecidableEq ι] [DecidableEq κ] in

theorem iSup_coeff_blockSubst_monomial_le_of (v : AbsoluteValue K ℝ) (A : Matrix ι ι K)
    {c : ℝ} (hc : 1 ≤ c)
    (hmul : ∀ (p : MvPolynomial (κ × ι) K) (t : κ × ι),
      (⨆ m : κ × ι →₀ ℕ, v ((p * blockSubst A (X t)).coeff m))
        ≤ c * ((⨆ m : κ × ι →₀ ℕ, v (p.coeff m))
            * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X t)).coeff m))) :
    ∀ (N : ℕ) (ν : κ × ι →₀ ℕ), ∑ t, ν t = N →
      (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
        ≤ (c * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ N := by
  have hB : (1 : ℝ) ≤ (⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1 := le_sup_right
  intro N
  induction N with
  | zero =>
      intro ν hν
      have hν0 : ν = 0 := by
        ext t
        have := Finset.sum_eq_zero_iff.mp hν t (Finset.mem_univ t)
        simpa using this
      subst hν0
      rw [show (monomial (0 : κ × ι →₀ ℕ) (1 : K)) = 1 by simp, map_one, iSup_coeff_one, pow_zero]
  | succ N ih =>
      intro ν hν
      have hν0 : ν ≠ 0 := by
        rintro rfl
        simp at hν
      obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hν0
      obtain ⟨h₀, j₀⟩ := t
      set ν' : κ × ι →₀ ℕ := ν - Finsupp.single ((h₀, j₀) : κ × ι) 1 with hν'def
      have hνs : 1 ≤ ν (h₀, j₀) := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ht)
      have hνeq : ν' + Finsupp.single ((h₀, j₀) : κ × ι) 1 = ν := by
        ext u
        rcases eq_or_ne u ((h₀, j₀) : κ × ι) with rfl | hu
        · simp only [hν'def, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [hν'def, Ne.symm hu]
      have hsingle : ∑ u : κ × ι, (Finsupp.single ((h₀, j₀) : κ × ι) 1) u = 1 := by
        rw [Finset.sum_eq_single ((h₀, j₀) : κ × ι)]
        · simp
        · intro u _ hu
          simp [Ne.symm hu]
        · intro hu; exact absurd (Finset.mem_univ ((h₀, j₀) : κ × ι)) hu
      have hν'sum : ∑ u, ν' u = N := by
        have := congrArg (fun f : κ × ι →₀ ℕ ↦ ∑ u, f u) hνeq
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, hsingle] at this
        omega
      have hfac : blockSubst A (monomial ν (1 : K))
          = blockSubst A (monomial ν' (1 : K)) * blockSubst A (X ((h₀, j₀) : κ × ι)) := by
        rw [← map_mul, ← hνeq, monomial_add_single, pow_one]
      have hX := iSup_coeff_blockSubst_X_le v A h₀ j₀
      have hnnX : (0 : ℝ) ≤ ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X ((h₀, j₀) : κ × ι))).coeff m) :=
        Real.iSup_nonneg fun _ ↦ v.nonneg _
      calc (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
          ≤ c * ((⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν' (1 : K))).coeff m))
              * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X ((h₀, j₀) : κ × ι))).coeff m)) := by
            rw [hfac]; exact hmul _ _
        _ ≤ c * ((c * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ N
              * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) := by
            gcongr
            exact ih ν' hν'sum
        _ = (c * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ (N + 1) := by ring



omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem blockSubst_eq_sum (M : Matrix ι ι K) (R : MvPolynomial (κ × ι) K) :
    blockSubst M R
      = ∑ ν ∈ R.support, C (R.coeff ν) * blockSubst M (monomial ν (1 : K)) := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have h1 : blockSubst M (monomial ν (R.coeff ν))
      = blockSubst M (C (R.coeff ν) * monomial ν (1 : K)) := by
    rw [C_mul_monomial, mul_one]
  rw [h1, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem iSup_coeff_C_mul_le (v : AbsoluteValue K ℝ) (a : K) (Q : MvPolynomial (κ × ι) K) :
    (⨆ m : κ × ι →₀ ℕ, v ((C a * Q).coeff m)) ≤ v a * ⨆ m : κ × ι →₀ ℕ, v (Q.coeff m) := by
  refine Real.iSup_le (fun m ↦ ?_)
    (mul_nonneg (v.nonneg a) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  rw [coeff_C_mul, map_mul]
  exact mul_le_mul_of_nonneg_left
    (le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff Q) v) m) (v.nonneg a)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in

theorem iSup_coeff_mul_blockSubst_X_le (v : AbsoluteValue K ℝ) (A : Matrix ι ι K)
    (p : MvPolynomial (κ × ι) K) (t : κ × ι) :
    (⨆ m : κ × ι →₀ ℕ, v ((p * blockSubst A (X t)).coeff m))
      ≤ (Fintype.card ι : ℝ) * ((⨆ m : κ × ι →₀ ℕ, v (p.coeff m))
          * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X t)).coeff m)) := by
  obtain ⟨h, j⟩ := t
  refine (iSup_coeff_mul_le_card_support v p _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  exact_mod_cast (min_le_right _ _).trans (card_support_blockSubst_X_le A h j)

omit [DecidableEq ι] [DecidableEq κ] in

theorem iSup_coeff_blockSubst_monomial_le [Nonempty ι] (v : AbsoluteValue K ℝ)
    (A : Matrix ι ι K) {ν : κ × ι →₀ ℕ} {D : ℕ} (hν : ∑ t, ν t = D) :
    (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
      ≤ ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ D := by
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact iSup_coeff_blockSubst_monomial_le_of v A hcard
    (iSup_coeff_mul_blockSubst_X_le (κ := κ) v A) D ν hν

omit [DecidableEq ι] [DecidableEq κ] in

theorem iSup_coeff_blockSubst_monomial_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (A : Matrix ι ι K) {ν : κ × ι →₀ ℕ} {D : ℕ} (hν : ∑ t, ν t = D) :
    (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
      ≤ ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1) ^ D := by
  have h := iSup_coeff_blockSubst_monomial_le_of v A le_rfl
    (fun p t ↦ by rw [one_mul, MvPolynomial.iSup_coeff_mul hv]) D ν hν
  rwa [one_mul] at h

omit [DecidableEq ι] [DecidableEq κ] in

theorem iSup_coeff_blockSubst_le [Nonempty ι] (v : AbsoluteValue K ℝ) (M : Matrix ι ι K)
    {R : MvPolynomial (κ × ι) K} {D : ℕ} (hR : ∀ ν ∈ R.support, ∑ t, ν t ≤ D) :
    (⨆ m : κ × ι →₀ ℕ, v ((blockSubst M R).coeff m))
      ≤ (#R.support : ℝ) * ((⨆ m : κ × ι →₀ ℕ, v (R.coeff m))
        * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ D) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_sup_right
  have hB : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) := by
    nlinarith
  have hmul := iSup_coeff_mul_blockSubst_X_le (κ := κ) v M
  have hmono : ∀ ν ∈ R.support,
      (⨆ m : κ × ι →₀ ℕ, v ((C (R.coeff ν) * blockSubst M (monomial ν (1 : K))).coeff m))
        ≤ (⨆ m : κ × ι →₀ ℕ, v (R.coeff m))
          * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ D := by
    intro ν hν
    refine (iSup_coeff_C_mul_le v _ _).trans ?_
    refine mul_le_mul (le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff R) v) ν) ?_
      (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    exact (iSup_coeff_blockSubst_monomial_le_of v M hcard hmul (∑ t, ν t) ν rfl).trans
      (pow_le_pow_right₀ hB (hR ν hν))
  rw [blockSubst_eq_sum]
  exact iSup_coeff_sum_le R.support _
    (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (pow_nonneg (by linarith) D)) hmono

omit [DecidableEq ι] [DecidableEq κ] in

theorem iSup_coeff_blockSubst_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (M : Matrix ι ι K)
    {R : MvPolynomial (κ × ι) K} {D : ℕ} (hR : ∀ ν ∈ R.support, ∑ t, ν t ≤ D) :
    (⨆ m : κ × ι →₀ ℕ, v ((blockSubst M R).coeff m))
      ≤ (⨆ m : κ × ι →₀ ℕ, v (R.coeff m)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ D := by
  have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_sup_right
  have hmul : ∀ (p : MvPolynomial (κ × ι) K) (t : κ × ι),
      (⨆ m : κ × ι →₀ ℕ, v ((p * blockSubst M (X t)).coeff m))
        ≤ 1 * ((⨆ m : κ × ι →₀ ℕ, v (p.coeff m))
            * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst M (X t)).coeff m)) := by
    intro p t
    rw [one_mul, MvPolynomial.iSup_coeff_mul hv]
  have hmono : ∀ ν ∈ R.support,
      (⨆ m : κ × ι →₀ ℕ, v ((C (R.coeff ν) * blockSubst M (monomial ν (1 : K))).coeff m))
        ≤ (⨆ m : κ × ι →₀ ℕ, v (R.coeff m)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ D := by
    intro ν hν
    refine (iSup_coeff_C_mul_le v _ _).trans ?_
    refine mul_le_mul (le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff R) v) ν) ?_
      (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    have hmon := iSup_coeff_blockSubst_monomial_le_of v M le_rfl hmul (∑ t, ν t) ν rfl
    rw [one_mul] at hmon
    exact hmon.trans (pow_le_pow_right₀ hB1 (hR ν hν))
  rw [blockSubst_eq_sum]
  exact iSup_coeff_sum_le_of_isNonarchimedean hv R.support _
    (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (pow_nonneg (by linarith) D)) hmono



section Heights

variable [AdmissibleAbsValues K] {ρ : Type*} [Finite ρ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in

theorem mulHeight_le_pow_mul_mul_pow {σ : Type*} {P Q : MvPolynomial σ K} {y : ρ → K}
    {C : ℝ} {D : ℕ} (hC : 1 ≤ C) (hQ : Q ≠ 0) (hy : y ≠ 0)
    (harch : ∀ w ∈ archAbsVal (K := K), (⨆ m : σ →₀ ℕ, w (P.coeff m))
      ≤ C * ((⨆ m : σ →₀ ℕ, w (Q.coeff m)) * (⨆ r, w (y r)) ^ D))
    (hnon : ∀ w ∈ nonarchAbsVal (K := K), (⨆ m : σ →₀ ℕ, w (P.coeff m))
      ≤ (⨆ m : σ →₀ ℕ, w (Q.coeff m)) * (⨆ r, w (y r)) ^ D) :
    P.mulHeight ≤ C ^ Height.totalWeight K * (Q.mulHeight * Height.mulHeight y ^ D) := by
  have hPeq : P.mulHeight
      = Height.mulHeight fun i : P.support ↦ P.coeff (i : σ →₀ ℕ) :=
    Finsupp.mulHeight_eq_mulHeight_subtype (AddMonoidAlgebra.coeff P) (le_of_eq rfl)
  have hQeq : Q.mulHeight
      = Height.mulHeight fun i : Q.support ↦ Q.coeff (i : σ →₀ ℕ) :=
    Finsupp.mulHeight_eq_mulHeight_subtype (AddMonoidAlgebra.coeff Q) (le_of_eq rfl)
  have hQ0 : (fun i : Q.support ↦ Q.coeff (i : σ →₀ ℕ)) ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hQ
    exact Function.ne_iff.mpr ⟨⟨m, hm⟩, MvPolynomial.mem_support_iff.mp hm⟩
  have hPs : ∀ w : AbsoluteValue K ℝ, (⨆ m : σ →₀ ℕ, w (P.coeff m))
      = ⨆ i : P.support, w (P.coeff (i : σ →₀ ℕ)) :=
    fun w ↦ Finsupp.iSup_apply_eq_iSup_support (AddMonoidAlgebra.coeff P) w
  have hQs : ∀ w : AbsoluteValue K ℝ, (⨆ m : σ →₀ ℕ, w (Q.coeff m))
      = ⨆ i : Q.support, w (Q.coeff (i : σ →₀ ℕ)) :=
    fun w ↦ Finsupp.iSup_apply_eq_iSup_support (AddMonoidAlgebra.coeff Q) w
  rw [hPeq, hQeq]
  refine Height.mulHeight_le_pow_mul_mul_pow hC hQ0 hy (fun w hw ↦ ?_) fun w hw ↦ ?_
  · rw [← hPs w, ← hQs w]
    exact harch w hw
  · rw [← hPs w, ← hQs w]
    exact hnon w hw



omit [DecidableEq ι] [DecidableEq κ] in

theorem mulHeight_blockSubst_hasseDeriv_le [Nonempty ι] (M : Matrix ι ι K) (I : κ × ι →₀ ℕ)
    {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ w : AbsoluteValue K ℝ, (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 ≤ ⨆ r, w (y r))
    {P : MvPolynomial (κ × ι) K} {D : ℕ} (hP0 : P ≠ 0)
    (hP : ∀ ν ∈ P.support, ∑ t, ν t ≤ D) :
    (blockSubst M (hasseDeriv I P)).mulHeight
      ≤ ((#P.support : ℝ) * 2 ^ D * (Fintype.card ι : ℝ) ^ D) ^ Height.totalWeight K
        * (P.mulHeight * Height.mulHeight y ^ D) := by
  have hmaps : ∀ ν ∈ (hasseDeriv I P).support, ν + I ∈ P.support := by
    intro ν hν
    rw [MvPolynomial.mem_support_iff] at hν ⊢
    intro hc
    rw [hasseDeriv_coeff, hc, mul_zero] at hν
    exact hν rfl
  have hsupp : #(hasseDeriv I P).support ≤ #P.support :=
    Finset.card_le_card_of_injOn (· + I)
      (fun ν hν ↦ Finset.mem_coe.mpr (hmaps ν (Finset.mem_coe.mp hν)))
      fun a _ b _ h ↦ add_right_cancel h
  have hdeg : ∀ ν ∈ (hasseDeriv I P).support, ∑ t, ν t ≤ D := by
    intro ν hν
    have h := hP _ (hmaps ν hν)
    have hle : ∑ t, ν t ≤ ∑ t, (ν + I) t :=
      Finset.sum_le_sum fun t _ ↦ by simp
    omega
  have htot : P.totalDegree ≤ D := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [show (m.sum fun _ k ↦ k) = ∑ t, m t from Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact hP m hm
  have hc1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcD : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ D := one_le_pow₀ hc1
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ one_le_two
  have hs1 : (1 : ℝ) ≤ (#P.support : ℝ) := by
    have h : 0 < #P.support := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hP0 (MvPolynomial.support_eq_empty.mp hc))
    exact_mod_cast h
  have hsuppR : (#(hasseDeriv I P).support : ℝ) ≤ (#P.support : ℝ) := by exact_mod_cast hsupp
  have hA : (1 : ℝ) ≤ (#P.support : ℝ) * 2 ^ D := by nlinarith
  have hC : (1 : ℝ) ≤ (#P.support : ℝ) * 2 ^ D * (Fintype.card ι : ℝ) ^ D := by nlinarith
  refine mulHeight_le_pow_mul_mul_pow hC hP0 hy (fun w _ ↦ ?_) fun w hw ↦ ?_
  · have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 := le_sup_right
    have hPn : (0 : ℝ) ≤ ⨆ m : κ × ι →₀ ℕ, w (P.coeff m) := Real.iSup_nonneg fun _ ↦ w.nonneg _
    have hQ : (⨆ m : κ × ι →₀ ℕ, w ((hasseDeriv I P).coeff m))
        ≤ (2 : ℝ) ^ D * ⨆ m : κ × ι →₀ ℕ, w (P.coeff m) :=
      (iSup_coeff_hasseDeriv_le w I P).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two htot) hPn)
    have hpow : ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1)) ^ D
        ≤ (Fintype.card ι : ℝ) ^ D * (⨆ r, w (y r)) ^ D := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hMy w) D) (by positivity)
    calc (⨆ m : κ × ι →₀ ℕ, w ((blockSubst M (hasseDeriv I P)).coeff m))
        ≤ (#(hasseDeriv I P).support : ℝ)
            * ((⨆ m : κ × ι →₀ ℕ, w ((hasseDeriv I P).coeff m))
              * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1)) ^ D) :=
          iSup_coeff_blockSubst_le w M hdeg
      _ ≤ (#P.support : ℝ) * (((2 : ℝ) ^ D * ⨆ m : κ × ι →₀ ℕ, w (P.coeff m))
            * ((Fintype.card ι : ℝ) ^ D * (⨆ r, w (y r)) ^ D)) :=
          mul_le_mul hsuppR (mul_le_mul hQ hpow
              (pow_nonneg (mul_nonneg (by linarith) (by linarith)) D)
              (mul_nonneg (by positivity) hPn))
            (mul_nonneg (Real.iSup_nonneg fun _ ↦ w.nonneg _)
              (pow_nonneg (mul_nonneg (by linarith) (by linarith)) D)) (by linarith)
      _ = (#P.support : ℝ) * 2 ^ D * (Fintype.card ι : ℝ) ^ D
            * ((⨆ m : κ × ι →₀ ℕ, w (P.coeff m)) * (⨆ r, w (y r)) ^ D) := by ring
  · have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 := le_sup_right
    have hPn : (0 : ℝ) ≤ ⨆ m : κ × ι →₀ ℕ, w (P.coeff m) := Real.iSup_nonneg fun _ ↦ w.nonneg _
    have hnv := isNonarchimedean w hw
    refine (iSup_coeff_blockSubst_le_of_isNonarchimedean hnv M hdeg).trans ?_
    exact mul_le_mul (iSup_coeff_hasseDeriv_le_of_isNonarchimedean hnv I P)
      (pow_le_pow_left₀ (by linarith) (hMy w) D) (pow_nonneg (by linarith) D) hPn

omit [DecidableEq ι] [DecidableEq κ] in

theorem logHeight_blockSubst_hasseDeriv_le [Nonempty ι] (M : Matrix ι ι K) (I : κ × ι →₀ ℕ)
    {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ w : AbsoluteValue K ℝ, (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 ≤ ⨆ r, w (y r))
    {P : MvPolynomial (κ × ι) K} {D : ℕ} (hP0 : P ≠ 0)
    (hP : ∀ ν ∈ P.support, ∑ t, ν t ≤ D) :
    (blockSubst M (hasseDeriv I P)).logHeight
      ≤ (Height.totalWeight K : ℝ) * (Real.log (#P.support)
          + (D : ℝ) * Real.log 2 + (D : ℝ) * Real.log (Fintype.card ι))
        + P.logHeight + (D : ℝ) * Real.log (Height.mulHeight y) := by
  have hsp0 : (0 : ℝ) < (#P.support : ℝ) := by
    have h : 0 < #P.support := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      fun hc ↦ hP0 (MvPolynomial.support_eq_empty.mp hc))
    exact_mod_cast h
  have hcι0 : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hHy0 : (0 : ℝ) < Height.mulHeight y :=
    lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight y)
  have hPh0 : (0 : ℝ) < P.mulHeight := MvPolynomial.mulHeight_pos P
  rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.logHeight_eq_log_mulHeight]
  refine le_trans (Real.log_le_log (MvPolynomial.mulHeight_pos _)
    (mulHeight_blockSubst_hasseDeriv_le M I hy hMy hP0 hP)) (le_of_eq ?_)
  rw [Real.log_mul (ne_of_gt (pow_pos (mul_pos (mul_pos hsp0 (by positivity))
        (pow_pos hcι0 D)) _)) (ne_of_gt (mul_pos hPh0 (pow_pos hHy0 D))),
    Real.log_pow,
    Real.log_mul (ne_of_gt (mul_pos hsp0 (by positivity))) (ne_of_gt (pow_pos hcι0 D)),
    Real.log_mul (ne_of_gt hsp0) (by positivity),
    Real.log_pow, Real.log_pow,
    Real.log_mul (ne_of_gt hPh0) (ne_of_gt (pow_pos hHy0 D)), Real.log_pow]
  ring

omit [DecidableEq ι] [DecidableEq κ] in

theorem mulHeight_matrix_blockSubst_monomial_le [Nonempty ι] {α β : Type*} [Finite α] [Finite β]
    (Mat : α → Matrix ι ι K) (N : α → (κ × ι →₀ ℕ)) (c : β → (κ × ι →₀ ℕ)) {D : ℕ}
    (hc : ∀ b, ∑ t, c b t = D) {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ (a : α) (w : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, w (Mat a p.1 p.2)) ⊔ 1 ≤ ⨆ r, w (y r)) :
    Height.mulHeight (fun q : α × β ↦
        (blockSubst (Mat q.1) (monomial (c q.2) (1 : K))).coeff (N q.1))
      ≤ ((Fintype.card ι : ℝ) ^ D) ^ Height.totalWeight K * Height.mulHeight y ^ D := by
  have hc1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcD : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ D := one_le_pow₀ hc1
  have hentry : ∀ (w : AbsoluteValue K ℝ) (q : α × β),
      w ((blockSubst (Mat q.1) (monomial (c q.2) (1 : K))).coeff (N q.1))
        ≤ ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, w (Mat q.1 p.1 p.2)) ⊔ 1)) ^ D := by
    intro w q
    exact (le_ciSup (Finsupp.bddAbove_range_apply
      (AddMonoidAlgebra.coeff (blockSubst (Mat q.1) (monomial (c q.2) (1 : K)))) w) (N q.1)).trans
        (iSup_coeff_blockSubst_monomial_le w (Mat q.1) (hc q.2))
  refine Height.mulHeight_le_pow_mul_pow hcD hy (fun w _ ↦ ?_) fun w hw ↦ ?_
  · refine Real.iSup_le (fun q ↦ (hentry w q).trans ?_)
      (mul_nonneg (by positivity) (pow_nonneg (Real.iSup_nonneg fun _ ↦ w.nonneg _) D))
    have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (Mat q.1 p.1 p.2)) ⊔ 1 := le_sup_right
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hMy q.1 w) D) (by positivity)
  · refine Real.iSup_le (fun q ↦ ?_) (pow_nonneg (Real.iSup_nonneg fun _ ↦ w.nonneg _) D)
    have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (Mat q.1 p.1 p.2)) ⊔ 1 := le_sup_right
    refine le_trans ((le_ciSup (Finsupp.bddAbove_range_apply
      (AddMonoidAlgebra.coeff (blockSubst (Mat q.1) (monomial (c q.2) (1 : K)))) w) (N q.1)).trans
        (iSup_coeff_blockSubst_monomial_le_of_isNonarchimedean (isNonarchimedean w hw)
          (Mat q.1) (hc q.2))) ?_
    exact pow_le_pow_left₀ (by linarith) (hMy q.1 w) D

end Heights



section Dictionary

variable [AdmissibleAbsValues K] {d : κ → ℕ}


theorem mulHeight_eq_mulHeight_coeff_multiMons {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) :
    P.mulHeight
      = Height.mulHeight fun ν : (multiMons (ι := ι) d) ↦ P.coeff (ν : κ × ι →₀ ℕ) :=
  Finsupp.mulHeight_eq_mulHeight_subtype (AddMonoidAlgebra.coeff P) fun _ hν ↦
    mem_multiMons.mpr fun h ↦ hP (Finsupp.mem_support_iff.mp hν) h

omit [AdmissibleAbsValues K] in

theorem log_card_multiMons_le (d : κ → ℕ) :
    Real.log (#(multiMons (ι := ι) d)) ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := by
  have hprod : Real.log (∏ t : κ × ι, ((d t.1 : ℝ) + 1))
      ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := by
    rw [Real.log_prod (fun t _ ↦ by positivity)]
    have hterm : ∀ t : κ × ι, Real.log ((d t.1 : ℝ) + 1) ≤ (d t.1 : ℝ) := fun t ↦ by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (d t.1 : ℝ) + 1 by positivity)
      linarith
    refine (Finset.sum_le_sum fun t _ ↦ hterm t).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [Finset.sum_const, Finset.card_univ]
  have hcast : ((∏ t : κ × ι, (d t.1 + 1) : ℕ) : ℝ) = ∏ t : κ × ι, ((d t.1 : ℝ) + 1) := by
    push_cast
    rfl
  rcases Nat.eq_zero_or_pos (#(multiMons (ι := ι) d)) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    refine le_trans ?_ hprod
    rw [← hcast]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
  · refine le_trans (Real.log_le_log (by exact_mod_cast hpos) ?_) hprod
    rw [← hcast]
    exact_mod_cast card_multiMons_le d

end Dictionary

section Absolute

variable [NumberField K] {d : κ → ℕ}


theorem absMulHeight_coeff_multiMons {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) :
    NumberField.absMulHeight (fun ν : (multiMons (ι := ι) d) ↦ P.coeff (ν : κ × ι →₀ ℕ))
      = P.mulHeight ^ ((Module.finrank ℚ K : ℝ))⁻¹ := by
  rw [NumberField.absMulHeight_eq, mulHeight_eq_mulHeight_coeff_multiMons hP]

end Absolute



section Siegel

variable [NumberField K] {ρ : Type*} [Finite ρ] {d : κ → ℕ}


theorem exists_ne_zero_isMultiHomogeneous_coeff_blockSubst_eq_zero [Nonempty ι]
    {Row : Type*} [Fintype Row] (Mat : Row → Matrix ι ι K) (Nrow : Row → (κ × ι →₀ ℕ))
    {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ (r : Row) (w : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, w (Mat r p.1 p.2)) ⊔ 1 ≤ ⨆ s, w (y s))
    (hrow : 2 * (Fintype.card Row : ℝ) ≤ #(multiMons (ι := ι) d)) :
    ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous d P ∧
      (∀ r : Row, (blockSubst (Mat r) P).coeff (Nrow r) = 0) ∧
      P.logHeight ≤ 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
            + Height.totalWeight K * Real.log (Fintype.card ι)
            + Real.log (Height.mulHeight y)) * ∑ h, (d h : ℝ) := by
  classical
  let _ : LinearOrder (multiMons (ι := ι) d) := linearOrderOfSTO WellOrderingRel
  set D : ℕ := ∑ h, d h with hDdef
  set MM : ℕ := Fintype.card (multiMons (ι := ι) d) with hMMdef
  have hMMcard : MM = #(multiMons (ι := ι) d) := Fintype.card_coe _
  have hMMpos : 0 < MM := by
    rw [hMMcard]
    exact Finset.card_pos.mpr (multiMons_nonempty d)
  have hcols : ∀ b : (multiMons (ι := ι) d), ∑ t, (b : κ × ι →₀ ℕ) t = D := by
    intro b
    rw [hDdef, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun h _ ↦ mem_multiMons.mp b.2 h
  obtain ⟨Nr, e⟩ : Σ' Nr : ℕ, Fin Nr ≃ Row := ⟨_, (Fintype.equivFin _).symm⟩
  have hNr : Nr = Fintype.card Row := by simpa using Fintype.card_congr e
  set Acond : Matrix (Fin Nr) (multiMons (ι := ι) d) K :=
    (fun i c ↦ (blockSubst (Mat (e i)) (monomial (c : κ × ι →₀ ℕ) (1 : K))).coeff (Nrow (e i)))
    with hAcond
  have hrankNr : Acond.rank ≤ Nr := by simpa using Acond.rank_le_card_height
  have hrankR : (Acond.rank : ℝ) ≤ (Fintype.card Row : ℝ) := by
    rw [← hNr]; exact_mod_cast hrankNr
  have hMM0 : (0 : ℝ) < (MM : ℝ) := by exact_mod_cast hMMpos
  have hMM2 : 2 * (Acond.rank : ℝ) ≤ (MM : ℝ) := by
    rw [hMMcard]; linarith
  have hfeas : Acond.rank < Fintype.card (multiMons (ι := ι) d) := by
    have h : (Acond.rank : ℝ) < (MM : ℝ) := by linarith
    exact_mod_cast h
  obtain ⟨x, hx0, hxker, -, hxle⟩ :=
    NumberField.exists_ne_zero_mem_ker_absMulHeight_le Acond hfeas
  set P : MvPolynomial (κ × ι) K := ofMulti d x with hPdef
  have hPmulti : IsMultiHomogeneous d P := isMultiHomogeneous_ofMulti x
  refine ⟨P, fun hc ↦ hx0 ((ofMulti_eq_zero_iff x).mp hc), hPmulti, fun r ↦ ?_, ?_⟩
  · have hsum : ∑ c : (multiMons (ι := ι) d), Acond (e.symm r) c * x c = 0 := by
      rw [← Matrix.mulVec_apply_eq_sum, hxker]
      rfl
    rw [hPdef, coeff_blockSubst_ofMulti, ← hsum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hAcond]
    simp only [Equiv.apply_symm_apply]
    ring
  · -- the height bound
    set dK : ℝ := (Module.finrank ℚ K : ℝ) with hdKdef
    have hdK0 : (0 : ℝ) < dK := by
      rw [hdKdef]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hdisc1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
      have h : (1 : ℤ) ≤ |NumberField.discr K| :=
        Int.one_le_abs (NumberField.discr_ne_zero (K := K))
      calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
        _ ≤ ((|NumberField.discr K| : ℤ) : ℝ) := by exact_mod_cast h
        _ = |(NumberField.discr K : ℝ)| := by push_cast; rfl
    have hdisc0 : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by linarith
    have hcι1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hHy1 : (1 : ℝ) ≤ Height.mulHeight y := Height.one_le_mulHeight y
    have hHA1 : (1 : ℝ) ≤ Acond.mulHeight := Height.one_le_mulHeight _
    -- the height of the condition matrix
    have hAle : Acond.mulHeight
        ≤ ((Fintype.card ι : ℝ) ^ D) ^ Height.totalWeight K * Height.mulHeight y ^ D := by
      have heq : Acond.mulHeight
          = Height.mulHeight (fun q : Fin Nr × (multiMons (ι := ι) d) ↦
              (blockSubst (Mat (e q.1)) (monomial (q.2 : κ × ι →₀ ℕ) (1 : K))).coeff
                (Nrow (e q.1))) := rfl
      rw [heq]
      exact mulHeight_matrix_blockSubst_monomial_le (β := (multiMons (ι := ι) d))
        (fun i ↦ Mat (e i)) (fun i ↦ Nrow (e i))
        (fun c ↦ (c : κ × ι →₀ ℕ)) hcols hy fun i w ↦ hMy (e i) w
    have hlogA : Real.log Acond.mulHeight
        ≤ Height.totalWeight K * ((D : ℝ) * Real.log (Fintype.card ι))
          + (D : ℝ) * Real.log (Height.mulHeight y) := by
      refine (Real.log_le_log (by linarith) hAle).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow]
    -- Siegel's bound
    have hxeq : (fun ν : (multiMons (ι := ι) d) ↦ P.coeff (ν : κ × ι →₀ ℕ)) = x :=
      _root_.funext fun ν ↦ coeff_ofMulti x ν
    have habs : NumberField.absMulHeight x = P.mulHeight ^ (dK)⁻¹ := by
      rw [← hxeq, hdKdef]
      exact absMulHeight_coeff_multiMons hPmulti
    have hB1 : (1 : ℝ) ≤ Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹ := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (MM : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hMMpos)
      have h2 : (1 : ℝ) ≤ Acond.mulHeight ^ (dK)⁻¹ := by
        have h := Real.rpow_le_rpow_of_exponent_le hHA1
          (show (0 : ℝ) ≤ (dK)⁻¹ by positivity)
        rwa [Real.rpow_zero] at h
      nlinarith
    have hexp : (Acond.rank : ℝ) / ((MM : ℝ) - Acond.rank) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hpow : (Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹)
          ^ ((Acond.rank : ℝ) / ((MM : ℝ) - Acond.rank))
        ≤ Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹ := by
      have h := Real.rpow_le_rpow_of_exponent_le hB1 hexp
      rwa [Real.rpow_one] at h
    have hfinal : P.mulHeight ^ (dK)⁻¹
        ≤ |(NumberField.discr K : ℝ)| ^ (2 * dK : ℝ)⁻¹
          * (Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹) := by
      rw [← habs]
      refine hxle.trans ?_
      rw [hMMdef]
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (abs_nonneg _) _)
    -- take logarithms
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (MvPolynomial.mulHeight_pos P) _) hfinal
    rw [Real.log_rpow (MvPolynomial.mulHeight_pos P),
      Real.log_mul (Real.rpow_pos_of_pos hdisc0 _).ne' (by positivity),
      Real.log_rpow hdisc0, Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (le_of_lt hMM0), Real.log_rpow (by linarith)] at hlog
    have hlogMM : Real.log (MM : ℝ) ≤ (Fintype.card ι : ℝ) * (D : ℝ) := by
      have h : Real.log ((#(multiMons (ι := ι) d) : ℕ) : ℝ)
          ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := log_card_multiMons_le d
      rw [hMMcard, hDdef]
      push_cast
      exact h
    have hDsum : (D : ℝ) = ∑ h, (d h : ℝ) := by rw [hDdef]; push_cast; ring
    rw [MvPolynomial.logHeight_eq_log_mulHeight, ← hDsum]
    have hlogMM0 : (0 : ℝ) ≤ Real.log (MM : ℝ) := Real.log_nonneg (by exact_mod_cast hMMpos)
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hdK0)
    rw [← mul_assoc, mul_inv_cancel₀ hdK0.ne', one_mul] at hmul
    have hexpand : dK * ((2 * dK : ℝ)⁻¹ * Real.log |(NumberField.discr K : ℝ)|
          + (Real.log (MM : ℝ) / 2 + (dK)⁻¹ * Real.log Acond.mulHeight))
        = 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
          + (dK / 2 * Real.log (MM : ℝ) + Real.log Acond.mulHeight) := by
      field_simp
    rw [hexpand] at hmul
    have h1 : dK / 2 * Real.log (MM : ℝ) ≤ dK / 2 * ((Fintype.card ι : ℝ) * (D : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogMM (by positivity)
    nlinarith [hmul, hlogA, h1]

end Siegel



section Counting


theorem card_le_of_subset_multiMons {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    (i₀ : ι) {d : κ → ℕ} (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ × ι →₀ ℕ)) (hE : E ⊆ multiMons d)
    (hEθ : ∀ N ∈ E, ∑ h, (N (h, i₀) : ℝ) / (d h : ℝ)
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ) ≤ #(multiMons (ι := ι) d) *
      Real.exp (-(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
        + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
          * ∑ h, ((d h : ℝ))⁻¹) := by
  have hval : ∀ (J : κ → ι →₀ ℕ) (h : κ),
      (blockSplit.symm J : κ × ι →₀ ℕ) (h, i₀) = J h i₀ := by
    intro J h
    rw [← blockSplit_apply, Equiv.apply_symm_apply]
  rw [show #E = #(E.map (blockSplit (κ := κ) (ι := ι)).toEmbedding) from (Finset.card_map _).symm,
    card_multiMons]
  refine Finset.card_le_of_subset_eta hn hcard i₀ d hd hη _ (fun J hJ ↦ ?_) fun J hJ ↦ ?_
  · rw [Finset.mem_map_equiv] at hJ
    have h := mem_multiMons_iff_blockSplit_mem.mp (hE hJ)
    rwa [Equiv.apply_symm_apply] at h
  · rw [Finset.mem_map_equiv] at hJ
    have h := hEθ _ hJ
    rwa [Finset.sum_congr rfl fun t _ ↦ by rw [hval J t]] at h

omit [DecidableEq κ] in

theorem exists_forall_sum_inv_le {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 < θ) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ d : κ → ℕ, (∀ h, D₀ ≤ d h) → c * ∑ h, ((d h : ℝ))⁻¹ ≤ θ := by
  refine ⟨⌈c * Fintype.card κ / θ⌉₊ + 1, Nat.le_add_left 1 _, fun d hd ↦ ?_⟩
  have hD₀0 : (0 : ℝ) < ((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos _
  have hinv : ∑ h, ((d h : ℝ))⁻¹
      ≤ (Fintype.card κ : ℝ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ := by
    calc ∑ h, ((d h : ℝ))⁻¹
        ≤ ∑ _h : κ, (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ :=
          Finset.sum_le_sum fun h _ ↦ inv_anti₀ hD₀0 (by exact_mod_cast hd h)
      _ = (Fintype.card κ : ℝ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hceil : c * Fintype.card κ / θ ≤ ((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (c * Fintype.card κ / θ)]
  rw [div_le_iff₀ hθ] at hceil
  calc c * ∑ h, ((d h : ℝ))⁻¹
      ≤ c * ((Fintype.card κ : ℝ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hinv hc
    _ = (c * Fintype.card κ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ := by ring
    _ ≤ θ := by
        rw [mul_inv_le_iff₀ hD₀0]
        linarith

end Counting























end MvPolynomial

end
end

section

open Finset Height AdmissibleAbsValues Real

section

namespace MvPolynomial
end MvPolynomial

open MvPolynomial

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

section Milestone

variable [NumberField K]

omit [DecidableEq κ] in
/-- **Layer 5.2 — the multihomogeneous auxiliary polynomial** (Bombieri–Gubler, Lemma 7.5.15).
For every multidegree `d` with all entries large enough there is a nonzero multihomogeneous
polynomial `P` of multidegree `d` of logarithmic height at most `C₂ ∑ h, d h`, such that every
Hasse derivative of `P` read in any of the coordinate systems `A v` again has logarithmic height
at most `C₃ ∑ h, d h`, and such that the coefficient of the monomial `J` in that derivative
vanishes whenever the order `I` is small and one of the exponents of `J` is far from its mean
`∑ h, d h / (n + 1)`. -/
theorem solution
    [Nonempty ι] [Nonempty κ] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {S : Type*} [Fintype S] [Nonempty S] (A : S → Matrix ι ι K) (hA : ∀ v, IsUnit (A v).det)
    {η : ℝ} (hη : 0 < η)
    (hm : 4 * Real.log (2 * ((n : ℝ) + 1) * Fintype.card S)
      < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ) :
    ∃ C₂ C₃ : ℝ, ∃ D₀ : ℕ, ∀ d : κ → ℕ, (∀ h, D₀ ≤ d h) →
      ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous d P ∧
        P.logHeight ≤ C₂ * ∑ h, (d h : ℝ) ∧
        (∀ (v : S) (I : κ × ι →₀ ℕ),
          (blockSubst (A v)⁻¹ (hasseDeriv I P)).logHeight ≤ C₃ * ∑ h, (d h : ℝ)) ∧
        ∀ (v : S) (I J : κ × ι →₀ ℕ),
          ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η →
          (∃ i, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
                ≤ Fintype.card κ / ((n : ℝ) + 1) - 2 * Fintype.card κ * η ∨
              Fintype.card κ / ((n : ℝ) + 1) + 2 * (n : ℝ) * Fintype.card κ * η
                ≤ ∑ h, (J (h, i) : ℝ) / (d h : ℝ)) →
          (blockSubst (A v)⁻¹ (hasseDeriv I P)).coeff J = 0 := by
  classical
  -- a reference tuple collecting the entries of all the matrices `(A v)⁻¹` and `1`
  obtain ⟨y, hy0, hMy⟩ : ∃ y : (S × ι × ι) ⊕ Unit → K, y ≠ 0 ∧
      ∀ (v : S) (w : AbsoluteValue K ℝ),
        (⨆ p : ι × ι, w (((A v)⁻¹) p.1 p.2)) ⊔ 1 ≤ ⨆ s, w (y s) := by
    refine ⟨Sum.elim (fun p : S × ι × ι ↦ ((A p.1)⁻¹) p.2.1 p.2.2) (fun _ : Unit ↦ 1),
      fun hc ↦ one_ne_zero (congrFun hc (Sum.inr ())), fun v w ↦ ?_⟩
    set z : (S × ι × ι) ⊕ Unit → K :=
      Sum.elim (fun p : S × ι × ι ↦ ((A p.1)⁻¹) p.2.1 p.2.2) (fun _ : Unit ↦ 1) with hz
    have hb : ∀ s, w (z s) ≤ ⨆ s', w (z s') :=
      fun s ↦ le_ciSup (f := fun s' ↦ w (z s')) (Finite.bddAbove_range _) s
    have hone : w (z (Sum.inr ())) = 1 := by rw [hz]; simp
    have hval : ∀ p : ι × ι, w (z (Sum.inl (v, p))) = w (((A v)⁻¹) p.1 p.2) := by
      intro p
      rw [hz]
      simp
    have h1 : (1 : ℝ) ≤ ⨆ s', w (z s') := by
      rw [← hone]
      exact hb (Sum.inr ())
    refine sup_le (Real.iSup_le (fun p ↦ ?_) (by linarith)) h1
    rw [← hval p]
    exact hb (Sum.inl (v, p))
  have hcι1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hHy1 : (1 : ℝ) ≤ Height.mulHeight y := Height.one_le_mulHeight y
  have hdisc0 : (0 : ℝ) ≤ Real.log |(NumberField.discr K : ℝ)| := by
    refine Real.log_nonneg ?_
    have h : (1 : ℤ) ≤ |NumberField.discr K| :=
      Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
      _ ≤ ((|NumberField.discr K| : ℤ) : ℝ) := by exact_mod_cast h
      _ = |(NumberField.discr K : ℝ)| := by push_cast; rfl
  -- the degree threshold
  obtain ⟨D₀, hD₀1, hD₀⟩ := exists_forall_sum_inv_le (κ := κ)
    (c := (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1)))
    (θ := ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4
      - Real.log (2 * ((n : ℝ) + 1) * Fintype.card S))
    (by positivity) (by linarith)
  refine ⟨2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
      + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
          + Height.totalWeight K * Real.log (Fintype.card ι)
          + Real.log (Height.mulHeight y)),
    Height.totalWeight K * ((Fintype.card ι : ℝ) + Real.log 2 + Real.log (Fintype.card ι))
      + (2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
            + Height.totalWeight K * Real.log (Fintype.card ι)
            + Real.log (Height.mulHeight y)))
      + Real.log (Height.mulHeight y), D₀, fun d hd ↦ ?_⟩
  have hd1 : ∀ h, 1 ≤ d h := fun h ↦ le_trans hD₀1 (hd h)
  have hdpos : ∀ h, (0 : ℝ) < (d h : ℝ) := fun h ↦ by exact_mod_cast hd1 h
  have hDcast : ((∑ h, d h : ℕ) : ℝ) = ∑ h, (d h : ℝ) := by push_cast; ring
  have hD1 : (1 : ℝ) ≤ ∑ h, (d h : ℝ) := by
    obtain ⟨h₀⟩ := ‹Nonempty κ›
    calc (1 : ℝ) ≤ (d h₀ : ℝ) := by exact_mod_cast hd1 h₀
      _ ≤ ∑ h, (d h : ℝ) := Finset.single_le_sum (fun h _ ↦ (hdpos h).le) (Finset.mem_univ h₀)
  -- the monomials that must be omitted, one set for each coordinate
  obtain ⟨Bad, hBad⟩ : ∃ Bad : ι → Finset (κ × ι →₀ ℕ), ∀ (i₀ : ι) (N : κ × ι →₀ ℕ),
      N ∈ Bad i₀ ↔ (N ∈ multiMons d ∧ ∑ h, (N (h, i₀) : ℝ) / (d h : ℝ)
        ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :=
    ⟨fun i₀ ↦ {N ∈ multiMons d | ∑ h, (N (h, i₀) : ℝ) / (d h : ℝ)
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η}, fun i₀ N ↦ Finset.mem_filter⟩
  have hcS0 : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcιn : (Fintype.card ι : ℝ) = (n : ℝ) + 1 := by rw [hcard]; push_cast; ring
  have hbad : ∀ i₀ : ι, (#(Bad i₀) : ℝ)
      ≤ #(multiMons (ι := ι) d) * (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹ := by
    intro i₀
    refine (card_le_of_subset_multiMons hn hcard i₀ hd1 hη.le _
      (fun N hN ↦ ((hBad i₀ N).mp hN).1) (fun N hN ↦ ((hBad i₀ N).mp hN).2)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hexp : -(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
        + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
          * ∑ h, ((d h : ℝ))⁻¹
        ≤ -Real.log (2 * ((n : ℝ) + 1) * Fintype.card S) := by
      linarith [hD₀ d hd]
    calc Real.exp (-(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
            + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
              * ∑ h, ((d h : ℝ))⁻¹)
        ≤ Real.exp (-Real.log (2 * ((n : ℝ) + 1) * Fintype.card S)) := Real.exp_le_exp.mpr hexp
      _ = (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
  -- there are at most half as many conditions as monomials
  have hcount : 2 * (Fintype.card (Σ p : S × ι, ↥(Bad p.2)) : ℝ)
      ≤ #(multiMons (ι := ι) d) := by
    have hcardsig : (Fintype.card (Σ p : S × ι, ↥(Bad p.2)) : ℝ)
        = ∑ p : S × ι, (#(Bad p.2) : ℝ) := by
      rw [Fintype.card_sigma]
      push_cast
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Fintype.card_coe]
    have hle : ∑ p : S × ι, (#(Bad p.2) : ℝ)
        ≤ (Fintype.card S : ℝ) * ((n : ℝ) + 1)
          * (#(multiMons (ι := ι) d) * (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹) := by
      calc ∑ p : S × ι, (#(Bad p.2) : ℝ)
          ≤ ∑ _p : S × ι,
              (#(multiMons (ι := ι) d) : ℝ) * (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹ :=
            Finset.sum_le_sum fun p _ ↦ hbad p.2
        _ = (Fintype.card S : ℝ) * ((n : ℝ) + 1)
              * (#(multiMons (ι := ι) d) * (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, ← hcιn]
            push_cast
            ring
    rw [hcardsig]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have heq : 2 * ((Fintype.card S : ℝ) * ((n : ℝ) + 1)
        * (#(multiMons (ι := ι) d) * (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹))
        = (#(multiMons (ι := ι) d) : ℝ) := by field_simp
    linarith [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)]
  -- Siegel's lemma
  obtain ⟨P, hP0, hPmulti, hPcond, hPht⟩ :=
    exists_ne_zero_isMultiHomogeneous_coeff_blockSubst_eq_zero (d := d)
      (Row := Σ p : S × ι, ↥(Bad p.2))
      (fun r ↦ (A r.1.1)⁻¹) (fun r ↦ (r.2 : κ × ι →₀ ℕ)) hy0 (fun r w ↦ hMy r.1.1 w) hcount
  have hPsub : P.support ⊆ multiMons d := fun ν hν ↦
    mem_multiMons.mpr fun h ↦ hPmulti (MvPolynomial.mem_support_iff.mp hν) h
  have hPsupp : ∀ ν ∈ P.support, ∑ t, ν t ≤ ∑ h, d h := fun ν hν ↦
    le_of_eq (hPmulti.sum_eq (MvPolynomial.mem_support_iff.mp hν))
  have hsp0 : (0 : ℝ) < (#P.support : ℝ) := by
    have h : 0 < #P.support := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      fun hc ↦ hP0 (MvPolynomial.support_eq_empty.mp hc))
    exact_mod_cast h
  have hlogsp : Real.log (#P.support : ℝ) ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := by
    have hcardle : ((#P.support : ℕ) : ℝ) ≤ ((#(multiMons (ι := ι) d) : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hPsub
    exact le_trans (Real.log_le_log hsp0 hcardle) (log_card_multiMons_le d)
  -- the height of `P`
  have hheight : P.logHeight ≤ (2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
      + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
          + Height.totalWeight K * Real.log (Fintype.card ι)
          + Real.log (Height.mulHeight y))) * ∑ h, (d h : ℝ) := by
    nlinarith [hPht, hdisc0, hD1]
  -- the vanishing in the low case
  have hlow : ∀ (v : S) (I J : κ × ι →₀ ℕ) (i₀ : ι),
      ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η →
      ∑ h, (J (h, i₀) : ℝ) / (d h : ℝ)
        ≤ Fintype.card κ / ((n : ℝ) + 1) - 2 * Fintype.card κ * η →
      (blockSubst (A v)⁻¹ (hasseDeriv I P)).coeff J = 0 := by
    intro v I J i₀ hI hJ
    have hQ : blockSubst (A v) (blockSubst ((A v)⁻¹) P) = P :=
      blockSubst_blockSubst (Matrix.nonsing_inv_mul _ (hA v)) P
    have hcond : ∀ I' : κ × ι →₀ ℕ, (∀ h, ∑ i, I' (h, i) = ∑ i, I (h, i)) →
        (blockSubst ((A v)⁻¹) P).coeff (J + I') = 0 := by
      intro I' hI'
      by_cases hmem : J + I' ∈ multiMons d
      · refine hPcond ⟨(v, i₀), ⟨J + I', (hBad i₀ (J + I')).mpr ⟨hmem, ?_⟩⟩⟩
        have hsplit : ∀ h : κ, ((J + I') (h, i₀) : ℝ) / (d h : ℝ)
            = (J (h, i₀) : ℝ) / (d h : ℝ) + (I' (h, i₀) : ℝ) / (d h : ℝ) := by
          intro h
          rw [Finsupp.add_apply]
          push_cast
          ring
        have hI'le : ∀ h : κ, (I' (h, i₀) : ℝ) / (d h : ℝ)
            ≤ (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) := by
          intro h
          refine div_le_div_of_nonneg_right ?_ (hdpos h).le
          have h1 : (I' (h, i₀) : ℝ) ≤ ∑ i, (I' (h, i) : ℝ) :=
            Finset.single_le_sum (f := fun i ↦ (I' (h, i) : ℝ))
              (fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀)
          have h2 : ∑ i, (I' (h, i) : ℝ) = ∑ i, (I (h, i) : ℝ) := by
            have h5 : ((∑ i, I' (h, i) : ℕ) : ℝ) = ((∑ i, I (h, i) : ℕ) : ℝ) := by
              exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℝ)) (hI' h)
            push_cast at h5
            exact h5
          linarith
        have h3 : ∑ h, (I' (h, i₀) : ℝ) / (d h : ℝ) ≤ Fintype.card κ * η :=
          le_trans (Finset.sum_le_sum fun h _ ↦ hI'le h) hI
        rw [Finset.sum_congr rfl fun h _ ↦ hsplit h, Finset.sum_add_distrib]
        linarith
      · by_contra hne
        exact hmem (mem_multiMons.mpr fun h ↦ (hPmulti.blockSubst ((A v)⁻¹)) hne h)
    have h := coeff_blockSubst_hasseDeriv_eq_zero (A := A v) (M := (A v)⁻¹)
      (Matrix.mul_nonsing_inv _ (hA v)) (∑ t, I t) I rfl (blockSubst ((A v)⁻¹) P) J hcond
    rwa [hQ] at h
  refine ⟨P, hP0, hPmulti, hheight, fun v I ↦ ?_, fun v I J hI hJ ↦ ?_⟩
  · -- the height of a substituted Hasse derivative
    have hb := logHeight_blockSubst_hasseDeriv_le ((A v)⁻¹) I hy0 (hMy v) hP0
      (D := ∑ h, d h) hPsupp
    rw [hDcast] at hb
    have htw0 : (0 : ℝ) ≤ (Height.totalWeight K : ℝ) := Nat.cast_nonneg _
    linarith [hb, hheight, mul_le_mul_of_nonneg_left hlogsp htw0]
  · -- the vanishing
    obtain ⟨i₀, hi₀ | hi₀⟩ := hJ
    · exact hlow v I J i₀ hI hi₀
    · by_contra hne
      have hHne : hasseDeriv I P ≠ 0 := by
        intro hc
        rw [hc, map_zero] at hne
        exact hne (by simp)
      obtain ⟨ν₀, hν₀⟩ := Finset.nonempty_iff_ne_empty.mpr
        (fun hc ↦ hHne (MvPolynomial.support_eq_empty.mp hc))
      have hIle : ∀ h, ∑ i, I (h, i) ≤ d h := by
        intro h
        have := hPmulti.coeff_hasseDeriv (MvPolynomial.mem_support_iff.mp hν₀) h
        omega
      have hJdeg : ∀ h, ∑ i, (J (h, i) : ℝ) = (d h : ℝ) - ∑ i, (I (h, i) : ℝ) := by
        intro h
        have h1 : ∑ i, J (h, i) = d h - ∑ i, I (h, i) :=
          (hPmulti.hasseDeriv I).blockSubst ((A v)⁻¹) hne h
        have h4 : ((∑ i, J (h, i) : ℕ) : ℝ) = ((d h - ∑ i, I (h, i) : ℕ) : ℝ) := by
          exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℝ)) h1
        rw [Nat.cast_sub (hIle h)] at h4
        push_cast at h4 ⊢
        linarith
      have hsumJ : ∑ i, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
          = (Fintype.card κ : ℝ) - ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) := by
        rw [Finset.sum_comm]
        have hterm : ∀ h : κ, ∑ i, (J (h, i) : ℝ) / (d h : ℝ)
            = 1 - (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) := by
          intro h
          rw [← Finset.sum_div, hJdeg h, sub_div, div_self (hdpos h).ne']
        rw [Finset.sum_congr rfl fun h _ ↦ hterm h, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
      have hI0 : 0 ≤ ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) :=
        Finset.sum_nonneg fun h _ ↦ div_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _)
          (hdpos h).le
      have hcarde : #(Finset.univ.erase i₀) = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
        omega
      have hne0 : (Finset.univ.erase i₀).Nonempty := by
        rw [← Finset.card_pos, hcarde]
        omega
      have hsplit : ∑ i ∈ Finset.univ.erase i₀, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
          = (∑ i, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)) - ∑ h, (J (h, i₀) : ℝ) / (d h : ℝ) := by
        rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
      have hbound : ∑ i ∈ Finset.univ.erase i₀, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
          ≤ ∑ _i ∈ Finset.univ.erase i₀,
            ((Fintype.card κ : ℝ) / ((n : ℝ) + 1) - 2 * Fintype.card κ * η) := by
        rw [Finset.sum_const, hcarde, nsmul_eq_mul, hsplit, hsumJ]
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hexp : (n : ℝ) * ((Fintype.card κ : ℝ) / ((n : ℝ) + 1) - 2 * Fintype.card κ * η)
            = (Fintype.card κ : ℝ) - (Fintype.card κ : ℝ) / ((n : ℝ) + 1)
              - 2 * (n : ℝ) * Fintype.card κ * η := by
          field_simp
          ring
        rw [hexp]
        linarith
      obtain ⟨i₁, hi₁, hle⟩ := Finset.exists_le_of_sum_le hne0 hbound
      exact hne (hlow v I J i₁ hI hle)

end Milestone

end

end
