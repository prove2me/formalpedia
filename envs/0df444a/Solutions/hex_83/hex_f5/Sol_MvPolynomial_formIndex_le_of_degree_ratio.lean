-- Prove2me | solution 1 for MvPolynomial.formIndex_le_of_degree_ratio
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T06:52:05.804786+00:00
-- url     : https://prove2.me/submissions/3c8b0c7c-d0a4-4068-aae2-377c5745dce1

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data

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


theorem mulHeight_coe_eq (x : α →₀ K) : Height.mulHeight ⇑x = x.mulHeight := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : IsEmpty ((0 : α →₀ K).support : Type _) := by
      simp only [Finsupp.support_zero]; infer_instance
    rw [Finsupp.coe_zero, Height.mulHeight_zero, Finsupp.mulHeight]
    exact (Height.mulHeight_eq_one_of_subsingleton _).symm
  have hx' : ⇑x ≠ 0 := fun h ↦ hx (DFunLike.coe_injective h)
  have hxs : (fun i : x.support ↦ x i.val) ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩
  rw [Height.mulHeight_eq hx', Finsupp.mulHeight, Height.mulHeight_eq hxs]
  congr 1
  · congr 2
    ext1 v
    exact iSup_apply_eq_iSup_support x v
  · exact finprod_congr fun v ↦ iSup_apply_eq_iSup_support x v.val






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

@[simp]
theorem mulHeight_zero : (0 : α →₀ K).mulHeight = 1 := by
  rw [← mulHeight_coe_eq, Finsupp.coe_zero, Height.mulHeight_zero]



theorem one_le_mulHeight (x : α →₀ K) : 1 ≤ x.mulHeight :=
  Height.one_le_mulHeight _

theorem mulHeight_pos (x : α →₀ K) : 0 < x.mulHeight :=
  Height.mulHeight_pos _

theorem mulHeight_ne_zero (x : α →₀ K) : x.mulHeight ≠ 0 :=
  Height.mulHeight_ne_zero _















end Finsupp

namespace Polynomial

open Height

section General

variable {K : Type*} [Field K] [AdmissibleAbsValues K]




noncomputable def mulHeight (p : K[X]) : ℝ := Finsupp.mulHeight p.toFinsupp.coeff


noncomputable def logHeight (p : K[X]) : ℝ := Real.log p.mulHeight

theorem logHeight_eq_log_mulHeight (p : K[X]) : p.logHeight = Real.log p.mulHeight := rfl


theorem mulHeight_eq_mulHeight_coeff (p : K[X]) :
    p.mulHeight = Height.mulHeight fun i : Fin (p.natDegree + 1) ↦ p.coeff i.val := by
  simpa only [Polynomial.mulHeight, Polynomial.toFinsupp_apply] using
    (Finsupp.mulHeight_eq_mulHeight_comp p.toFinsupp.coeff
      (Fin.val : Fin (p.natDegree + 1) → ℕ) Fin.val_injective fun n hn ↦
        ⟨⟨n, Nat.lt_succ_of_le (le_natDegree_of_mem_supp n hn)⟩, rfl⟩)





theorem one_le_mulHeight (p : K[X]) : 1 ≤ p.mulHeight := Finsupp.one_le_mulHeight _

theorem mulHeight_pos (p : K[X]) : 0 < p.mulHeight := Finsupp.mulHeight_pos _

theorem mulHeight_ne_zero (p : K[X]) : p.mulHeight ≠ 0 := Finsupp.mulHeight_ne_zero _













































end General











end Polynomial

namespace MvPolynomial

open Height

section General

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}







theorem logHeight_eq_log_mulHeight (p : MvPolynomial σ K) :
    p.logHeight = Real.log p.mulHeight := rfl

theorem one_le_mulHeight (p : MvPolynomial σ K) : 1 ≤ p.mulHeight := Finsupp.one_le_mulHeight _

theorem mulHeight_pos (p : MvPolynomial σ K) : 0 < p.mulHeight := Finsupp.mulHeight_pos _

theorem mulHeight_ne_zero (p : MvPolynomial σ K) : p.mulHeight ≠ 0 := Finsupp.mulHeight_ne_zero _

theorem logHeight_nonneg (p : MvPolynomial σ K) : 0 ≤ p.logHeight :=
  Real.log_nonneg p.one_le_mulHeight



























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














theorem uniqueAlgEquiv_hasseDeriv [Unique σ] (k : ℕ) (P : MvPolynomial σ R) :
    uniqueAlgEquiv R σ (hasseDeriv (Finsupp.single default k) P) =
      Polynomial.hasseDeriv k (uniqueAlgEquiv R σ P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
      rw [hasseDeriv_monomial, uniqueAlgEquiv_monomial, uniqueAlgEquiv_monomial,
        Polynomial.hasseDeriv_monomial, Finsupp.prod_single_index (by simp),
        Finsupp.tsub_apply, Finsupp.single_eq_same]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]




theorem degreeOf_hasseDeriv_le (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (j : σ) :
    (hasseDeriv μ P).degreeOf j ≤ P.degreeOf j - μ j := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have hne : P.coeff (m + μ) ≠ 0 := by
    intro h
    rw [mem_support_iff, hasseDeriv_coeff, h, mul_zero] at hm
    exact hm rfl
  have := (degreeOf_le_iff).mp (le_refl (P.degreeOf j)) (m + μ) (mem_support_iff.mpr hne)
  rw [Finsupp.add_apply] at this
  omega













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

-- Source module DiophantineApproximation/BoxMonomial.lean
section




section

open Finsupp

noncomputable section

namespace MvPolynomial



section Monomials

variable {σ : Type*} [Fintype σ] {d : σ → ℕ}


def boxMonomial (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (I j : ℕ)

@[simp]
theorem boxMonomial_apply (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) (j : σ) :
    boxMonomial d I j = (I j : ℕ) := rfl






theorem exists_boxMonomial_eq {ν : σ →₀ ℕ} (h : ∀ j, ν j ≤ d j) :
    ∃ I : ∀ j, Fin (d j + 1), boxMonomial d I = ν := by
  refine ⟨fun j ↦ ⟨ν j, Nat.lt_succ_of_le (h j)⟩, ?_⟩
  ext j
  simp


theorem mem_range_boxMonomial_of_mem_support {R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    (hP : ∀ j, P.degreeOf j ≤ d j) {ν : σ →₀ ℕ} (hν : ν ∈ P.support) :
    ν ∈ Set.range (boxMonomial d) :=
  exists_boxMonomial_eq fun j ↦ le_trans (degreeOf_le_iff.mp le_rfl ν hν) (hP j)

omit [Fintype σ] in

theorem hasseDeriv_eq_zero_of_lt {R : Type*} [CommSemiring R] {P : MvPolynomial σ R} {j : σ}
    {μ : σ →₀ ℕ} (h : P.degreeOf j < μ j) : hasseDeriv μ P = 0 := by
  classical
  rw [hasseDeriv_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmj : m j < μ j := lt_of_le_of_lt (degreeOf_le_iff.mp le_rfl m hm) h
  rw [prod_choose_eq_zero (fun hle ↦ absurd (hle j) (by omega))]
  simp

end Monomials

































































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

-- Source module DiophantineApproximation/MvHasseDerivTaylor.lean
section




section

open Nat

noncomputable section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]




theorem choose_pascal_aux {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a + b).choose b = (a - 1 + b).choose b + (a + (b - 1)).choose (b - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show a + 1 + (b + 1) = a + b + 1 + 1 by ring, Nat.choose_succ_succ,
    show a + (b + 1) = a + b + 1 by ring, show a + 1 + b = a + b + 1 by ring]
  exact add_comm _ _


theorem sub_single_apply_of_ne (n : σ →₀ ℕ) {j i : σ} (h : i ≠ j) :
    (n - (Finsupp.single j 1 : σ →₀ ℕ)) i = n i := by
  rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, Nat.sub_zero]


theorem add_sub_single_left {n μ : σ →₀ ℕ} {j : σ} (h : n j ≠ 0) :
    n + μ - (Finsupp.single j 1 : σ →₀ ℕ) = n - (Finsupp.single j 1 : σ →₀ ℕ) + μ := by
  ext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · have h1 : (Finsupp.single j 1 : σ →₀ ℕ) i = 0 := Finsupp.single_eq_of_ne hij
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, h1]
    omega


theorem add_sub_single_right {n μ : σ →₀ ℕ} {j : σ} (h : μ j ≠ 0) :
    n + μ - (Finsupp.single j 1 : σ →₀ ℕ) = n + (μ - (Finsupp.single j 1 : σ →₀ ℕ)) := by
  ext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · have h1 : (Finsupp.single j 1 : σ →₀ ℕ) i = 0 := Finsupp.single_eq_of_ne hij
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, h1]
    omega


theorem prod_choose_sub_single_left {μ n : σ →₀ ℕ} {j : σ} (hm : μ j = 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k :=
  Finsupp.prod_congr fun i hi ↦ by
    have hij : i ≠ j := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hi) hm
    rw [sub_single_apply_of_ne n hij]


theorem prod_choose_sub_single_right {μ n : σ →₀ ℕ} {j : σ} (hn : n j = 0) (hμ : μ j ≠ 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = (μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k := by
  classical
  have hjs : j ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
  have hsub : (μ - (Finsupp.single j 1 : σ →₀ ℕ)).support ⊆ μ.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [Finsupp.tsub_apply] at hi
    omega
  rw [Finsupp.prod_of_support_subset _ hsub _ (by simp),
    show (μ.prod fun i k ↦ (n i + k).choose k)
      = (n j + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) from
      (Finset.mul_prod_erase _ _ hjs).symm,
    ← Finset.mul_prod_erase _ _ hjs, Finsupp.tsub_apply, Finsupp.single_eq_same, hn]
  congr 1
  · rw [Nat.zero_add, Nat.zero_add, Nat.choose_self, Nat.choose_self]
  · exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne μ (Finset.ne_of_mem_erase hi)]


theorem prod_choose_pascal {μ n : σ →₀ ℕ} {j : σ} (hn : n j ≠ 0) (hμ : μ j ≠ 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
        + ((μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k) := by
  classical
  have hjs : j ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
  have hA : (μ.prod fun i k ↦ (n i + k).choose k)
      = (n j + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) :=
    (Finset.mul_prod_erase _ _ hjs).symm
  have hB : (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
      = (n j - 1 + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) := by
    have h0 : (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
        = ((n - (Finsupp.single j 1 : σ →₀ ℕ)) j + μ j).choose (μ j)
          * ∏ i ∈ μ.support.erase j,
              ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + μ i).choose (μ i) :=
      (Finset.mul_prod_erase _ _ hjs).symm
    rw [h0, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne n (Finset.ne_of_mem_erase hi)]
  have hsub : (μ - (Finsupp.single j 1 : σ →₀ ℕ)).support ⊆ μ.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [Finsupp.tsub_apply] at hi
    omega
  have hC : ((μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k)
      = (n j + (μ j - 1)).choose (μ j - 1)
        * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) := by
    rw [Finsupp.prod_of_support_subset _ hsub _ (by simp),
      ← Finset.mul_prod_erase _ _ hjs, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne μ (Finset.ne_of_mem_erase hi)]
  rw [hA, hB, hC, ← add_mul, choose_pascal_aux hn hμ]




theorem coeff_add_apply (p q : MvPolynomial σ R) (n : σ →₀ ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n := by simp


theorem hasseDeriv_mul_X (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (j : σ) :
    hasseDeriv μ (P * X j)
      = hasseDeriv μ P * X j
        + if μ j = 0 then 0 else hasseDeriv (μ - (Finsupp.single j 1 : σ →₀ ℕ)) P := by
  classical
  by_cases hm : μ j = 0
  · rw [if_pos hm, add_zero]
    ext n
    rw [hasseDeriv_coeff, coeff_mul_X', coeff_mul_X']
    by_cases hn : n j = 0
    · have h1 : j ∉ (n + μ).support := by
        simp [Finsupp.mem_support_iff, Finsupp.add_apply, hn, hm]
      rw [if_neg h1, if_neg (by simpa using hn), mul_zero]
    · have h1 : j ∈ (n + μ).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]; omega
      rw [if_pos h1, if_pos (by simpa using hn), hasseDeriv_coeff,
        add_sub_single_left hn, prod_choose_sub_single_left (n := n) hm]
  · rw [if_neg hm]
    ext n
    have h1 : j ∈ (n + μ).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]; omega
    rw [coeff_add_apply, hasseDeriv_coeff, coeff_mul_X', coeff_mul_X', if_pos h1]
    by_cases hn : n j = 0
    · rw [if_neg (by simpa using hn), zero_add, hasseDeriv_coeff,
        add_sub_single_right hm, prod_choose_sub_single_right hn hm]
    · rw [if_pos (by simpa using hn), hasseDeriv_coeff, hasseDeriv_coeff,
        prod_choose_pascal hn hm, Nat.cast_add, add_mul]
      congr 1
      · rw [add_sub_single_left hn]
      · rw [add_sub_single_right hm]




theorem coeff_taylor (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (aeval (fun j ↦ C (X j) + X j) P : MvPolynomial σ (MvPolynomial σ R)).coeff μ
      = hasseDeriv μ P := by
  classical
  induction P using MvPolynomial.induction_on generalizing μ with
  | C a =>
      rw [aeval_C, show algebraMap R (MvPolynomial σ (MvPolynomial σ R)) a = C (C a) from rfl,
        coeff_C, ← monomial_zero', hasseDeriv_monomial]
      by_cases h : μ = 0
      · subst h; simp
      · rw [if_neg (fun hz ↦ h hz.symm),
          prod_choose_eq_zero (m := 0) (by simpa using h),
          Nat.cast_zero, zero_mul, monomial_zero]
  | add p q hp hq => rw [map_add, coeff_add_apply, hp, hq, map_add]
  | mul_X p j hp =>
      rw [map_mul, aeval_X, mul_add, coeff_add_apply, mul_comm (aeval _ p) (C (X j)),
        coeff_C_mul, coeff_mul_X', hp, hasseDeriv_mul_X, mul_comm (X j) (hasseDeriv μ p)]
      congr 1
      by_cases h : μ j = 0
      · rw [if_neg (by simpa using h), if_pos h]
      · rw [if_pos (Finsupp.mem_support_iff.mpr h), if_neg h, hp]




theorem hasseDeriv_mul [DecidableEq σ] (μ : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    hasseDeriv μ (P * Q)
      = ∑ x ∈ Finset.antidiagonal μ, hasseDeriv x.1 P * hasseDeriv x.2 Q := by
  classical
  rw [← coeff_taylor, map_mul, coeff_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [coeff_taylor, coeff_taylor]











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

-- Source module DiophantineApproximation/WeightedOrder.lean
section




section

noncomputable section

open scoped ENNReal

namespace Finsupp


theorem weight_ne_top {σ : Type*} {w : σ → ℝ≥0∞} (hw : ∀ j, w j ≠ ⊤) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ ≠ ⊤ := by
  rw [Finsupp.weight_apply, Finsupp.sum, ← lt_top_iff_ne_top, ENNReal.sum_lt_top]
  exact fun j _ ↦ lt_top_iff_ne_top.mpr
    (by rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hw j))

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] {w : σ → ℝ≥0∞} {μ : σ →₀ ℕ} {P Q : MvPolynomial σ R}


def weightedOrder (w : σ → ℝ≥0∞) (P : MvPolynomial σ R) : ℝ≥0∞ :=
  P.support.inf (Finsupp.weight w)


theorem weightedOrder_le_of_coeff_ne_zero (h : P.coeff μ ≠ 0) :
    weightedOrder w P ≤ Finsupp.weight w μ :=
  Finset.inf_le (mem_support_iff.mpr h)


theorem le_weightedOrder {c : ℝ≥0∞} (h : ∀ μ, P.coeff μ ≠ 0 → c ≤ Finsupp.weight w μ) :
    c ≤ weightedOrder w P :=
  Finset.le_inf fun _ hμ ↦ h _ (mem_support_iff.mp hμ)


theorem exists_coeff_ne_zero_weightedOrder_eq (w : σ → ℝ≥0∞) (hP : P ≠ 0) :
    ∃ μ, P.coeff μ ≠ 0 ∧ weightedOrder w P = Finsupp.weight w μ := by
  obtain ⟨μ, hμ, h⟩ :=
    Finset.exists_mem_eq_inf P.support (support_nonempty.mpr hP) (Finsupp.weight w)
  exact ⟨μ, mem_support_iff.mp hμ, h⟩

@[simp]
theorem weightedOrder_zero : weightedOrder w (0 : MvPolynomial σ R) = ⊤ := by
  rw [weightedOrder, support_zero, Finset.inf_empty]




theorem weightedOrder_monomial {a : R} (ha : a ≠ 0) :
    weightedOrder w (monomial μ a) = Finsupp.weight w μ := by
  classical
  rw [weightedOrder, support_monomial, if_neg ha, Finset.inf_singleton]

@[simp]
theorem weightedOrder_one [Nontrivial R] : weightedOrder w (1 : MvPolynomial σ R) = 0 := by
  have h1 : (1 : MvPolynomial σ R) = monomial 0 1 := by rw [monomial_zero', C_1]
  rw [h1, weightedOrder_monomial (one_ne_zero (α := R)), map_zero]


theorem le_weightedOrder_add (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    min (weightedOrder w P) (weightedOrder w Q) ≤ weightedOrder w (P + Q) := by
  refine le_weightedOrder fun μ hμ ↦ ?_
  have hor : P.coeff μ ≠ 0 ∨ Q.coeff μ ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hμ (by simp [hc.1, hc.2])
  rcases hor with h | h
  · exact le_trans (min_le_left _ _) (weightedOrder_le_of_coeff_ne_zero h)
  · exact le_trans (min_le_right _ _) (weightedOrder_le_of_coeff_ne_zero h)


theorem le_weightedOrder_add_const {c A : ℝ≥0∞}
    (h : ∀ μ, Q.coeff μ ≠ 0 → A ≤ Finsupp.weight w μ + c) : A ≤ weightedOrder w Q + c := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [weightedOrder_zero, top_add]; exact le_top
  · obtain ⟨μ, hμ, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hQ
    rw [hval]
    exact h μ hμ


theorem add_le_weightedOrder_mul (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    weightedOrder w P + weightedOrder w Q ≤ weightedOrder w (P * Q) := by
  classical
  refine le_weightedOrder fun μ hμ ↦ ?_
  rw [coeff_mul] at hμ
  obtain ⟨⟨a, b⟩, hab, H⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [Finset.mem_antidiagonal] at hab
  calc weightedOrder w P + weightedOrder w Q
      ≤ Finsupp.weight w a + Finsupp.weight w b :=
        add_le_add (weightedOrder_le_of_coeff_ne_zero (left_ne_zero_of_mul H))
          (weightedOrder_le_of_coeff_ne_zero (right_ne_zero_of_mul H))
    _ = Finsupp.weight w μ := by rw [← map_add, hab]


theorem weightedOrder_mul [NoZeroDivisors R] (hw : ∀ j, w j ≠ ⊤) (P Q : MvPolynomial σ R) :
    weightedOrder w (P * Q) = weightedOrder w P + weightedOrder w Q := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · rw [zero_mul, weightedOrder_zero, top_add]
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [mul_zero, weightedOrder_zero, add_top]
  refine le_antisymm ?_ (add_le_weightedOrder_mul w P Q)
  obtain ⟨ν, hν, hmν⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  obtain ⟨ρ, hρ, hmρ⟩ := exists_coeff_ne_zero_weightedOrder_eq w hQ
  set m := weightedOrder w P with hm
  set n := weightedOrder w Q with hn
  have hmtop : m ≠ ⊤ := hmν ▸ Finsupp.weight_ne_top hw ν
  have hntop : n ≠ ⊤ := hmρ ▸ Finsupp.weight_ne_top hw ρ
  have hP₀ : weightedHomogeneousComponent w m P ≠ 0 := fun h ↦ hν <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) m P ν
    rw [h, if_pos hmν.symm] at h2
    simpa using h2.symm
  have hQ₀ : weightedHomogeneousComponent w n Q ≠ 0 := fun h ↦ hρ <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) n Q ρ
    rw [h, if_pos hmρ.symm] at h2
    simpa using h2.symm
  obtain ⟨μ, hμ⟩ := ne_zero_iff.mp (mul_ne_zero hP₀ hQ₀)
  have hdeg : Finsupp.weight w μ = m + n :=
    IsWeightedHomogeneous.mul (weightedHomogeneousComponent_isWeightedHomogeneous m P)
      (weightedHomogeneousComponent_isWeightedHomogeneous n Q) hμ
  have key : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ), p.1 + p.2 = μ → P.coeff p.1 ≠ 0 → Q.coeff p.2 ≠ 0 →
      Finsupp.weight w p.1 = m ∧ Finsupp.weight w p.2 = n := by
    intro p hp h1 h2
    have e1 : m ≤ Finsupp.weight w p.1 := weightedOrder_le_of_coeff_ne_zero h1
    have e2 : n ≤ Finsupp.weight w p.2 := weightedOrder_le_of_coeff_ne_zero h2
    have esum : Finsupp.weight w p.1 + Finsupp.weight w p.2 = m + n := by
      rw [← map_add, hp, hdeg]
    exact ⟨(ENNReal.add_left_inj hntop).mp (le_antisymm
        (le_trans (add_le_add le_rfl e2) (le_of_eq esum)) (add_le_add e1 le_rfl)),
      (ENNReal.add_right_inj hmtop).mp (le_antisymm
        (le_trans (add_le_add e1 le_rfl) (le_of_eq esum)) (add_le_add le_rfl e2))⟩
  have hcoeff : (P * Q).coeff μ = (weightedHomogeneousComponent w m P *
      weightedHomogeneousComponent w n Q).coeff μ := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases h1 : P.coeff p.1 = 0
    · rw [h1]; simp
    by_cases h2 : Q.coeff p.2 = 0
    · rw [h2]; simp
    obtain ⟨e1, e2⟩ := key p hp h1 h2
    rw [if_pos e1, if_pos e2]
  calc weightedOrder w (P * Q)
      ≤ Finsupp.weight w μ := weightedOrder_le_of_coeff_ne_zero (hcoeff ▸ hμ)
    _ = m + n := hdeg






theorem weightedOrder_const_mul {c : ℝ≥0∞} (hc : c ≠ 0) (w : σ → ℝ≥0∞) (P : MvPolynomial σ R) :
    weightedOrder (fun j ↦ c * w j) P = c * weightedOrder w P := by
  have hweight : ∀ μ : σ →₀ ℕ,
      Finsupp.weight (fun j ↦ c * w j) μ = c * Finsupp.weight w μ := by
    intro μ
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
  rcases eq_or_ne P 0 with rfl | hP
  · rw [weightedOrder_zero, weightedOrder_zero, ENNReal.mul_top hc]
  obtain ⟨μ, hμ, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  refine le_antisymm ?_ (le_weightedOrder fun ν hν ↦ ?_)
  · rw [hval, ← hweight μ]
    exact weightedOrder_le_of_coeff_ne_zero hμ
  · rw [hweight ν]
    gcongr
    exact weightedOrder_le_of_coeff_ne_zero hν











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

-- Source module DiophantineApproximation/PolynomialIndex.lean
section




section

noncomputable section

open scoped ENNReal

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]




def taylorAt (α : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun j ↦ X j + C (α j)

@[simp]
theorem taylorAt_X (α : σ → R) (j : σ) : taylorAt α (X j) = X j + C (α j) :=
  aeval_X _ _

theorem taylorAt_C (α : σ → R) (a : R) : taylorAt α (C a) = C a :=
  aeval_C _ _


theorem taylorAt_comp (α β : σ → R) : (taylorAt α).comp (taylorAt β) = taylorAt (α + β) := by
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [AlgHom.comp_apply, taylorAt_X, map_add, taylorAt_X, taylorAt_C, taylorAt_X, add_assoc,
    ← C_add]
  rfl

theorem taylorAt_taylorAt (α β : σ → R) (P : MvPolynomial σ R) :
    taylorAt α (taylorAt β P) = taylorAt (α + β) P :=
  AlgHom.congr_fun (taylorAt_comp α β) P

@[simp]
theorem taylorAt_zero (P : MvPolynomial σ R) : taylorAt (0 : σ → R) P = P := by
  have h : taylorAt (0 : σ → R) = AlgHom.id R (MvPolynomial σ R) :=
    MvPolynomial.algHom_ext fun j ↦ by simp
  rw [h, AlgHom.id_apply]


theorem taylorAt_eq_zero_iff {α : σ → R} {P : MvPolynomial σ R} :
    taylorAt α P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h2 := congrArg (taylorAt (-α)) h
  rwa [map_zero, taylorAt_taylorAt, neg_add_cancel, taylorAt_zero] at h2


theorem map_eval_aeval (α : σ → R) (P : MvPolynomial σ R) :
    map (eval α) (aeval (fun j ↦ C (X j) + X j) P : MvPolynomial σ (MvPolynomial σ R))
      = taylorAt α P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      rw [aeval_C, show algebraMap R (MvPolynomial σ (MvPolynomial σ R)) a = C (C a) from rfl,
        map_C, eval_C, taylorAt_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
      simp only [map_mul, aeval_X, taylorAt_X, map_add, map_C, eval_X, map_X, hp]
      ring


theorem coeff_taylorAt (α : σ → R) (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (taylorAt α P).coeff μ = eval α (hasseDeriv μ P) := by
  rw [← map_eval_aeval, coeff_map, coeff_taylor]





variable (d : σ → ℝ)


def index (d : σ → ℝ) (α : σ → R) (P : MvPolynomial σ R) : ℝ≥0∞ :=
  ⨅ (μ : σ →₀ ℕ) (_ : eval α (hasseDeriv μ P) ≠ 0), ENNReal.ofReal (μ.sum fun j k ↦ k / d j)


theorem index_le {α : σ → R} {P : MvPolynomial σ R} {μ : σ →₀ ℕ}
    (h : eval α (hasseDeriv μ P) ≠ 0) :
    index d α P ≤ ENNReal.ofReal (μ.sum fun j k ↦ k / d j) :=
  iInf_le_of_le μ (iInf_le _ h)


theorem le_index {α : σ → R} {P : MvPolynomial σ R} {c : ℝ≥0∞}
    (h : ∀ μ : σ →₀ ℕ, eval α (hasseDeriv μ P) ≠ 0 →
      c ≤ ENNReal.ofReal (μ.sum fun j k ↦ k / d j)) : c ≤ index d α P :=
  le_iInf fun μ ↦ le_iInf fun hμ ↦ h μ hμ

@[simp]
theorem index_zero (α : σ → R) : index d α (0 : MvPolynomial σ R) = ⊤ := by
  simp [index]

end MvPolynomial

namespace Finsupp


theorem weight_ofReal_inv {σ : Type*} (d : σ → ℝ) (hd : ∀ j, 0 ≤ d j) (μ : σ →₀ ℕ) :
    Finsupp.weight (fun j ↦ ENNReal.ofReal (d j)⁻¹) μ
      = ENNReal.ofReal (μ.sum fun j k ↦ k / d j) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (hd j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] (d : σ → ℝ)


theorem index_eq_weightedOrder (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R) :
    index d α P = weightedOrder (fun j ↦ ENNReal.ofReal (d j)⁻¹) (taylorAt α P) := by
  refine le_antisymm (le_weightedOrder fun μ hμ ↦ ?_) (le_index d fun μ hμ ↦ ?_)
  · rw [Finsupp.weight_ofReal_inv d hd]
    exact index_le d (by rwa [coeff_taylorAt] at hμ)
  · rw [← Finsupp.weight_ofReal_inv d hd]
    exact weightedOrder_le_of_coeff_ne_zero (by rwa [coeff_taylorAt])




theorem le_index_add (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P Q : MvPolynomial σ R) :
    min (index d α P) (index d α Q) ≤ index d α (P + Q) := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, index_eq_weightedOrder d hd,
    map_add]
  exact le_weightedOrder_add _ _ _


theorem index_mul [NoZeroDivisors R] (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P Q : MvPolynomial σ R) :
    index d α (P * Q) = index d α P + index d α Q := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, index_eq_weightedOrder d hd,
    map_mul, weightedOrder_mul fun _ ↦ ENNReal.ofReal_ne_top]




theorem index_le_hasseDeriv_add (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R)
    (μ : σ →₀ ℕ) :
    index d α P
      ≤ index d α (hasseDeriv μ P) + ENNReal.ofReal (μ.sum fun j k ↦ k / d j) := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, ← Finsupp.weight_ofReal_inv d hd]
  refine le_weightedOrder_add_const fun ν hν ↦ ?_
  rw [coeff_taylorAt, hasseDeriv_comp, map_nsmul] at hν
  have hne : eval α (hasseDeriv (ν + μ) P) ≠ 0 := fun h ↦ hν (by rw [h, smul_zero])
  calc weightedOrder (fun j ↦ ENNReal.ofReal (d j)⁻¹) (taylorAt α P)
      ≤ Finsupp.weight (fun j ↦ ENNReal.ofReal (d j)⁻¹) (ν + μ) :=
        weightedOrder_le_of_coeff_ne_zero (by rw [coeff_taylorAt]; exact hne)
    _ = _ := map_add _ _ _






theorem index_const_mul_weights {c : ℝ} (hc : 0 < c) (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    (P : MvPolynomial σ R) :
    index (fun j ↦ c * d j) α P = ENNReal.ofReal c⁻¹ * index d α P := by
  have hcd : ∀ j, 0 ≤ c * d j := fun j ↦ mul_nonneg hc.le (hd j)
  have hw : (fun j ↦ ENNReal.ofReal (c * d j)⁻¹)
      = fun j ↦ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (d j)⁻¹ := by
    funext j
    rw [mul_inv, ENNReal.ofReal_mul (by positivity)]
  rw [index_eq_weightedOrder _ hcd, index_eq_weightedOrder d hd, hw,
    weightedOrder_const_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne' _ _]




theorem eval_eq_polynomial_eval [Unique σ] (a : R) (P : MvPolynomial σ R) :
    eval (fun _ ↦ a) P = Polynomial.eval a (uniqueAlgEquiv R σ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]


theorem index_of_unique [Unique σ] (a : R) {P : MvPolynomial σ R} (hP : P ≠ 0) :
    index (fun _ ↦ 1) (fun _ ↦ a) P
      = ((uniqueAlgEquiv R σ P).rootMultiplicity a : ℝ≥0∞) := by
  set p : Polynomial R := uniqueAlgEquiv R σ P with hpdef
  have hp0 : p ≠ 0 := fun h ↦ hP ((uniqueAlgEquiv R σ).injective (by rw [← hpdef, h, map_zero]))
  have htp : Polynomial.taylor a p ≠ 0 := fun h ↦ hp0 (Polynomial.taylor_injective a
    (by rw [h, map_zero]))
  set m : ℕ := (Polynomial.taylor a p).natTrailingDegree with hmdef
  have hroot : p.rootMultiplicity a = m := by
    rw [hmdef, Polynomial.taylor_apply, Polynomial.rootMultiplicity_eq_natTrailingDegree]
  have hkey : ∀ k : ℕ, eval (fun _ ↦ a) (hasseDeriv (Finsupp.single default k) P)
      = (Polynomial.taylor a p).coeff k := by
    intro k
    rw [eval_eq_polynomial_eval, uniqueAlgEquiv_hasseDeriv, Polynomial.taylor_coeff, ← hpdef]
  have hweight : ∀ k : ℕ,
      ((Finsupp.single (default : σ) k).sum fun _ e ↦ (e : ℝ) / 1) = (k : ℝ) := by
    intro k
    rw [Finsupp.sum_single_index (by norm_num), div_one]
  rw [hroot]
  refine le_antisymm ?_ (le_index _ fun μ hμ ↦ ?_)
  · have hne : eval (fun _ ↦ a) (hasseDeriv (Finsupp.single (default : σ) m) P) ≠ 0 := by
      rw [hkey m, hmdef]
      exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr htp
    have := index_le (fun _ ↦ (1 : ℝ)) hne
    rwa [hweight m, ENNReal.ofReal_natCast] at this
  · obtain ⟨k, rfl⟩ : ∃ k, μ = Finsupp.single (default : σ) k :=
      ⟨μ default, Finsupp.unique_single μ⟩
    rw [hweight k, ENNReal.ofReal_natCast, Nat.cast_le]
    rw [hkey k] at hμ
    exact Polynomial.natTrailingDegree_le_of_ne_zero hμ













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

-- Source module DiophantineApproximation/HeightTransport.lean
section




section

open Height AdmissibleAbsValues

namespace Finsupp

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α γ : Type*}


theorem hasFiniteMulSupport_iSup_apply {x : α →₀ K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i : α, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hne : Nonempty x.support := ⟨⟨i₀, hi₀⟩⟩
  refine Set.Finite.subset (Set.Finite.biUnion x.support.finite_toSet fun i hi ↦
    AdmissibleAbsValues.hasFiniteMulSupport (Finsupp.mem_support_iff.mp hi)) ?_
  intro v hv
  by_contra hmem
  refine hv ?_
  have h1 : ∀ i : x.support, v.val (x i.val) = 1 := fun i ↦ by
    by_contra hne'
    exact hmem (Set.mem_biUnion (Finset.mem_coe.mpr i.prop) hne')
  change (⨆ i : α, v.val (x i)) = 1
  rw [iSup_apply_eq_iSup_support x v.val]
  simp only [h1, ciSup_const]


theorem mulHeight_le_pow_of_forall_iSup_le {x : α →₀ K} {z : γ →₀ K} {C : ℝ} {p : ℕ}
    (hx : x ≠ 0) (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ i : γ, v (z i)) ≤ C * (⨆ i : α, v (x i)) ^ p)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), (⨆ i : γ, v (z i)) ≤ (⨆ i : α, v (x i)) ^ p) :
    z.mulHeight ≤ C ^ totalWeight K * x.mulHeight ^ p := by
  have hCtw : (1 : ℝ) ≤ C ^ totalWeight K := one_le_pow₀ hC
  have hxh : (1 : ℝ) ≤ x.mulHeight ^ p := one_le_pow₀ x.one_le_mulHeight
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Finsupp.mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le hCtw hxh
  have hzc : ⇑z ≠ 0 := fun h ↦ hz (DFunLike.coe_injective h)
  have hxc : ⇑x ≠ 0 := fun h ↦ hx (DFunLike.coe_injective h)
  have hFnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : α, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hGnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : γ, v (z i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  rw [← Finsupp.mulHeight_coe_eq z, ← Finsupp.mulHeight_coe_eq x, Height.mulHeight_eq hzc,
    Height.mulHeight_eq hxc]
  have harchprod :
      (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
        ≤ C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p := by
    calc (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
        ≤ (archAbsVal.map fun v ↦ C * (⨆ i : α, v (x i)) ^ p).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ hGnn v) harch
      _ = (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod
            * (archAbsVal.map fun v ↦ (⨆ i : α, v (x i)) ^ p).prod := Multiset.prod_map_mul
      _ = C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p := by
          rw [Multiset.map_const', Multiset.prod_replicate, ← Multiset.prod_map_pow]
          rfl
  have hnonprod :
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : γ, v.val (z i))
        ≤ (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p := by
    have hFp : (fun v : nonarchAbsVal (K := K) ↦ (⨆ i : α, v.val (x i)) ^ p).HasFiniteMulSupport :=
      Set.Finite.subset (hasFiniteMulSupport_iSup_apply hx) fun v hv ↦ by
        simp only [Function.mem_mulSupport] at hv ⊢
        exact fun h ↦ hv (by rw [h, one_pow])
    rw [finprod_pow (hasFiniteMulSupport_iSup_apply hx)]
    exact finprod_le_finprod (hasFiniteMulSupport_iSup_apply hz) (fun v ↦ hGnn v.val)
      hFp fun v ↦ hnon v.val v.prop
  have hXnn : (0 : ℝ) ≤ (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod :=
    Multiset.prod_nonneg fun a ha ↦ by
      obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
      exact hFnn v
  calc (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
          * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : γ, v.val (z i)
      ≤ (C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p)
          * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p :=
        mul_le_mul harchprod hnonprod (finprod_nonneg fun v ↦ hGnn v.val)
          (mul_nonneg (by positivity) (pow_nonneg hXnn p))
    _ = C ^ totalWeight K * ((archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod
          * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p := by
        rw [mul_pow, mul_assoc]

end Finsupp

namespace MvPolynomial

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}


theorem mulHeight_le_pow_of_forall_iSup_le {P Q : MvPolynomial σ K} {C : ℝ} {p : ℕ}
    (hP : P ≠ 0) (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ ν, v (Q.coeff ν)) ≤ C * (⨆ ν, v (P.coeff ν)) ^ p)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ ν, v (Q.coeff ν)) ≤ (⨆ ν, v (P.coeff ν)) ^ p) :
    Q.mulHeight ≤ C ^ totalWeight K * P.mulHeight ^ p :=
  Finsupp.mulHeight_le_pow_of_forall_iSup_le
    (fun h ↦ hP (by ext ν; exact congrFun (congrArg DFunLike.coe h) ν)) hC harch hnon

end MvPolynomial

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/DisjointVariables.lean
section




section

noncomputable section

namespace Finsupp

open Height

variable {K : Type*} [Field K] {α β γ : Type*}




theorem restrict_ne_zero {x : α →₀ K} (hx : x ≠ 0) : (fun i : x.support ↦ x i.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩



variable [AdmissibleAbsValues K]


theorem mulHeight_eq_mulHeight_mul_mulHeight {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {e : α × β → γ} (he : Function.Injective e) (hmul : ∀ p : α × β, z (e p) = x p.1 * y p.2)
    (hzero : ∀ c, c ∉ Set.range e → z c = 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    z.mulHeight = x.mulHeight * y.mulHeight := by
  have hinj : Function.Injective fun p : x.support × y.support ↦ e (p.1.val, p.2.val) := by
    intro p q h
    have h' := he h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  have hcov : ∀ c ∈ z.support,
      c ∈ Set.range fun p : x.support × y.support ↦ e (p.1.val, p.2.val) := by
    intro c hc
    have hc' : z c ≠ 0 := Finsupp.mem_support_iff.mp hc
    obtain ⟨p, rfl⟩ : c ∈ Set.range e := by
      by_contra h
      exact hc' (hzero c h)
    rw [hmul p] at hc'
    exact ⟨⟨⟨p.1, mem_support_iff.mpr (left_ne_zero_of_mul hc')⟩,
      ⟨p.2, mem_support_iff.mpr (right_ne_zero_of_mul hc')⟩⟩, rfl⟩
  have h1 : z.mulHeight
      = Height.mulHeight fun p : x.support × y.support ↦ z (e (p.1.val, p.2.val)) :=
    mulHeight_eq_mulHeight_comp z _ hinj hcov
  have h2 : (fun p : x.support × y.support ↦ z (e (p.1.val, p.2.val)))
      = fun p : x.support × y.support ↦ x p.1.val * y p.2.val :=
    _root_.funext fun p ↦ hmul _
  have h3 : Height.mulHeight (fun p : x.support × y.support ↦ x p.1.val * y p.2.val)
      = Height.mulHeight (fun i : x.support ↦ x i.val)
        * Height.mulHeight (fun i : y.support ↦ y i.val) :=
    Height.mulHeight_fun_mul_eq (restrict_ne_zero hx) (restrict_ne_zero hy)
  rw [h1, h2, h3, ← mulHeight_eq_mulHeight_subtype x (Finset.Subset.refl _),
    ← mulHeight_eq_mulHeight_subtype y (Finset.Subset.refl _)]



end Finsupp

namespace Finsupp

variable {M : Type*} [AddCommMonoid M] {α β : Type*}






theorem sumElim_eq_mapDomain_add (m : α →₀ M) (n : β →₀ M) :
    Finsupp.sumElim m n
      = Finsupp.mapDomain (Sum.inl : α → α ⊕ β) m + Finsupp.mapDomain (Sum.inr : β → α ⊕ β) n :=
  Finsupp.sumElim_eq_add m n


theorem sumElim_inj {m m' : α →₀ M} {n n' : β →₀ M}
    (h : Finsupp.sumElim m n = Finsupp.sumElim m' n') : m = m' ∧ n = n' :=
  ⟨by ext a; exact congrArg (fun t : α ⊕ β →₀ M ↦ t (Sum.inl a)) h,
    by ext b; exact congrArg (fun t : α ⊕ β →₀ M ↦ t (Sum.inr b)) h⟩


theorem sumElim_injective :
    Function.Injective fun p : (α →₀ M) × (β →₀ M) ↦ Finsupp.sumElim p.1 p.2 :=
  fun _ _ h ↦ Prod.ext (sumElim_inj h).1 (sumElim_inj h).2


theorem sumElim_surjective :
    Function.Surjective fun p : (α →₀ M) × (β →₀ M) ↦ Finsupp.sumElim p.1 p.2 := by
  intro k
  refine ⟨⟨k.comapDomain Sum.inl Sum.inl_injective.injOn,
    k.comapDomain Sum.inr Sum.inr_injective.injOn⟩, ?_⟩
  ext c
  cases c <;> simp

end Finsupp

namespace MvPolynomial

open Height

variable {σ τ υ : Type*}

section Coeff

variable {R : Type*} [CommSemiring R]


theorem coeff_sumElim_rename_mul_rename (f : MvPolynomial σ R) (g : MvPolynomial τ R)
    (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (rename Sum.inl f * rename Sum.inr g).coeff (Finsupp.sumElim m n) = f.coeff m * g.coeff n := by
  classical
  have hsum : Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) m
      + Finsupp.mapDomain (Sum.inr : τ → σ ⊕ τ) n = Finsupp.sumElim m n :=
    (Finsupp.sumElim_eq_mapDomain_add m n).symm
  have key : ∀ p ∈ Finset.antidiagonal (Finsupp.sumElim m n),
      p ≠ (Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) m,
        Finsupp.mapDomain (Sum.inr : τ → σ ⊕ τ) n) →
      (rename Sum.inl f).coeff p.1 * (rename Sum.inr g).coeff p.2 = 0 := by
    intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_contra hc
    obtain ⟨u, hu, -⟩ := coeff_rename_ne_zero (Sum.inl : σ → σ ⊕ τ) f p.1 (left_ne_zero_of_mul hc)
    obtain ⟨w, hw, -⟩ := coeff_rename_ne_zero (Sum.inr : τ → σ ⊕ τ) g p.2 (right_ne_zero_of_mul hc)
    rw [← hu, ← hw, ← Finsupp.sumElim_eq_mapDomain_add] at hp
    obtain ⟨rfl, rfl⟩ := Finsupp.sumElim_inj hp
    exact hne (Prod.ext hu.symm hw.symm)
  rw [coeff_mul, Finset.sum_eq_single_of_mem
      (f := fun p : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) ↦
        (rename Sum.inl f).coeff p.1 * (rename Sum.inr g).coeff p.2)
      _ (Finset.mem_antidiagonal.mpr hsum) key,
    coeff_rename_mapDomain _ Sum.inl_injective, coeff_rename_mapDomain _ Sum.inr_injective]


theorem coeff_ne_zero_of_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) :
    AddMonoidAlgebra.coeff p ≠ 0 := by
  intro h
  apply hp (AddMonoidAlgebra.coeff_injective ?_)
  rwa [AddMonoidAlgebra.coeff_zero]


theorem rename_mul_rename_eq_rename_sumElim {u : σ → υ} {w : τ → υ} (f : MvPolynomial σ R)
    (g : MvPolynomial τ R) :
    rename u f * rename w g = rename (Sum.elim u w) (rename Sum.inl f * rename Sum.inr g) := by
  rw [map_mul, rename_rename, rename_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]


theorem sumElim_injective_of_disjoint {u : σ → υ} {w : τ → υ} (hu : Function.Injective u)
    (hw : Function.Injective w) (hd : Disjoint (Set.range u) (Set.range w)) :
    Function.Injective (Sum.elim u w) :=
  Sum.elim_injective.mpr ⟨hu, hw, fun a b h ↦ Set.disjoint_left.mp hd ⟨a, rfl⟩ ⟨b, h.symm⟩⟩

end Coeff













section Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K]


theorem mulHeight_rename_inl_mul_rename_inr {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename Sum.inl f * rename Sum.inr g).mulHeight = f.mulHeight * g.mulHeight := by
  change Finsupp.mulHeight (AddMonoidAlgebra.coeff (rename Sum.inl f * rename Sum.inr g))
    = Finsupp.mulHeight (AddMonoidAlgebra.coeff f) *
      Finsupp.mulHeight (AddMonoidAlgebra.coeff g)
  exact Finsupp.mulHeight_eq_mulHeight_mul_mulHeight
    (e := fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦ Finsupp.sumElim p.1 p.2) Finsupp.sumElim_injective
    (fun p ↦ coeff_sumElim_rename_mul_rename f g p.1 p.2)
    (fun c hc ↦ absurd (Finsupp.sumElim_surjective c) (by simpa using hc))
    (coeff_ne_zero_of_ne_zero hf) (coeff_ne_zero_of_ne_zero hg)




theorem mulHeight_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (P : MvPolynomial σ K) : (rename e P).mulHeight = P.mulHeight := by
  have hinj : Function.Injective fun m : (AddMonoidAlgebra.coeff P).support ↦ Finsupp.mapDomain e m.val :=
    fun m n h ↦ Subtype.ext (Finsupp.mapDomain_injective he h)
  have hcov : ∀ d ∈ (AddMonoidAlgebra.coeff (rename e P)).support,
      d ∈ Set.range fun m : (AddMonoidAlgebra.coeff P).support ↦ Finsupp.mapDomain e m.val := by
    intro d hd
    obtain ⟨u, hu, hu0⟩ := coeff_rename_ne_zero e P d (Finsupp.mem_support_iff.mp hd)
    exact ⟨⟨u, Finsupp.mem_support_iff.mpr hu0⟩, hu⟩
  have hfun : (fun m : (AddMonoidAlgebra.coeff P).support ↦
      AddMonoidAlgebra.coeff (rename e P) (Finsupp.mapDomain e m.val))
      = fun m : (AddMonoidAlgebra.coeff P).support ↦ AddMonoidAlgebra.coeff P m.val :=
    _root_.funext fun m ↦ coeff_rename_mapDomain e he P m.val
  change Finsupp.mulHeight (AddMonoidAlgebra.coeff (rename e P)) = Finsupp.mulHeight (AddMonoidAlgebra.coeff P)
  rw [Finsupp.mulHeight_eq_mulHeight_comp _ _ hinj hcov, hfun,
    Finsupp.mulHeight_eq_mulHeight_subtype (AddMonoidAlgebra.coeff P) (Finset.Subset.refl _)]


theorem logHeight_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (P : MvPolynomial σ K) : (rename e P).logHeight = P.logHeight :=
  congrArg Real.log (mulHeight_rename_of_injective he P)


theorem mulHeight_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename u f * rename w g).mulHeight = f.mulHeight * g.mulHeight := by
  rw [rename_mul_rename_eq_rename_sumElim,
    mulHeight_rename_of_injective (sumElim_injective_of_disjoint hu hw hd),
    mulHeight_rename_inl_mul_rename_inr hf hg]


theorem logHeight_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename u f * rename w g).logHeight = f.logHeight + g.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_rename_mul_rename_of_disjoint hu hw hd hf hg,
    Real.log_mul (mulHeight_ne_zero f) (mulHeight_ne_zero g)]

end Height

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

private lemma prod_le_prod_of_forall {F G : AbsoluteValue K ℝ → ℝ} {C : ℝ}
    (hF : ∀ v, 0 ≤ F v) (hG : ∀ v, 0 ≤ G v)
    (harch : ∀ v ∈ archAbsVal (K := K), G v ≤ C * F v)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), G v = F v) :
    (archAbsVal.map G).prod * ∏ᶠ v : nonarchAbsVal (K := K), G v.val
      ≤ C ^ totalWeight K * ((archAbsVal.map F).prod * ∏ᶠ v : nonarchAbsVal (K := K), F v.val) := by
  have hfin : ∏ᶠ v : nonarchAbsVal (K := K), G v.val = ∏ᶠ v : nonarchAbsVal (K := K), F v.val :=
    finprod_congr fun v ↦ hnon v.val v.prop
  have harch' : (archAbsVal.map G).prod ≤ C ^ totalWeight K * (archAbsVal.map F).prod := by
    calc (archAbsVal.map G).prod
        ≤ (archAbsVal.map fun v ↦ C * F v).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ hG v) harch
      _ = (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod * (archAbsVal.map F).prod :=
          Multiset.prod_map_mul
      _ = C ^ totalWeight K * (archAbsVal.map F).prod := by
          rw [Multiset.map_const', Multiset.prod_replicate]
          rfl
  rw [hfin, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right harch' (finprod_nonneg fun v ↦ hF v.val)

omit [AdmissibleAbsValues K] in
private lemma iSup_fun_mul_eq (x : α →₀ K) (y : β →₀ K) (v : AbsoluteValue K ℝ) :
    (⨆ a : x.support × y.support, v (x a.1.val * y a.2.val))
      = (⨆ i : α, v (x i)) * ⨆ i : β, v (y i) := by
  rw [Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v (fun i : x.support ↦ x i.val)
    (fun i : y.support ↦ y i.val), ← iSup_apply_eq_iSup_support x v,
    ← iSup_apply_eq_iSup_support y v]

omit [AdmissibleAbsValues K] in
private lemma ne_zero_restrict {x : α →₀ K} (hx : x ≠ 0) : (fun i : x.support ↦ x i.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩

omit [AdmissibleAbsValues K] in
private lemma ne_zero_table {x : α →₀ K} {y : β →₀ K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (fun a : x.support × y.support ↦ x a.1.val * y a.2.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hy
  exact Function.ne_iff.mpr ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩,
    mul_ne_zero (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hj)⟩




theorem mulHeight_mul_mulHeight_le_of_forall_le_iSup {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {C : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ i : α, v (x i)) * ⨆ i : β, v (y i)) ≤ C * ⨆ i : γ, v (z i))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ i : γ, v (z i)) = (⨆ i : α, v (x i)) * ⨆ i : β, v (y i)) :
    x.mulHeight * y.mulHeight ≤ C ^ totalWeight K * z.mulHeight := by
  have hzc : ⇑z ≠ 0 := fun h ↦ hz (DFunLike.coe_injective h)
  rw [← Finsupp.mulHeight_coe_eq z, Height.mulHeight_eq hzc, Finsupp.mulHeight, Finsupp.mulHeight,
    ← Height.mulHeight_fun_mul_eq (ne_zero_restrict hx) (ne_zero_restrict hy),
    Height.mulHeight_eq (ne_zero_table hx hy)]
  simp only [iSup_fun_mul_eq x y]
  exact prod_le_prod_of_forall (fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _)
    (fun v ↦ mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _)) harch fun v hv ↦ (hnon v hv).symm

end Finsupp

namespace Polynomial

open Height AdmissibleAbsValues

section LocalFactor

variable {K : Type*} [Field K]




theorem iSup_coeff_eq_gaussNorm (v : AbsoluteValue K ℝ) (p : K[X]) :
    (⨆ n : ℕ, v (p.coeff n)) = p.gaussNorm v 1 := by
  rw [← Polynomial.gaussNorm_coe_powerSeries v p zero_le_one, PowerSeries.gaussNorm_eq]
  simp






theorem iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n)) = (⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n) := by
  simp only [iSup_coeff_eq_gaussNorm]
  exact Polynomial.gaussNorm_mul hv one_pos p q



end LocalFactor

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K]



omit [AdmissibleAbsValues K] in
private lemma coeff_ne_zero {p : K[X]} (hp : p ≠ 0) : p.toFinsupp.coeff ≠ 0 :=
  Finsupp.support_nonempty_iff.mp (Polynomial.support_nonempty.mpr hp)






theorem mulHeight_mul_mulHeight_le_of_forall_le_iSup {p q : K[X]} {C : ℝ} (hp : p ≠ 0)
    (hq : q ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) ≤ C * ⨆ n : ℕ, v ((p * q).coeff n)) :
    p.mulHeight * q.mulHeight ≤ C ^ totalWeight K * (p * q).mulHeight :=
  Finsupp.mulHeight_mul_mulHeight_le_of_forall_le_iSup (coeff_ne_zero hp) (coeff_ne_zero hq)
    (coeff_ne_zero (mul_ne_zero hp hq)) harch
    fun v hv ↦ iSup_coeff_mul (AdmissibleAbsValues.isNonarchimedean v hv) p q







end Heights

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



private lemma centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (3 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hkey : (n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2
        = 4 * (2 * n + 1) ^ 2 * n.centralBinom ^ 2 := by
      have h := Nat.succ_mul_centralBinom_succ n
      calc (n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2
          = ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 := by ring
        _ = (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by rw [h]
        _ = 4 * (2 * n + 1) ^ 2 * n.centralBinom ^ 2 := by ring
    have h4 : 4 * (2 * n + 1) ^ 2 * (3 * n + 4) ≤ 16 * ((n + 1) ^ 2 * (3 * n + 1)) := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (n + 1) ^ 2 * (3 * n + 1) by positivity)
    calc (n + 1) ^ 2 * (3 * n + 1) * (Nat.centralBinom (n + 1) ^ 2 * (3 * (n + 1) + 1))
        = ((n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2) * ((3 * n + 1) * (3 * n + 4)) := by ring
      _ = 4 * (2 * n + 1) ^ 2 * (3 * n + 4) * (n.centralBinom ^ 2 * (3 * n + 1)) := by
          rw [hkey]; ring
      _ ≤ 4 * (2 * n + 1) ^ 2 * (3 * n + 4) * 16 ^ n := Nat.mul_le_mul_left _ ih
      _ ≤ 16 * ((n + 1) ^ 2 * (3 * n + 1)) * 16 ^ n := Nat.mul_le_mul_right _ h4
      _ = (n + 1) ^ 2 * (3 * n + 1) * 16 ^ (n + 1) := by ring

private lemma two_mul_choose_eq_centralBinom (m : ℕ) :
    2 * (2 * m + 1).choose m = Nat.centralBinom (m + 1) := by
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega)]
    congr 1
    omega
  rw [Nat.centralBinom, show 2 * (m + 1) = 2 * m + 2 by ring,
    Nat.choose_succ_succ (2 * m + 1) m, hsymm]
  ring


theorem choose_middle_sq_mul_le (n : ℕ) : n.choose (n / 2) ^ 2 * (n + 1) ≤ 4 ^ n := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by ring, ← Nat.centralBinom]
    calc Nat.centralBinom m ^ 2 * (2 * m + 1)
        ≤ Nat.centralBinom m ^ 2 * (3 * m + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ m := centralBinom_sq_mul_le m
      _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
  · subst hm
    rw [show (2 * m + 1) / 2 = m by omega]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 by norm_num)
    calc 4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1))
        = Nat.centralBinom (m + 1) ^ 2 * (2 * m + 2) := by
          rw [← two_mul_choose_eq_centralBinom m]; ring
      _ ≤ Nat.centralBinom (m + 1) ^ 2 * (3 * (m + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ (m + 1) := centralBinom_sq_mul_le (m + 1)
      _ = 4 * 4 ^ (2 * m + 1) := by
          have h16 : (16 : ℕ) ^ (m + 1) = 4 ^ (2 * (m + 1)) := by rw [pow_mul]; norm_num
          rw [h16, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ]
          ring


theorem choose_middle_mul_sqrt_le_two_pow (n : ℕ) :
    (n.choose (n / 2) : ℝ) * Real.sqrt (n + 1) ≤ 2 ^ n := by
  have hnn : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) * Real.sqrt (n + 1) := by positivity
  have hsq : ((n.choose (n / 2) : ℝ) * Real.sqrt (n + 1)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
      show ((2 : ℝ) ^ 2) = 4 by norm_num]
    exact_mod_cast choose_middle_sq_mul_le n
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq (by positivity)] at h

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















section Complex




theorem supNorm_mul_supNorm_le (p q : ℂ[X]) :
    p.supNorm * q.supNorm
      ≤ (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2)
          * Real.sqrt ((p * q).natDegree + 1)) * (p * q).supNorm := by
  calc p.supNorm * q.supNorm
      ≤ (p.natDegree.choose (p.natDegree / 2) * p.mahlerMeasure)
          * (q.natDegree.choose (q.natDegree / 2) * q.mahlerMeasure) :=
        mul_le_mul p.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure
          q.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure q.supNorm_nonneg
          (mul_nonneg (by positivity) p.mahlerMeasure_nonneg)
    _ = (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2))
          * (p * q).mahlerMeasure := by rw [mahlerMeasure_mul]; ring
    _ ≤ (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2))
          * (Real.sqrt ((p * q).natDegree + 1) * (p * q).supNorm) := by
        gcongr
        exact mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _
    _ = _ := by ring


theorem supNorm_mul_supNorm_le_two_pow (p q : ℂ[X]) :
    p.supNorm * q.supNorm ≤ 2 ^ (p.natDegree + q.natDegree) * (p * q).supNorm := by
  refine (supNorm_mul_supNorm_le p q).trans (mul_le_mul_of_nonneg_right ?_ (supNorm_nonneg _))
  have hs : Real.sqrt ((p * q).natDegree + 1)
      ≤ Real.sqrt (p.natDegree + 1) * Real.sqrt (q.natDegree + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hd : ((p * q).natDegree : ℝ) ≤ p.natDegree + q.natDegree := by
      exact_mod_cast natDegree_mul_le (p := p) (q := q)
    nlinarith [Nat.cast_nonneg (α := ℝ) p.natDegree, Nat.cast_nonneg (α := ℝ) q.natDegree]
  calc (p.natDegree.choose (p.natDegree / 2) : ℝ) * q.natDegree.choose (q.natDegree / 2)
        * Real.sqrt ((p * q).natDegree + 1)
      ≤ (p.natDegree.choose (p.natDegree / 2) : ℝ) * q.natDegree.choose (q.natDegree / 2)
        * (Real.sqrt (p.natDegree + 1) * Real.sqrt (q.natDegree + 1)) := by gcongr
    _ = ((p.natDegree.choose (p.natDegree / 2) : ℝ) * Real.sqrt (p.natDegree + 1))
        * ((q.natDegree.choose (q.natDegree / 2) : ℝ) * Real.sqrt (q.natDegree + 1)) := by ring
    _ ≤ 2 ^ p.natDegree * 2 ^ q.natDegree :=
        mul_le_mul (Nat.choose_middle_mul_sqrt_le_two_pow _)
          (Nat.choose_middle_mul_sqrt_le_two_pow _) (by positivity) (by positivity)
    _ = 2 ^ (p.natDegree + q.natDegree) := (pow_add 2 _ _).symm

end Complex

















section NumberField

variable {K : Type*} [Field K] [NumberField K]



omit [NumberField K] in

theorem iSup_coeff_place_eq_supNorm (φ : K →+* ℂ) (p : K[X]) :
    (⨆ n : ℕ, NumberField.place φ (p.coeff n)) = (p.map φ).supNorm := by
  rw [supNorm_eq_iSup]
  exact iSup_congr fun n ↦ by rw [NumberField.place_apply, coeff_map]


theorem mulHeight_mul_mulHeight_le {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.mulHeight * q.mulHeight
      ≤ 2 ^ ((p.natDegree + q.natDegree) * totalWeight K) * (p * q).mulHeight := by
  rw [pow_mul]
  refine mulHeight_mul_mulHeight_le_of_forall_le_iSup hp hq fun v hv ↦ ?_
  obtain ⟨φ, rfl⟩ := NumberField.mem_multisetInfinitePlace.mp hv
  have hdp : (p.map φ).natDegree = p.natDegree := natDegree_map_eq_of_injective φ.injective p
  have hdq : (q.map φ).natDegree = q.natDegree := natDegree_map_eq_of_injective φ.injective q
  rw [iSup_coeff_place_eq_supNorm, iSup_coeff_place_eq_supNorm, iSup_coeff_place_eq_supNorm,
    Polynomial.map_mul]
  have h := supNorm_mul_supNorm_le_two_pow (p.map φ) (q.map φ)
  rwa [hdp, hdq] at h



end NumberField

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

-- Source module DiophantineApproximation/IndexRename.lean
section




section

open Finsupp Function

open scoped ENNReal

namespace MvPolynomial



section Rename

variable {σ τ R : Type*} [CommSemiring R] {e : σ → τ}

omit [CommSemiring R] in

theorem exists_ne_zero_notMem_range {n : τ →₀ ℕ}
    (hn : ¬ ((n.support : Set τ) ⊆ Set.range e)) : ∃ j, n j ≠ 0 ∧ j ∉ Set.range e := by
  by_contra h
  refine hn fun j hj ↦ ?_
  by_contra hjr
  exact h ⟨j, Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hj), hjr⟩


theorem coeff_rename_eq_zero_of_not_subset {P : MvPolynomial σ R} {n : τ →₀ ℕ}
    (hn : ¬ ((n.support : Set τ) ⊆ Set.range e)) : (rename e P).coeff n = 0 := by
  classical
  refine coeff_rename_eq_zero _ _ _ fun u hu ↦ absurd (fun t ht ↦ ?_) hn
  rw [← hu] at ht
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (mapDomain_support (Finset.mem_coe.mp ht))
  exact ⟨a, rfl⟩


theorem hasseDeriv_rename (he : Injective e) (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv (μ.mapDomain e) (rename e P) = rename e (hasseDeriv μ P) := by
  classical
  refine MvPolynomial.ext _ _ fun n ↦ ?_
  by_cases hn : (n.support : Set τ) ⊆ Set.range e
  · obtain ⟨n', rfl⟩ : ∃ n' : σ →₀ ℕ, n'.mapDomain e = n :=
      ⟨comapDomain e n (he.injOn), mapDomain_comapDomain e he n hn⟩
    rw [hasseDeriv_coeff, coeff_rename_mapDomain _ he, hasseDeriv_coeff,
      ← mapDomain_add, coeff_rename_mapDomain _ he]
    congr 1
    rw [Finsupp.prod_mapDomain_index_inj he]
    exact congrArg _ (Finsupp.prod_congr fun j _ ↦
      congrArg (fun t ↦ (t + μ j).choose (μ j)) (Finsupp.mapDomain_apply he n' j))
  · obtain ⟨j, hj, hjr⟩ := exists_ne_zero_notMem_range hn
    have hns : ¬ (((n + μ.mapDomain e).support : Set τ) ⊆ Set.range e) := fun hs ↦
      hjr (hs (by simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]; omega))
    rw [hasseDeriv_coeff, coeff_rename_eq_zero_of_not_subset hns, mul_zero,
      coeff_rename_eq_zero_of_not_subset hn]


theorem degreeOf_rename_eq_zero {j : τ} (hj : j ∉ Set.range e) (P : MvPolynomial σ R) :
    (rename e P).degreeOf j = 0 := by
  rw [← Nat.le_zero, degreeOf_le_iff]
  intro ν hν
  by_contra hc
  refine absurd ?_ hj
  have hsub : (ν.support : Set τ) ⊆ Set.range e := by
    by_contra hs
    exact absurd (coeff_rename_eq_zero_of_not_subset hs) (mem_support_iff.mp hν)
  exact hsub (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by omega)))


theorem hasseDeriv_rename_eq_zero {ρ : τ →₀ ℕ} {j : τ} (hj : ρ j ≠ 0) (hrange : j ∉ Set.range e)
    (P : MvPolynomial σ R) : hasseDeriv ρ (rename e P) = 0 := by
  refine MvPolynomial.ext _ _ fun n ↦ ?_
  have hns : ¬ (((n + ρ).support : Set τ) ⊆ Set.range e) := fun hs ↦
    hrange (hs (by simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]; omega))
  rw [hasseDeriv_coeff, coeff_rename_eq_zero_of_not_subset hns, mul_zero]
  simp

end Rename



section IndexRename

variable {σ τ R : Type*} [CommRing R] {e : σ → τ}

omit [CommRing R] in

theorem sum_mapDomain_div (he : Injective e) (d : τ → ℝ) (μ : σ →₀ ℕ) :
    ((μ.mapDomain e).sum fun j k ↦ (k : ℝ) / d j) = μ.sum fun j k ↦ (k : ℝ) / d (e j) :=
  sum_mapDomain_index_inj he


theorem index_rename (he : Injective e) (d : τ → ℝ) (ξ : τ → R) (Q : MvPolynomial σ R) :
    index d ξ (rename e Q) = index (fun j ↦ d (e j)) (fun j ↦ ξ (e j)) Q := by
  classical
  refine le_antisymm (le_iInf fun μ ↦ le_iInf fun hμ ↦ ?_) (le_index d fun ρ hρ ↦ ?_)
  · refine le_of_le_of_eq (index_le d (μ := μ.mapDomain e) ?_) (by rw [sum_mapDomain_div he])
    rwa [hasseDeriv_rename he, eval_rename]
  · by_cases hs : (ρ.support : Set τ) ⊆ Set.range e
    · obtain ⟨μ, rfl⟩ : ∃ μ : σ →₀ ℕ, μ.mapDomain e = ρ :=
        ⟨comapDomain e ρ (he.injOn), mapDomain_comapDomain e he ρ hs⟩
      rw [sum_mapDomain_div he]
      refine index_le (fun j ↦ d (e j)) ?_
      rwa [hasseDeriv_rename he, eval_rename] at hρ
    · obtain ⟨j, hj, hjr⟩ := exists_ne_zero_notMem_range hs
      exact absurd (by rw [hasseDeriv_rename_eq_zero hj hjr, map_zero]) hρ

end IndexRename



section Shapes

variable {σ R : Type*} [CommRing R] (d : σ → ℝ)


theorem index_neg (α : σ → R) (P : MvPolynomial σ R) : index d α (-P) = index d α P := by
  have h : ∀ Q : MvPolynomial σ R, index d α (-Q) ≤ index d α Q := fun Q ↦
    le_index d fun μ hμ ↦ index_le d (μ := μ)
      (by rw [map_neg, map_neg]; exact neg_ne_zero.mpr hμ)
  refine le_antisymm (h P) ?_
  have hb := h (-P)
  rwa [neg_neg] at hb


theorem le_index_sum (hd : ∀ j, 0 ≤ d j) (α : σ → R) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) {c : ℝ≥0∞} (h : ∀ a ∈ s, c ≤ index d α (f a)) :
    c ≤ index d α (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [index_zero, le_top]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (le_min (h a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)))
        (le_index_add d hd α _ _)


theorem index_prod [NoZeroDivisors R] [Nontrivial R] (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    index d α (∏ a ∈ s, f a) = ∑ a ∈ s, index d α (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [index_eq_weightedOrder d hd, map_one, weightedOrder_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, index_mul d hd, ih]

end Shapes



section Card

variable {σ R : Type*} [Fintype σ] [CommRing R] {d : σ → ℝ}


theorem index_le_card (hd : ∀ j, 0 < d j) {P : MvPolynomial σ R} (hP : P ≠ 0)
    (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ d j) (α : σ → R) :
    index d α P ≤ (Fintype.card σ : ℝ≥0∞) := by
  classical
  have ht : taylorAt α P ≠ 0 := fun h ↦ hP (taylorAt_eq_zero_iff.mp h)
  obtain ⟨μ, hμ⟩ : ∃ μ, (taylorAt α P).coeff μ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ht (MvPolynomial.ext _ _ fun ν ↦ by simp [hc ν])
  have hne : eval α (hasseDeriv μ P) ≠ 0 := by rwa [← coeff_taylorAt]
  have hbound : ∀ j, (μ j : ℝ) ≤ d j := fun j ↦ by
    by_contra hlt
    exact hne (by rw [hasseDeriv_eq_zero_of_lt (j := j)
      (by exact_mod_cast lt_of_le_of_lt (hdeg j) (not_le.mp hlt)), map_zero])
  refine le_trans (index_le d hne) ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (μ.sum fun j k ↦ (k : ℝ) / d j) = ∑ j ∈ μ.support, (μ j : ℝ) / d j := rfl
    _ ≤ ∑ _j ∈ μ.support, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ (div_le_one (hd j)).mpr (hbound j)
    _ ≤ (Fintype.card σ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_le_univ μ.support

end Card

end MvPolynomial

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/RothBaseCase.lean
section




section

open Height AdmissibleAbsValues

open scoped ENNReal

namespace Polynomial

variable {K : Type*} [Field K] [NumberField K]


theorem mulHeight₁_pow_le_mulHeight_X_sub_C_pow (a : K) (k : ℕ) :
    mulHeight₁ a ^ k ≤ ((X - C a) ^ k).mulHeight := by
  have hmonic : (((X : K[X]) - C a) ^ k).Monic := (monic_X_sub_C a).pow k
  have hc0 : (((X : K[X]) - C a) ^ k).coeff 0 = (-a) ^ k := by
    rw [coeff_zero_eq_eval_zero]
    simp
  have hck : (((X : K[X]) - C a) ^ k).coeff (((X : K[X]) - C a) ^ k).natDegree = 1 :=
    hmonic.coeff_natDegree
  have hcomp : ![(-a) ^ k, (1 : K)]
      = (fun i : Fin ((((X : K[X]) - C a) ^ k).natDegree + 1) ↦
          (((X : K[X]) - C a) ^ k).coeff (i : ℕ))
        ∘ ![0, Fin.last _] := by
    funext i
    fin_cases i
    · simpa using hc0.symm
    · simpa using hck.symm
  have hle : Height.mulHeight ![(-a) ^ k, (1 : K)] ≤ ((X - C a) ^ k).mulHeight := by
    rw [mulHeight_eq_mulHeight_coeff, hcomp]
    exact Height.mulHeight_comp_le _ _
  refine le_of_eq_of_le ?_ hle
  rw [← mulHeight₁_eq_mulHeight, mulHeight₁_pow, mulHeight₁_neg]


theorem rootMultiplicity_mul_logHeight₁_le {q : K[X]} (hq : q ≠ 0) (a : K) :
    (q.rootMultiplicity a : ℝ) * logHeight₁ a
      ≤ q.logHeight + (q.natDegree : ℝ) * totalWeight K * Real.log 2 := by
  obtain ⟨R, hR⟩ := pow_rootMultiplicity_dvd q a
  have hp0 : (((X : K[X]) - C a) ^ q.rootMultiplicity a) ≠ 0 :=
    pow_ne_zero _ (X_sub_C_ne_zero a)
  have hR0 : R ≠ 0 := fun h ↦ hq (by rw [hR, h, mul_zero])
  have hdegsum : (((X : K[X]) - C a) ^ q.rootMultiplicity a).natDegree + R.natDegree
      = q.natDegree := by
    conv_rhs => rw [hR]
    rw [natDegree_mul hp0 hR0]
  have hgel := mulHeight_mul_mulHeight_le hp0 hR0
  rw [hdegsum, ← hR] at hgel
  have hstep : mulHeight₁ a ^ q.rootMultiplicity a
      ≤ 2 ^ (q.natDegree * totalWeight K) * q.mulHeight := by
    refine le_trans (mulHeight₁_pow_le_mulHeight_X_sub_C_pow a _) (le_trans ?_ hgel)
    exact le_mul_of_one_le_right (mulHeight_pos _).le R.one_le_mulHeight
  have hlog := Real.log_le_log (by positivity) hstep
  rw [Real.log_pow, ← logHeight₁_eq_log_mulHeight₁, ← logHeight₁_pow,
    Real.log_mul (by positivity) (mulHeight_ne_zero q), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at hlog
  refine le_trans (le_of_eq ?_) (le_of_le_of_eq hlog (by push_cast; ring))
  rw [logHeight₁_pow]

end Polynomial

namespace MvPolynomial

variable {σ : Type*} [Unique σ] {K : Type*} [Field K] [NumberField K]


noncomputable def uniqueSingleEquiv (σ : Type*) [Unique σ] : ℕ ≃ (σ →₀ ℕ) where
  toFun n := Finsupp.single default n
  invFun ν := ν default
  left_inv n := by simp
  right_inv ν := (Finsupp.unique_single ν).symm


theorem mulHeight_uniqueAlgEquiv (P : MvPolynomial σ K) :
    (uniqueAlgEquiv K σ P).mulHeight = P.mulHeight := by
  rw [Polynomial.mulHeight, MvPolynomial.mulHeight, ← Finsupp.mulHeight_coe_eq,
    ← Finsupp.mulHeight_coe_eq, ← Height.mulHeight_comp_equiv (uniqueSingleEquiv σ)]
  exact congrArg Height.mulHeight (_root_.funext fun n ↦ coeff_uniqueAlgEquiv (R := K) (σ := σ) P n)

omit [NumberField K] in

theorem natDegree_uniqueAlgEquiv_le {P : MvPolynomial σ K} {e : ℕ} (hdeg : P.degreeOf default ≤ e) :
    (uniqueAlgEquiv K σ P).natDegree ≤ e := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [coeff_uniqueAlgEquiv]
  by_contra hc
  have hle := degreeOf_le_iff.mp (le_refl (P.degreeOf default)) _ (mem_support_iff.mpr hc)
  rw [Finsupp.single_eq_same] at hle
  omega


theorem index_le_base {P : MvPolynomial σ K} (hP : P ≠ 0) {e : ℕ} (he : 1 ≤ e)
    (hdeg : P.degreeOf default ≤ e) (ξ : σ → K) {s : ℝ} (hs : 0 < s)
    (hheight : P.logHeight + 4 * e * totalWeight K ≤ s * (e * logHeight₁ (ξ default))) :
    index (fun _ ↦ (e : ℝ)) ξ P ≤ ENNReal.ofReal s := by
  set q : Polynomial K := uniqueAlgEquiv K σ P with hqdef
  have hq0 : q ≠ 0 := fun h ↦ hP ((uniqueAlgEquiv K σ).injective (by rw [← hqdef, h, map_zero]))
  have hep : (0 : ℝ) < e := by exact_mod_cast he
  have htw : (0 : ℝ) < totalWeight K := by
    rw [NumberField.totalWeight_eq_finrank]
    exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ P.logHeight := MvPolynomial.logHeight_nonneg P
  have h4 : (0 : ℝ) < 4 * e * totalWeight K := by positivity
  have hh1 : 0 < logHeight₁ (ξ default) := by
    by_contra hle
    push Not at hle
    nlinarith [hheight, hL, h4, mul_pos hs hep, hle]
  have hbase := Polynomial.rootMultiplicity_mul_logHeight₁_le hq0 (ξ default)
  rw [Polynomial.logHeight_eq_log_mulHeight, mulHeight_uniqueAlgEquiv,
    ← MvPolynomial.logHeight_eq_log_mulHeight] at hbase
  have hdq : (q.natDegree : ℝ) ≤ e := by exact_mod_cast natDegree_uniqueAlgEquiv_le hdeg
  have hlog2 : Real.log 2 ≤ 4 := le_trans (Real.log_le_sub_one_of_pos two_pos) (by norm_num)
  have hk : (q.rootMultiplicity (ξ default) : ℝ) ≤ s * e := by
    have h1 : (q.rootMultiplicity (ξ default) : ℝ) * logHeight₁ (ξ default)
        ≤ s * (e * logHeight₁ (ξ default)) := by
      refine le_trans hbase (le_trans ?_ hheight)
      have hlog0 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hstep : (q.natDegree : ℝ) * Real.log 2 ≤ (e : ℝ) * 4 :=
        mul_le_mul hdq hlog2 hlog0 (by positivity)
      have hfin : (q.natDegree : ℝ) * totalWeight K * Real.log 2 ≤ 4 * e * totalWeight K := by
        nlinarith [hstep, htw.le]
      linarith
    nlinarith [h1, hh1]
  have hidx : index (fun _ ↦ (e : ℝ)) ξ P
      = ENNReal.ofReal (e : ℝ)⁻¹ * (q.rootMultiplicity (ξ default) : ℝ≥0∞) := by
    have hξ : ξ = fun _ ↦ ξ default := _root_.funext fun j ↦ by rw [Subsingleton.elim j default]
    rw [show (fun _ : σ ↦ (e : ℝ)) = fun _ : σ ↦ (e : ℝ) * 1 by funext; ring,
      index_const_mul_weights _ hep (fun _ ↦ zero_le_one), hξ, index_of_unique _ hP]
  rw [hidx, ← ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (e : ℝ)⁻¹ * ENNReal.ofReal (q.rootMultiplicity (ξ default) : ℝ)
      ≤ ENNReal.ofReal (e : ℝ)⁻¹ * ENNReal.ofReal (s * e) := by
        gcongr
    _ = ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end MvPolynomial

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/Wronskian.lean
section




section

noncomputable section

namespace Polynomial



variable {R : Type*} [CommSemiring R] {ι : Type*}


theorem coeff_mul_of_natDegree_le {p q : R[X]} {a b : ℕ} (hp : p.natDegree ≤ a)
    (hq : q.natDegree ≤ b) : (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun x hx hne ↦ ?_) fun h ↦ ?_
  · rcases le_or_gt x.1 a with h1 | h1
    · have hx' := Finset.mem_antidiagonal.mp hx
      have hne' : ¬(x.1 = a ∧ x.2 = b) := fun h ↦ hne (Prod.ext_iff.mpr ⟨h.1, h.2⟩)
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega)), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
  · exact absurd (by simp : ((a, b) : ℕ × ℕ) ∈ Finset.antidiagonal (a + b)) h


theorem coeff_prod_of_natDegree_le' (s : Finset ι) (f : ι → R[X]) (m : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ m i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, (f i).coeff (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
        coeff_mul_of_natDegree_le (h a (Finset.mem_insert_self a s))
          ((Polynomial.natDegree_prod_le s f).trans (Finset.sum_le_sum fun i hi ↦
            h i (Finset.mem_insert_of_mem hi))),
        ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]



variable {S : Type*} [CommRing S] {n : ℕ}






def hasseWronskianMatrix (ψ : Fin n → S[X]) : Matrix (Fin n) (Fin n) S[X] :=
  .of fun i j ↦ hasseDeriv i (ψ j)


def hasseWronskianDet (ψ : Fin n → S[X]) : S[X] := (hasseWronskianMatrix ψ).det



@[simp]
theorem hasseWronskianMatrix_apply (ψ : Fin n → S[X]) (i j : Fin n) :
    hasseWronskianMatrix ψ i j = hasseDeriv i (ψ j) := rfl







variable {K : Type*} [Field K]


theorem dvd_derivative_of_pow_succ_dvd {a : K} {m : ℕ} {p : K[X]}
    (h : ((X : K[X]) - C a) ^ (m + 1) ∣ p) : ((X : K[X]) - C a) ^ m ∣ derivative p := by
  obtain ⟨q, rfl⟩ := h
  rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one, Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) q)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ m)) _)


theorem eq_zero_of_pow_dvd_sum [CharZero K] {n : ℕ} {c : Fin n → K} {d : Fin n → ℕ}
    (hd : Function.Injective d)
    (hdvd : ((X : K[X]) - C 1) ^ n ∣ ∑ j, C (c j) * X ^ d j) : c = 0 := by
  classical
  set f : K[X] := ∑ j, C (c j) * X ^ d j with hf
  have hterm : ∀ (u : K) (k : ℕ),
      (X : K[X]) * derivative (C u * X ^ k) = C (u * (k : K)) * X ^ k := by
    intro u k
    cases k with
    | zero => simp
    | succ k => rw [derivative_C_mul, derivative_X_pow, C_mul, Nat.add_sub_cancel]; ring
  have hstep : ∀ b : Fin n → K, (X : K[X]) * derivative (∑ j, C (b j) * X ^ d j)
      = ∑ j, C (b j * (d j : K)) * X ^ d j := fun b ↦ by
    rw [derivative_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm (b j) (d j)
  have hiter : ∀ i : ℕ, (fun p ↦ (X : K[X]) * derivative p)^[i] f
      = ∑ j, C (c j * (d j : K) ^ i) * X ^ d j := by
    intro i
    induction i with
    | zero => simp [hf]
    | succ i ih =>
        rw [Function.iterate_succ_apply', ih, hstep]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ, mul_assoc]
  have hdvd' : ∀ i, i ≤ n → ((X : K[X]) - C 1) ^ (n - i)
      ∣ (fun p ↦ (X : K[X]) * derivative p)^[i] f := by
    intro i
    induction i with
    | zero => simpa using hdvd
    | succ i ih =>
        intro hi
        have h2 := ih (by omega)
        rw [show n - i = (n - (i + 1)) + 1 by omega] at h2
        rw [Function.iterate_succ_apply']
        exact (dvd_derivative_of_pow_succ_dvd h2).mul_left X
  have hroot : ∀ i : Fin n, ∑ j, c j * (d j : K) ^ (i : ℕ) = 0 := by
    intro i
    have h1 : ((X : K[X]) - C 1) ∣ (fun p ↦ (X : K[X]) * derivative p)^[(i : ℕ)] f :=
      dvd_trans (dvd_pow_self _ (by have := i.isLt; omega)) (hdvd' i i.isLt.le)
    obtain ⟨q, hq⟩ := h1
    have h2 : ((fun p ↦ (X : K[X]) * derivative p)^[(i : ℕ)] f).eval 1 = 0 := by
      rw [hq]; simp
    rw [hiter, eval_finsetSum] at h2
    simpa using h2
  have hvan : (Matrix.vandermonde fun j ↦ (d j : K)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr fun x y h ↦ hd (Nat.cast_injective h)
  have hker : (Matrix.vandermonde fun j ↦ (d j : K)).transpose.mulVec c = 0 := by
    funext i
    have h := hroot i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hker


theorem det_choose_ne_zero [CharZero K] {n : ℕ} {d : Fin n → ℕ} (hd : Function.Injective d) :
    (Matrix.of fun (i j : Fin n) ↦ (((d j).choose (i : ℕ) : ℕ) : K)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine hc0 (eq_zero_of_pow_dvd_sum hd ?_)
  have htaylor : taylor (1 : K) (∑ j, C (c j) * X ^ d j)
      = ∑ j, C (c j) * (X + C 1) ^ d j := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [taylor_apply, mul_comp, C_comp, X_pow_comp]
  have hcoeff : ∀ i < n, (taylor (1 : K) (∑ j, C (c j) * X ^ d j)).coeff i = 0 := by
    intro i hi
    have h := congrFun hc ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
    rw [htaylor, finsetSum_coeff]
    simp only [coeff_C_mul, C_1, coeff_X_add_one_pow]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  obtain ⟨g, hg⟩ := (X_pow_dvd_iff (n := n)).mpr hcoeff
  refine ⟨g.comp ((X : K[X]) - C 1), ?_⟩
  have h := congrArg (fun p ↦ p.comp ((X : K[X]) - C 1)) hg
  simp only [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X,
    mul_comp, pow_comp] at h
  exact h




theorem exists_natDegree_injective {n : ℕ} {ψ : Fin n → K[X]} (hψ : LinearIndependent K ψ) :
    ∃ g : Fin n → K[X], (∀ i, g i ∈ Submodule.span K (Set.range ψ)) ∧ (∀ i, g i ≠ 0) ∧
      Function.Injective fun i ↦ (g i).natDegree := by
  classical
  set V : Submodule K K[X] := Submodule.span K (Set.range ψ) with hV
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ f ∈ V, f.natDegree ≤ B := by
    refine ⟨Finset.univ.sup fun j ↦ (ψ j).natDegree, fun f hf ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hf
    refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    rw [smul_eq_C_mul]
    exact (natDegree_C_mul_le _ _).trans
      (Finset.le_sup (f := fun j ↦ (ψ j).natDegree) (Finset.mem_univ j))
  set D : Finset ℕ := (Finset.range (B + 1)).filter
    (fun m ↦ ∃ f ∈ V, f ≠ 0 ∧ f.natDegree = m) with hD
  have hex : ∀ m : ℕ, ∃ f : K[X], m ∈ D → (f ∈ V ∧ f ≠ 0 ∧ f.natDegree = m) := by
    intro m
    by_cases hm : m ∈ D
    · obtain ⟨f, hf1, hf2, hf3⟩ := (Finset.mem_filter.mp hm).2
      exact ⟨f, fun _ ↦ ⟨hf1, hf2, hf3⟩⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose g hg using hex
  have hmemD : ∀ f ∈ V, f ≠ 0 → f.natDegree ∈ D := fun f hf hf0 ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB f hf)), f, hf, hf0, rfl⟩
  have hspan : ∀ m : ℕ, ∀ f ∈ V, f.natDegree = m → f ∈ Submodule.span K (g '' ↑D) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro f hf hfdeg
      rcases eq_or_ne f 0 with rfl | hf0
      · exact Submodule.zero_mem _
      have hmD : m ∈ D := hfdeg ▸ hmemD f hf hf0
      obtain ⟨hgV, hg0, hgdeg⟩ := hg m hmD
      set c : K := f.leadingCoeff / (g m).leadingCoeff with hc
      have hcne : c ≠ 0 :=
        div_ne_zero (leadingCoeff_ne_zero.mpr hf0) (leadingCoeff_ne_zero.mpr hg0)
      have hmem : C c * g m ∈ Submodule.span K (g '' ↑D) := by
        rw [← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hmD, rfl⟩)
      have hCmemV : C c * g m ∈ V := by
        rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hgV
      have hdeg : (f - C c * g m).degree < f.degree := by
        refine degree_sub_lt_left ?_ hf0 ?_
        · rw [degree_C_mul hcne, degree_eq_natDegree hf0, degree_eq_natDegree hg0, hfdeg, hgdeg]
        · rw [leadingCoeff_mul, leadingCoeff_C, hc,
            div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hg0)]
      rcases eq_or_ne (f - C c * g m) 0 with h0 | h0
      · rw [sub_eq_zero] at h0
        exact h0 ▸ hmem
      · have hlt : (f - C c * g m).natDegree < m := by
          have h := natDegree_lt_natDegree h0 hdeg
          rwa [hfdeg] at h
        have hsub := ih _ hlt (f - C c * g m) (Submodule.sub_mem _ hf hCmemV) rfl
        have hfeq : f = (f - C c * g m) + C c * g m := by ring
        rw [hfeq]
        exact Submodule.add_mem _ hsub hmem
  have hcard : n ≤ D.card := by
    have h1 : Module.finrank K V = n := by
      rw [hV, finrank_span_eq_card hψ, Fintype.card_fin]
    have : FiniteDimensional K (Submodule.span K ((D.image g : Finset K[X]) : Set K[X])) :=
      FiniteDimensional.span_of_finite _ (Finset.finite_toSet _)
    have h2 : V ≤ Submodule.span K ((D.image g : Finset K[X]) : Set K[X]) := by
      intro f hf
      refine Submodule.span_mono ?_ (hspan _ f hf rfl)
      rintro x ⟨m, hm, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
    calc n = Module.finrank K V := h1.symm
      _ ≤ Module.finrank K (Submodule.span K ((D.image g : Finset K[X]) : Set K[X])) :=
          Submodule.finrank_mono h2
      _ ≤ (D.image g).card := finrank_span_finset_le_card _
      _ ≤ D.card := Finset.card_image_le
  obtain ⟨t, htD, htcard⟩ := Finset.exists_subset_card_eq hcard
  have hmem : ∀ i : Fin n, ((t.orderIsoOfFin htcard i : ℕ)) ∈ D :=
    fun i ↦ htD (t.orderIsoOfFin htcard i).2
  refine ⟨fun i ↦ g (t.orderIsoOfFin htcard i), fun i ↦ (hg _ (hmem i)).1,
    fun i ↦ (hg _ (hmem i)).2.1, fun i₁ i₂ h ↦ ?_⟩
  have h1 := (hg _ (hmem i₁)).2.2
  have h2 := (hg _ (hmem i₂)).2.2
  exact (t.orderIsoOfFin htcard).injective (Subtype.ext (by rw [← h1, ← h2]; exact h))




theorem coeff_prod_hasseDeriv {n : ℕ} (g : Fin n → K[X]) (τ : Equiv.Perm (Fin n)) :
    (∏ i, hasseDeriv (τ i : ℕ) (g i)).coeff ((∑ i, (g i).natDegree) - ∑ i : Fin n, (i : ℕ))
      = (∏ i, (g i).leadingCoeff) * ∏ i, (((g i).natDegree.choose (τ i : ℕ) : ℕ) : K) := by
  classical
  by_cases hgood : ∀ i, (τ i : ℕ) ≤ (g i).natDegree
  · have hsum : ∑ i, ((g i).natDegree - (τ i : ℕ))
        = (∑ i, (g i).natDegree) - ∑ i : Fin n, (i : ℕ) := by
      have h1 : (∑ i, ((g i).natDegree - (τ i : ℕ))) + ∑ i, ((τ i : ℕ))
          = ∑ i, (g i).natDegree := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hgood i)
      have h2 : ∑ i, ((τ i : ℕ)) = ∑ i : Fin n, (i : ℕ) := Equiv.sum_comp τ fun i ↦ (i : ℕ)
      omega
    rw [← hsum, coeff_prod_of_natDegree_le' _ _ _ fun i _ ↦ natDegree_hasseDeriv_le _ _,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hasseDeriv_coeff, Nat.sub_add_cancel (hgood i), coeff_natDegree, mul_comm]
  · simp only [not_forall, not_le] at hgood
    obtain ⟨i₀, hi₀⟩ := hgood
    have h1 : hasseDeriv (τ i₀ : ℕ) (g i₀) = 0 := hasseDeriv_eq_zero_of_lt_natDegree _ _ hi₀
    have h2 : (((g i₀).natDegree.choose (τ i₀ : ℕ) : ℕ) : K) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hi₀, Nat.cast_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h1, coeff_zero,
      show (∏ i, (((g i).natDegree.choose (τ i : ℕ) : ℕ) : K)) = 0 from
        Finset.prod_eq_zero (Finset.mem_univ i₀) h2, mul_zero]


theorem coeff_hasseWronskianDet {n : ℕ} (g : Fin n → K[X]) :
    (hasseWronskianDet g).coeff ((∑ i, (g i).natDegree) - ∑ i : Fin n, (i : ℕ))
      = (∏ i, (g i).leadingCoeff)
        * (Matrix.of fun (i j : Fin n) ↦ (((g j).natDegree.choose (i : ℕ) : ℕ) : K)).det := by
  classical
  rw [hasseWronskianDet, Matrix.det_apply', finsetSum_coeff, Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hc : ((Equiv.Perm.sign τ : ℤ) : K[X]) = C ((Equiv.Perm.sign τ : ℤ) : K) := by simp
  simp only [hasseWronskianMatrix, Matrix.of_apply]
  rw [hc, coeff_C_mul, coeff_prod_hasseDeriv]
  ring




theorem hasseWronskianDet_ne_zero [CharZero K] {n : ℕ} {ψ : Fin n → K[X]}
    (hψ : LinearIndependent K ψ) : hasseWronskianDet ψ ≠ 0 := by
  classical
  obtain ⟨g, hgV, hg0, hginj⟩ := exists_natDegree_injective hψ
  have hgdet : hasseWronskianDet g ≠ 0 := by
    intro h
    have hco := coeff_hasseWronskianDet g
    rw [h, coeff_zero] at hco
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ leadingCoeff_ne_zero.mpr (hg0 i))
      (det_choose_ne_zero hginj) hco.symm
  choose M hM using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hgV i)
  have hmat : hasseWronskianMatrix g
      = hasseWronskianMatrix ψ * Matrix.of fun k i ↦ C (M i k) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [hasseWronskianMatrix_apply, ← hM j, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hasseWronskianMatrix_apply, Matrix.of_apply, map_smul, smul_eq_C_mul, mul_comm]
  intro h
  refine hgdet ?_
  rw [hasseWronskianDet, hmat, Matrix.det_mul, ← hasseWronskianDet, h, zero_mul]















end Polynomial

end

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/GeneralizedWronskian.lean
section




section

noncomputable section

namespace Finsupp


theorem exists_weight_injOn {σ : Type*} (T : Finset (σ →₀ ℕ)) :
    ∃ e : σ → ℕ, ∀ μ ∈ T, ∀ ν ∈ T, weight e μ = weight e ν → μ = ν := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Finset σ, V = T.biUnion fun μ ↦ μ.support := ⟨_, rfl⟩
  have hsupp : ∀ μ ∈ T, ∀ t : σ, t ∉ V → μ t = 0 := by
    intro μ hμ t ht
    by_contra hc
    exact ht (hV ▸ Finset.mem_biUnion.mpr ⟨μ, hμ, Finsupp.mem_support_iff.mpr hc⟩)
  obtain ⟨ι, hι⟩ : ∃ ι : σ → ℕ,
      ∀ t₁ ∈ V, ∀ t₂ ∈ V, ι t₁ = ι t₂ → t₁ = t₂ := by
    refine ⟨fun t ↦ if h : t ∈ V then ((Fintype.equivFin V) ⟨t, h⟩ : ℕ) else 0,
      fun t₁ h₁ t₂ h₂ h ↦ ?_⟩
    simp only [h₁, h₂, dite_true] at h
    exact congrArg Subtype.val ((Fintype.equivFin V).injective (Fin.val_injective h))
  obtain ⟨P, hP⟩ : ∃ P : (σ →₀ ℕ) → (σ →₀ ℕ) → Polynomial ℤ, P = fun μ ν ↦
      ∑ t ∈ V, Polynomial.C ((μ t : ℤ) - (ν t : ℤ)) * Polynomial.X ^ ι t := ⟨_, rfl⟩
  have hcoeff : ∀ μ ν : σ →₀ ℕ, ∀ t ∈ V, (P μ ν).coeff (ι t) = (μ t : ℤ) - (ν t : ℤ) := by
    intro μ ν t ht
    rw [hP]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single t (fun b hb hbt ↦ ?_) fun h ↦ absurd ht h]
    · simp
    · have hne : ι t ≠ ι b := fun h ↦ hbt (hι b hb t ht h.symm)
      simp [hne]
  have hPne : ∀ μ ∈ T, ∀ ν ∈ T, μ ≠ ν → P μ ν ≠ 0 := by
    intro μ hμ ν hν hne h
    refine hne (Finsupp.ext fun t ↦ ?_)
    by_cases ht : t ∈ V
    · have hc := hcoeff μ ν t ht
      rw [h, Polynomial.coeff_zero] at hc
      omega
    · rw [hsupp μ hμ t ht, hsupp ν hν t ht]
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℤ,
      Q = ∏ p ∈ (T ×ˢ T).filter fun p ↦ p.1 ≠ p.2, P p.1 p.2 := ⟨_, rfl⟩
  have hQne : Q ≠ 0 := hQ ▸ Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    exact hPne _ h1 _ h2 hne
  obtain ⟨x, hx⟩ : ∃ x : ℕ, ¬ Q.IsRoot (x : ℤ) := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    refine hQne (Polynomial.eq_zero_of_infinite_isRoot Q ?_)
    exact Set.Infinite.mono (fun y hy ↦ by obtain ⟨m, rfl⟩ := hy; exact hcon m)
      (Set.infinite_range_of_injective fun a b h ↦ Nat.cast_injective h)
  have hw : ∀ μ ∈ T, ((weight (fun t ↦ x ^ ι t) μ : ℕ) : ℤ)
      = ∑ t ∈ V, (μ t : ℤ) * (x : ℤ) ^ ι t := by
    intro μ hμ
    rw [Finsupp.weight_apply, Finsupp.sum]
    push_cast
    refine Finset.sum_subset (fun t ht ↦ hV ▸ Finset.mem_biUnion.mpr ⟨μ, hμ, ht⟩) fun t _ ht ↦ ?_
    rw [Finsupp.notMem_support_iff.mp ht]
    simp
  refine ⟨fun t ↦ x ^ ι t, fun μ hμ ν hν h ↦ ?_⟩
  by_contra hne
  have hdvd : P μ ν ∣ Q :=
    hQ ▸ Finset.dvd_prod_of_mem (fun p ↦ P p.1 p.2)
      (show ((μ, ν) : (σ →₀ ℕ) × (σ →₀ ℕ)) ∈ _ from
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hμ, hν⟩, hne⟩)
  refine hx (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd ?_)
  have hev : (P μ ν).eval (x : ℤ) = ∑ t ∈ V, ((μ t : ℤ) - (ν t : ℤ)) * (x : ℤ) ^ ι t := by
    rw [hP]
    simp [Polynomial.eval_finsetSum]
  rw [hev]
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib, ← hw μ hμ, ← hw ν hν, h, sub_self]

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] {n : ℕ}




def kroneckerHom (e : σ → ℕ) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun s ↦ (Polynomial.X : Polynomial R) ^ e s


def kroneckerShift (e : σ → ℕ) (a : R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun s ↦ (Polynomial.X + Polynomial.C a) ^ e s - Polynomial.C (a ^ e s)

@[simp]
theorem kroneckerHom_X (e : σ → ℕ) (s : σ) :
    kroneckerHom (R := R) e (X s) = Polynomial.X ^ e s := aeval_X _ _

-- Not a `simp` lemma: `simp` proves it from `algHom_C` and `Polynomial.algebraMap_eq`.
theorem kroneckerShift_C (e : σ → ℕ) (a r : R) :
    kroneckerShift e a (C r) = Polynomial.C r := by
  rw [kroneckerShift, aeval_C, Polynomial.algebraMap_eq]


theorem kroneckerHom_monomial (e : σ → ℕ) (μ : σ →₀ ℕ) (a : R) :
    kroneckerHom e (monomial μ a)
      = Polynomial.C a * Polynomial.X ^ Finsupp.weight e μ := by
  rw [kroneckerHom, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [← pow_mul, smul_eq_mul, mul_comm]


theorem eq_zero_of_kroneckerHom_eq_zero {e : σ → ℕ} {T : Finset (σ →₀ ℕ)}
    (hT : ∀ μ ∈ T, ∀ ν ∈ T, Finsupp.weight e μ = Finsupp.weight e ν → μ = ν)
    {f : MvPolynomial σ R} (hf : f.support ⊆ T) (h : kroneckerHom e f = 0) : f = 0 := by
  classical
  by_contra h0
  obtain ⟨ν, hν⟩ := support_nonempty.mpr h0
  have hcoeff : (kroneckerHom e f).coeff (Finsupp.weight e ν) = f.coeff ν := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single ν (fun μ hμ hne ↦ ?_) fun h ↦ absurd hν h]
    · rw [kroneckerHom_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    · have hw : Finsupp.weight e ν ≠ Finsupp.weight e μ := fun hw ↦
        hne (hT μ (hf hμ) ν (hf hν) hw.symm)
      rw [kroneckerHom_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hw]
  rw [h, Polynomial.coeff_zero] at hcoeff
  exact mem_support_iff.mp hν hcoeff.symm


theorem linearIndependent_kroneckerHom {K : Type*} [Field K] {e : σ → ℕ} {T : Finset (σ →₀ ℕ)}
    (hT : ∀ μ ∈ T, ∀ ν ∈ T, Finsupp.weight e μ = Finsupp.weight e ν → μ = ν)
    {φ : Fin n → MvPolynomial σ K} (hsupp : ∀ j, (φ j).support ⊆ T)
    (hφ : LinearIndependent K φ) : LinearIndependent K fun j ↦ kroneckerHom e (φ j) := by
  classical
  rw [Fintype.linearIndependent_iff] at hφ ⊢
  intro c hc
  refine hφ c (eq_zero_of_kroneckerHom_eq_zero hT (fun μ hμ ↦ ?_) ?_)
  · by_contra hnot
    refine mem_support_iff.mp hμ ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_eq_C_mul, coeff_C_mul, notMem_support_iff.mp fun h ↦ hnot (hsupp j h), mul_zero]
  · rw [map_sum]
    simpa using hc




theorem kroneckerShift_taylorAt (e : σ → ℕ) (a : R) (f : MvPolynomial σ R) :
    kroneckerShift e a (taylorAt (fun s ↦ a ^ e s) f)
      = Polynomial.taylor a (kroneckerHom e f) := by
  have h : (kroneckerShift e a).comp (taylorAt fun s ↦ a ^ e s)
      = (Polynomial.aeval (Polynomial.X + Polynomial.C a)).comp (kroneckerHom (R := R) e) := by
    refine algHom_ext fun s ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, taylorAt_X, map_add, kroneckerShift_C,
      kroneckerShift, aeval_X, sub_add_cancel, kroneckerHom_X, map_pow, Polynomial.aeval_X]
  rw [Polynomial.taylor_apply, Polynomial.comp_eq_aeval, ← AlgHom.comp_apply, h,
    AlgHom.comp_apply]


theorem coeff_kroneckerShift_monomial_eq_zero (e : σ → ℕ) (a : R) (ν : σ →₀ ℕ) {i : ℕ}
    (hi : i < ν.degree) : (kroneckerShift e a (monomial ν (1 : R))).coeff i = 0 := by
  refine Polynomial.X_pow_dvd_iff.mp ?_ i hi
  rw [kroneckerShift, aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun s _ ↦ pow_dvd_pow_of_dvd ?_ _
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  simp


theorem eval_hasseDeriv_kroneckerHom (e : σ → ℕ) (a : R) (f : MvPolynomial σ R)
    (s : Finset (σ →₀ ℕ)) (hs : (taylorAt (fun t ↦ a ^ e t) f).support ⊆ s) (i : ℕ) :
    Polynomial.eval a (Polynomial.hasseDeriv i (kroneckerHom e f))
      = ∑ ν ∈ s.filter fun ν ↦ ν.degree ≤ i,
          (kroneckerShift e a (monomial ν (1 : R))).coeff i
            * eval (fun t ↦ a ^ e t) (hasseDeriv ν f) := by
  classical
  rw [Finset.sum_filter_of_ne fun ν _ hne ↦ ?_]
  · rw [← Polynomial.taylor_coeff, ← kroneckerShift_taylorAt]
    conv_lhs => rw [show taylorAt (fun t ↦ a ^ e t) f
      = ∑ ν ∈ s, monomial ν ((taylorAt (fun t ↦ a ^ e t) f).coeff ν) from
        ((taylorAt (fun t ↦ a ^ e t) f).as_sum).trans
          (Finset.sum_subset hs fun ν _ hν ↦ by
            rw [notMem_support_iff.mp hν, monomial_zero])]
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← coeff_taylorAt, show (monomial ν ((taylorAt (fun t ↦ a ^ e t) f).coeff ν) :
        MvPolynomial σ R) = C ((taylorAt (fun t ↦ a ^ e t) f).coeff ν) * monomial ν 1 from by
      rw [C_mul_monomial, mul_one], map_mul, kroneckerShift_C, Polynomial.coeff_C_mul, mul_comm]
  · by_contra hdeg
    exact hne (by rw [coeff_kroneckerShift_monomial_eq_zero e a ν (by omega), zero_mul])




def genWronskianMatrix (μ : Fin n → (σ →₀ ℕ)) (φ : Fin n → MvPolynomial σ R) :
    Matrix (Fin n) (Fin n) (MvPolynomial σ R) := .of fun i j ↦ hasseDeriv (μ i) (φ j)


def genWronskian (μ : Fin n → (σ →₀ ℕ)) (φ : Fin n → MvPolynomial σ R) : MvPolynomial σ R :=
  (genWronskianMatrix μ φ).det






theorem exists_genWronskian_ne_zero {K : Type*} [Field K] [CharZero K]
    {φ : Fin n → MvPolynomial σ K} (hφ : LinearIndependent K φ) :
    ∃ μ : Fin n → (σ →₀ ℕ), (∀ i, (μ i).degree ≤ (i : ℕ)) ∧ genWronskian μ φ ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := Finsupp.exists_weight_injOn (Finset.univ.biUnion fun j ↦ (φ j).support)
  have hsupp : ∀ j, (φ j).support ⊆ Finset.univ.biUnion fun j ↦ (φ j).support :=
    fun j μ hμ ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hμ⟩
  have hW := Polynomial.hasseWronskianDet_ne_zero (linearIndependent_kroneckerHom he hsupp hφ)
  obtain ⟨a, ha⟩ : ∃ a : K, Polynomial.eval a
      (Polynomial.hasseWronskianDet fun j ↦ kroneckerHom e (φ j)) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    refine hW (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
    have huniv : {x : K | (Polynomial.hasseWronskianDet fun j ↦ kroneckerHom e (φ j)).IsRoot x}
        = Set.univ := Set.eq_univ_of_forall fun x ↦ hcon x
    rw [huniv]
    exact Set.infinite_univ
  obtain ⟨S, hS⟩ : ∃ S : Finset (σ →₀ ℕ),
      S = Finset.univ.biUnion fun j ↦ (taylorAt (fun t ↦ a ^ e t) (φ j)).support := ⟨_, rfl⟩
  obtain ⟨Sf, hSf⟩ : ∃ Sf : Fin n → Finset (σ →₀ ℕ),
      Sf = fun (i : Fin n) ↦ S.filter fun ν ↦ ν.degree ≤ (i : ℕ) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin n → (σ →₀ ℕ) → K,
      lam = fun (i : Fin n) ν ↦ (kroneckerShift e a (monomial ν (1 : K))).coeff (i : ℕ) :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : (σ →₀ ℕ) → (Fin n → K),
      v = fun ν j ↦ eval (fun t ↦ a ^ e t) (hasseDeriv ν (φ j)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin n) (Fin n) K, A = (Polynomial.hasseWronskianMatrix
      fun j ↦ kroneckerHom e (φ j)).map (Polynomial.evalRingHom a) := ⟨_, rfl⟩
  have hAdet : A.det ≠ 0 := by
    rw [hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ha
  have hrows : (fun i ↦ A i) = fun i ↦ ∑ ν ∈ Sf i, lam i ν • v ν := by
    funext i
    funext j
    rw [hA]
    simp only [Matrix.map_apply, Polynomial.hasseWronskianMatrix_apply,
      Polynomial.coe_evalRingHom]
    rw [eval_hasseDeriv_kroneckerHom e a (φ j) S (hS ▸ fun ν hν ↦
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hν⟩) (i : ℕ)]
    rw [hSf, hlam, hv, Finset.sum_apply]
    rfl
  have hexp : A.det = ∑ p ∈ Fintype.piFinset Sf,
      (∏ i, lam i (p i)) * (Matrix.of fun i j ↦ v (p i) j).det := by
    calc A.det
        = Matrix.detRowAlternating.toMultilinearMap (fun i ↦ ∑ ν ∈ Sf i, lam i ν • v ν) := by
          rw [← hrows]; rfl
      _ = ∑ p ∈ Fintype.piFinset Sf,
            Matrix.detRowAlternating.toMultilinearMap (fun i ↦ lam i (p i) • v (p i)) :=
          MultilinearMap.map_sum_finset _ _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [MultilinearMap.map_smul_univ]
          rfl
  rw [hexp] at hAdet
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAdet
  refine ⟨p, fun i ↦ ?_, fun hz ↦ right_ne_zero_of_mul hpne ?_⟩
  · rw [hSf] at hp
    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2
  · have hmat : (Matrix.of fun i j ↦ v (p i) j)
        = (genWronskianMatrix p φ).map (eval fun t ↦ a ^ e t) := by
      refine Matrix.ext fun i j ↦ ?_
      rw [hv]
      rfl
    rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← genWronskian, hz, map_zero]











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

-- Source module DiophantineApproximation/RothDecomposition.lean
section




section

noncomputable section

open Finset Finsupp Function



namespace Module

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]


theorem exists_basis_repr {n : ℕ} (c : Fin n → M) :
    ∃ (p : ℕ) (f : Fin p → M) (a : Fin n → Fin p → K),
      p ≤ n ∧ LinearIndependent K f ∧ (∀ k, c k = ∑ l, a k l • f l) ∧
      ∀ lam : Fin p → K, (∀ k, ∑ l, lam l * a k l = 0) → lam = 0 := by
  classical
  set W := Submodule.span K (Set.range c) with hW
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range c)
  set p := Module.finrank K W with hp
  set b : Module.Basis (Fin p) K W := Module.finBasis K W with hb
  set c' : Fin n → W := fun k ↦ ⟨c k, Submodule.subset_span ⟨k, rfl⟩⟩ with hc'
  have hspan : Submodule.span K (Set.range c') = ⊤ := by
    refine Submodule.map_injective_of_injective W.injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_subtype_top]
    congr 1
    rw [← Set.range_comp]
    rfl
  refine ⟨p, fun l ↦ (b l : M), fun k l ↦ b.repr (c' k) l,
    le_of_le_of_eq (finrank_range_le_card c) (Fintype.card_fin n),
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W), fun k ↦ ?_, fun lam hlam ↦ ?_⟩
  · have := congrArg (W.subtype) (b.sum_repr (c' k))
    rw [map_sum] at this
    simpa using this.symm
  · set ψ : W →ₗ[K] K := (Finsupp.linearCombination K lam).comp b.repr.toLinearMap with hψ
    have hker : ∀ k, c' k ∈ LinearMap.ker ψ := by
      intro k
      simp only [LinearMap.mem_ker, hψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Finsupp.linearCombination_apply]
      rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul K (lam i))]
      simp only [smul_eq_mul]
      simpa [mul_comm] using hlam k
    have htop : LinearMap.ker ψ = ⊤ :=
      top_le_iff.mp (hspan ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hker))
    funext l
    have hbl : ψ (b l) = lam l := by
      simp [hψ, Module.Basis.repr_self, Finsupp.linearCombination_single]
    rw [← hbl]
    exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)

end Module

namespace MvPolynomial

variable {K : Type*} [Field K] {m : ℕ}


def lastVar (m : ℕ) : Fin 1 → Fin (m + 1) := fun _ ↦ 0

theorem lastVar_injective (m : ℕ) : Injective (lastVar m) :=
  fun a b _ ↦ Subsingleton.elim a b

@[simp]
theorem lastVar_apply (m : ℕ) (i : Fin 1) : lastVar m i = 0 := rfl

theorem range_lastVar (m : ℕ) : Set.range (lastVar m) = {0} := by
  ext j
  exact ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨0, h ▸ rfl⟩⟩

theorem notMem_range_lastVar {j : Fin (m + 1)} (hj : j ≠ 0) : j ∉ Set.range (lastVar m) := by
  rw [range_lastVar]
  simpa using hj

theorem zero_notMem_range_succ : (0 : Fin (m + 1)) ∉ Set.range (Fin.succ : Fin m → Fin (m + 1)) :=
  fun ⟨i, hi⟩ ↦ absurd hi (Fin.succ_ne_zero i)



section Decomposition


theorem finSuccEquiv_rename_succ (q : MvPolynomial (Fin m) K) :
    finSuccEquiv K m (rename Fin.succ q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C r => rw [rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | mul_X a j ha => rw [map_mul, rename_X, map_mul, ha, finSuccEquiv_X_succ, ← map_mul]


theorem eq_sum_rename_succ_mul_pow (P : MvPolynomial (Fin (m + 1)) K) (N : ℕ)
    (hN : (finSuccEquiv K m P).natDegree < N + 1) :
    P = ∑ k ∈ Finset.range (N + 1),
      rename Fin.succ ((finSuccEquiv K m P).coeff k)
        * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ k := by
  refine (finSuccEquiv K m).injective ?_
  rw [map_sum]
  simp only [map_mul, map_pow, finSuccEquiv_rename_succ, finSuccEquiv_X_zero]
  simp only [Polynomial.C_mul_X_pow_eq_monomial]
  exact Polynomial.as_sum_range' _ _ hN


theorem rename_lastVar_monomial (k : ℕ) (x : K) :
    rename (lastVar m) (monomial (Finsupp.single 0 k) x : MvPolynomial (Fin 1) K)
      = C x * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ k := by
  rw [rename_monomial, Finsupp.mapDomain_single, lastVar_apply, monomial_eq,
    Finsupp.prod_single_index (by rw [pow_zero])]


theorem coeff_sum_monomial_single {n : ℕ} (u : Fin n → K) (k : Fin n) :
    (∑ j : Fin n, monomial (Finsupp.single (0 : Fin 1) (j : ℕ)) (u j)).coeff
        (Finsupp.single 0 (k : ℕ)) = u k := by
  classical
  rw [coeff_sum, Finset.sum_eq_single k]
  · rw [coeff_monomial, if_pos rfl]
  · intro j _ hj
    refine (coeff_monomial _ _ _).trans (if_neg fun h ↦ hj ?_)
    exact Fin.val_injective (Finsupp.single_injective 0 h)
  · intro h
    exact absurd (Finset.mem_univ k) h


theorem exists_tensor_decomposition {P : MvPolynomial (Fin (m + 1)) K} (hP : P ≠ 0) :
    ∃ (p : ℕ) (f : Fin p → MvPolynomial (Fin m) K) (g : Fin p → MvPolynomial (Fin 1) K),
      0 < p ∧ p ≤ P.degreeOf 0 + 1 ∧ LinearIndependent K f ∧ LinearIndependent K g ∧
      P = ∑ l, rename Fin.succ (f l) * rename (lastVar m) (g l) := by
  classical
  obtain ⟨p, f, a, hple, hf, hrepr, hnd⟩ := Module.exists_basis_repr (K := K)
    (fun k : Fin (P.degreeOf 0 + 1) ↦ (finSuccEquiv K m P).coeff (k : ℕ))
  set g : Fin p → MvPolynomial (Fin 1) K :=
    fun l ↦ ∑ k : Fin (P.degreeOf 0 + 1), monomial (Finsupp.single 0 (k : ℕ)) (a k l) with hg
  have hgrename : ∀ l, rename (lastVar m) (g l)
      = ∑ k : Fin (P.degreeOf 0 + 1),
        C (a k l) * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ (k : ℕ) := by
    intro l
    rw [hg, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ rename_lastVar_monomial _ _
  have hdecomp : P = ∑ l, rename Fin.succ (f l) * rename (lastVar m) (g l) := by
    rw [eq_sum_rename_succ_mul_pow P (P.degreeOf 0) (by rw [natDegree_finSuccEquiv]; omega),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ rename Fin.succ ((finSuccEquiv K m P).coeff k)
        * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ k)]
    simp only [hgrename, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hrepr k, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, MvPolynomial.smul_eq_C_mul]
    ring
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      exact absurd (by simpa using hdecomp) hP
    · exact h
  refine ⟨p, f, g, hp0, hple, hf, ?_, hdecomp⟩
  refine Fintype.linearIndependent_iff.mpr fun lam hlam ↦ ?_
  have hcoeff : ∀ k : Fin (P.degreeOf 0 + 1), ∑ l, lam l * a k l = 0 := by
    intro k
    have := congrArg (fun Q : MvPolynomial (Fin 1) K ↦ Q.coeff (Finsupp.single 0 (k : ℕ))) hlam
    simp only [coeff_sum, coeff_smul, smul_eq_mul] at this
    have h2 : ∑ l, lam l * (g l).coeff (Finsupp.single 0 (k : ℕ)) = 0 := by simpa using this
    rw [← h2]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hg, coeff_sum_monomial_single]
  exact congrFun (hnd lam hcoeff)

end Decomposition



section Determinant


theorem mapDomain_succ_apply_zero (ρ : Fin m →₀ ℕ) :
    (ρ.mapDomain (Fin.succ : Fin m → Fin (m + 1))) 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ zero_notMem_range_succ

theorem mapDomain_lastVar_apply_ne (τ : Fin 1 →₀ ℕ) {j : Fin (m + 1)} (hj : j ≠ 0) :
    (τ.mapDomain (lastVar m)) j = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (notMem_range_lastVar hj)


theorem hasseDeriv_rename_mul_eq_zero_of_ne {ρ : Fin m →₀ ℕ} {τ : Fin 1 →₀ ℕ}
    (u : MvPolynomial (Fin m) K) (w : MvPolynomial (Fin 1) K) {x y : Fin (m + 1) →₀ ℕ}
    (hxy : x + y = ρ.mapDomain Fin.succ + τ.mapDomain (lastVar m))
    (hne : (x, y) ≠ (ρ.mapDomain Fin.succ, τ.mapDomain (lastVar m))) :
    hasseDeriv x (rename Fin.succ u) * hasseDeriv y (rename (lastVar m) w) = 0 := by
  by_cases hx0 : x 0 = 0
  swap
  · rw [hasseDeriv_rename_eq_zero hx0 zero_notMem_range_succ, zero_mul]
  by_cases hy : ∃ j, j ≠ 0 ∧ y j ≠ 0
  · obtain ⟨j, hj, hyj⟩ := hy
    rw [hasseDeriv_rename_eq_zero hyj (notMem_range_lastVar hj), mul_zero]
  · refine absurd ?_ hne
    push Not at hy
    have hyt : y = τ.mapDomain (lastVar m) := by
      refine Finsupp.ext fun j ↦ ?_
      rcases eq_or_ne j 0 with rfl | hj
      · have h0 : x 0 + y 0 = (ρ.mapDomain Fin.succ) 0 + (τ.mapDomain (lastVar m)) 0 := by
          rw [← Finsupp.add_apply, ← Finsupp.add_apply, hxy]
        rw [hx0, mapDomain_succ_apply_zero] at h0
        omega
      · rw [hy j hj, mapDomain_lastVar_apply_ne τ hj]
    exact Prod.ext (add_right_cancel (hxy.trans (by rw [hyt]))) hyt


theorem hasseDeriv_add_rename_mul (ρ : Fin m →₀ ℕ) (τ : Fin 1 →₀ ℕ)
    (u : MvPolynomial (Fin m) K) (w : MvPolynomial (Fin 1) K) :
    hasseDeriv (ρ.mapDomain Fin.succ + τ.mapDomain (lastVar m))
        (rename Fin.succ u * rename (lastVar m) w)
      = rename Fin.succ (hasseDeriv ρ u) * rename (lastVar m) (hasseDeriv τ w) := by
  rw [hasseDeriv_mul]
  have hmem : (ρ.mapDomain Fin.succ, τ.mapDomain (lastVar m))
      ∈ Finset.antidiagonal (ρ.mapDomain Fin.succ + τ.mapDomain (lastVar m)) :=
    Finset.mem_antidiagonal.mpr rfl
  refine (Finset.sum_eq_single_of_mem _ hmem ?_).trans ?_
  · rintro ⟨x, y⟩ hxy hne
    exact hasseDeriv_rename_mul_eq_zero_of_ne u w (Finset.mem_antidiagonal.mp hxy) hne
  · rw [hasseDeriv_rename (Fin.succ_injective m), hasseDeriv_rename (lastVar_injective m)]


def hasseDerivMatrix {p : ℕ} (μ : Fin p → (Fin m →₀ ℕ)) (ν : Fin p → (Fin 1 →₀ ℕ))
    (P : MvPolynomial (Fin (m + 1)) K) :
    Matrix (Fin p) (Fin p) (MvPolynomial (Fin (m + 1)) K) :=
  .of fun i j ↦ hasseDeriv ((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar m)) P

@[simp]
theorem hasseDerivMatrix_apply {p : ℕ} (μ : Fin p → (Fin m →₀ ℕ)) (ν : Fin p → (Fin 1 →₀ ℕ))
    (P : MvPolynomial (Fin (m + 1)) K) (i j : Fin p) :
    hasseDerivMatrix μ ν P i j
      = hasseDeriv ((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar m)) P := rfl


theorem det_hasseDerivMatrix {p : ℕ} {P : MvPolynomial (Fin (m + 1)) K}
    (f : Fin p → MvPolynomial (Fin m) K) (g : Fin p → MvPolynomial (Fin 1) K)
    (hP : P = ∑ l, rename Fin.succ (f l) * rename (lastVar m) (g l))
    (μ : Fin p → (Fin m →₀ ℕ)) (ν : Fin p → (Fin 1 →₀ ℕ)) :
    (hasseDerivMatrix μ ν P).det
      = rename Fin.succ (genWronskian μ f) * rename (lastVar m) (genWronskian ν g) := by
  have hmat : hasseDerivMatrix μ ν P
      = (genWronskianMatrix μ f).map (rename Fin.succ)
        * Matrix.transpose ((genWronskianMatrix ν g).map (rename (lastVar m))) := by
    ext i j
    have hij : hasseDerivMatrix μ ν P i j
        = ∑ l, rename Fin.succ (hasseDeriv (μ i) (f l))
            * rename (lastVar m) (hasseDeriv (ν j) (g l)) := by
      rw [hasseDerivMatrix_apply, hP, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ hasseDeriv_add_rename_mul _ _ _ _
    rw [hij, Matrix.mul_apply]
    rfl
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, genWronskian, genWronskian,
    AlgHom.map_det, AlgHom.map_det]
  rfl

end Determinant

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

-- Source module DiophantineApproximation/PolynomialDeterminantHeight.lean
section




section

open Finset Height AdmissibleAbsValues

namespace MvPolynomial



section Support

variable {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R]


theorem card_support_le_prod {d : σ → ℕ} {P : MvPolynomial σ R} (h : ∀ j, P.degreeOf j ≤ d j) :
    #P.support ≤ ∏ j, (d j + 1) := by
  classical
  have hsub : P.support ⊆ Finset.image (boxMonomial d) Finset.univ := fun ν hν ↦ by
    obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support h hν
    exact Finset.mem_image.mpr ⟨I, Finset.mem_univ I, rfl⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_image_le) ?_)
  rw [Finset.card_univ, Fintype.card_pi]
  simp


theorem card_support_le_two_pow {d : σ → ℕ} {P : MvPolynomial σ R} (h : ∀ j, P.degreeOf j ≤ d j) :
    #P.support ≤ 2 ^ ∑ j, d j := by
  refine le_trans (card_support_le_prod h) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun j _ ↦ Nat.lt_two_pow_self

end Support



section Local

variable {K : Type*} [Field K] {σ ι : Type*} {v : AbsoluteValue K ℝ}


theorem bddAbove_range_coeff (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) :
    BddAbove (Set.range fun ν ↦ v (P.coeff ν)) :=
  Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v


theorem le_iSup_coeff (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) (ν : σ →₀ ℕ) :
    v (P.coeff ν) ≤ ⨆ ρ, v (P.coeff ρ) :=
  le_ciSup (bddAbove_range_coeff P v) ν


theorem iSup_coeff_nonneg (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) :
    0 ≤ ⨆ ν, v (P.coeff ν) :=
  Real.iSup_nonneg fun _ ↦ v.nonneg _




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


theorem iSup_coeff_prod_le (s : Finset ι) (f : ι → MvPolynomial σ K) {B C : ℝ} (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hsupp : ∀ a ∈ s, (#(f a).support : ℝ) ≤ B)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∏ a ∈ s, f a).coeff ν)) ≤ (B * C) ^ #s := by
  classical
  induction s using Finset.induction with
  | empty => simpa using le_of_eq (iSup_coeff_one v)
  | insert a s ha ih =>
      have hBC : (0 : ℝ) ≤ B * C := mul_nonneg (le_trans zero_le_one hB) hC
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      refine le_trans (iSup_coeff_mul_le_card_support v (f a) (∏ b ∈ s, f b)) ?_
      refine le_trans (mul_le_mul (le_trans (by exact_mod_cast Nat.cast_le.mpr (min_le_left _ _))
        (hsupp a (Finset.mem_insert_self a s)))
        (mul_le_mul (hf a (Finset.mem_insert_self a s))
          (ih (fun b hb ↦ hsupp b (Finset.mem_insert_of_mem hb))
            fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
          (iSup_coeff_nonneg _ v) hC)
        (mul_nonneg (iSup_coeff_nonneg _ v) (iSup_coeff_nonneg _ v))
        (le_trans zero_le_one hB)) (le_of_eq (by ring)) |>.trans (le_of_eq rfl)


theorem iSup_coeff_prod_le_of_isNonarchimedean (hv : IsNonarchimedean v) (s : Finset ι)
    (f : ι → MvPolynomial σ K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∏ a ∈ s, f a).coeff ν)) ≤ C ^ #s := by
  classical
  induction s using Finset.induction with
  | empty => simpa using le_of_eq (iSup_coeff_one v)
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ',
        iSup_coeff_mul hv]
      exact mul_le_mul (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) (iSup_coeff_nonneg _ v) hC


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



section Det

variable {K : Type*} [Field K] {σ : Type*} {v : AbsoluteValue K ℝ} {n : ℕ}


theorem iSup_coeff_det_le (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K)) {B C : ℝ} (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hsupp : ∀ i j, (#(A i j).support : ℝ) ≤ B)
    (hA : ∀ i j, (⨆ ν, v ((A i j).coeff ν)) ≤ C) :
    (⨆ ν, v (A.det.coeff ν)) ≤ (n.factorial : ℝ) * (B * C) ^ n := by
  classical
  rw [Matrix.det_apply']
  refine le_trans (iSup_coeff_sum_le (C := (B * C) ^ n) _ _ (by positivity) fun τ _ ↦ ?_)
    (le_of_eq ?_)
  · have hprod : (⨆ ν, v ((∏ i, A (τ i) i).coeff ν)) ≤ (B * C) ^ n := by
      simpa using iSup_coeff_prod_le Finset.univ (fun i ↦ A (τ i) i) hB hC
        (fun i _ ↦ hsupp _ _) fun i _ ↦ hA _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> simpa using hprod
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]


theorem iSup_coeff_det_le_of_isNonarchimedean (hv : IsNonarchimedean v)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K)) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, (⨆ ν, v ((A i j).coeff ν)) ≤ C) :
    (⨆ ν, v (A.det.coeff ν)) ≤ C ^ n := by
  classical
  rw [Matrix.det_apply']
  refine iSup_coeff_sum_le_of_isNonarchimedean hv _ _ (by positivity) fun τ _ ↦ ?_
  have hprod : (⨆ ν, v ((∏ i, A (τ i) i).coeff ν)) ≤ C ^ n := by
    simpa using iSup_coeff_prod_le_of_isNonarchimedean hv Finset.univ (fun i ↦ A (τ i) i) hC
      fun i _ ↦ hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> simpa using hprod

variable [AdmissibleAbsValues K]


theorem mulHeight_det_le (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    {P : MvPolynomial σ K} (hP : P ≠ 0) {B C : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hsupp : ∀ i j, (#(A i j).support : ℝ) ≤ B)
    (harch : ∀ v ∈ archAbsVal (K := K), ∀ i j,
      (⨆ ν, v ((A i j).coeff ν)) ≤ C * ⨆ ν, v (P.coeff ν))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ i j,
      (⨆ ν, v ((A i j).coeff ν)) ≤ ⨆ ν, v (P.coeff ν)) :
    A.det.mulHeight ≤ ((n.factorial : ℝ) * (B * C) ^ n) ^ totalWeight K * P.mulHeight ^ n := by
  have hone : (1 : ℝ) ≤ (n.factorial : ℝ) * (B * C) ^ n := by
    have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have h2 : (1 : ℝ) ≤ (B * C) ^ n := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB hC)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  refine mulHeight_le_pow_of_forall_iSup_le hP hone (fun v hv ↦ ?_) fun v hv ↦ ?_
  · refine le_trans (iSup_coeff_det_le A hB
      (mul_nonneg (le_trans zero_le_one hC) (iSup_coeff_nonneg P v)) hsupp (harch v hv))
      (le_of_eq ?_)
    rw [mul_pow]
    ring
  · exact iSup_coeff_det_le_of_isNonarchimedean (AdmissibleAbsValues.isNonarchimedean v hv) A
      (iSup_coeff_nonneg P v) (hnon v hv)

end Det

end MvPolynomial

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/RothDeterminant.lean
section




section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace MvPolynomial



section Degrees

variable {σ R : Type*} [CommRing R]


theorem degreeOf_det_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (j : σ) {D : ℕ}
    (h : ∀ i l, (A i l).degreeOf j ≤ D) : (A.det).degreeOf j ≤ n * D := by
  classical
  rw [Matrix.det_apply']
  refine le_trans (degreeOf_sum_le j _ _) (Finset.sup_le fun τ _ ↦ ?_)
  refine le_trans (degreeOf_mul_le j _ _) ?_
  have hsign : ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R).degreeOf j = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs] <;> simp
  rw [hsign, zero_add]
  refine le_trans (degreeOf_prod_le j _ _) ?_
  calc ∑ i, (A (τ i) i).degreeOf j ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ ↦ h _ _
    _ = n * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable [Fintype σ]


theorem totalDegree_le_sum_degreeOf (P : MvPolynomial σ R) :
    P.totalDegree ≤ ∑ j, P.degreeOf j := by
  rw [totalDegree]
  refine Finset.sup_le fun ν hν ↦ ?_
  have hsum : (ν.sum fun _ e ↦ e) = ∑ j, ν j :=
    Finsupp.sum_of_support_subset ν (Finset.subset_univ _) (fun _ e ↦ e) fun _ _ ↦ rfl
  rw [hsum]
  exact Finset.sum_le_sum fun j _ ↦ degreeOf_le_iff.mp (le_refl (P.degreeOf j)) ν hν

end Degrees



section HeightDet

variable {σ K : Type*} [Fintype σ] [Field K] [AdmissibleAbsValues K]


theorem logHeight_det_hasseDeriv_le {n : ℕ} {d : σ → ℕ} {P : MvPolynomial σ K} (hP : P ≠ 0)
    (hdeg : ∀ j, P.degreeOf j ≤ d j) (ρ : Fin n → Fin n → (σ →₀ ℕ)) :
    (Matrix.of fun i j ↦ hasseDeriv (ρ i j) P).det.logHeight
      ≤ (totalWeight K : ℝ) * (Real.log n.factorial + 2 * (∑ j, (d j : ℝ)) * n * Real.log 2)
        + n * P.logHeight := by
  set D : ℕ := ∑ j, d j with hD
  have hdD : P.totalDegree ≤ D := le_trans (totalDegree_le_sum_degreeOf P)
    (Finset.sum_le_sum fun j _ ↦ hdeg j)
  have hentrydeg : ∀ i j (l : σ), ((Matrix.of fun i j ↦ hasseDeriv (ρ i j) P) i j).degreeOf l
      ≤ d l := fun i j l ↦ le_trans (le_trans (degreeOf_hasseDeriv_le _ _ _)
        (Nat.sub_le _ _)) (hdeg l)
  have hsupp : ∀ i j, (#((Matrix.of fun i j ↦ hasseDeriv (ρ i j) P) i j).support : ℝ)
      ≤ (2 : ℝ) ^ D := by
    intro i j
    exact_mod_cast card_support_le_two_pow (d := d) (hentrydeg i j)
  have hB : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ one_le_two
  have hpowle : (2 : ℝ) ^ P.totalDegree ≤ (2 : ℝ) ^ D :=
    pow_le_pow_right₀ one_le_two hdD
  have hbound := mulHeight_det_le (Matrix.of fun i j ↦ hasseDeriv (ρ i j) P) hP hB hB hsupp
    (fun v _ i j ↦ le_trans (iSup_coeff_hasseDeriv_le v (ρ i j) P)
      (mul_le_mul_of_nonneg_right hpowle (iSup_coeff_nonneg P v)))
    (fun v hv i j ↦ iSup_coeff_hasseDeriv_le_of_isNonarchimedean
      (AdmissibleAbsValues.isNonarchimedean v hv) (ρ i j) P)
  have hC : ((n.factorial : ℝ) * ((2 : ℝ) ^ D * (2 : ℝ) ^ D) ^ n)
      = (n.factorial : ℝ) * (2 : ℝ) ^ (2 * D * n) := by
    rw [← pow_add, ← pow_mul]
    ring_nf
  rw [hC] at hbound
  have hlog := Real.log_le_log (MvPolynomial.mulHeight_pos _) hbound
  rw [← MvPolynomial.logHeight_eq_log_mulHeight,
    Real.log_mul (by positivity) (pow_ne_zero _ (MvPolynomial.mulHeight_ne_zero P)),
    Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    ← MvPolynomial.logHeight_eq_log_mulHeight] at hlog
  refine le_trans hlog (le_of_eq ?_)
  have hDcast : (D : ℝ) = ∑ j, (d j : ℝ) := by rw [hD]; push_cast; ring
  push_cast
  rw [← hDcast]

end HeightDet



section IndexDet

variable {σ R : Type*} [CommRing R] [IsDomain R]


theorem le_index_det {n : ℕ} (d : σ → ℝ) (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) {c : Fin n → ℝ≥0∞}
    (h : ∀ i j, c j ≤ index d α (A i j)) :
    ∑ j, c j ≤ index d α A.det := by
  classical
  rw [Matrix.det_apply']
  refine le_index_sum d hd α _ _ fun τ _ ↦ ?_
  have hsign : index d α (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R) * ∏ i, A (τ i) i)
      = index d α (∏ i, A (τ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
    · rw [hs]
      norm_num
    · rw [hs]
      push_cast
      rw [neg_one_mul, index_neg]
  rw [hsign, index_prod d hd α]
  exact Finset.sum_le_sum fun i _ ↦ h (τ i) i

end IndexDet

end MvPolynomial

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/RothEstimates.lean
section




section

namespace Fin


theorem sum_le_two_mul_last : ∀ {n : ℕ} (D : Fin (n + 1) → ℝ), (∀ j, 0 ≤ D j) →
    (∀ j : Fin n, 2 * D j.castSucc ≤ D j.succ) → ∑ j, D j ≤ 2 * D (Fin.last n) := by
  intro n
  induction n with
  | zero =>
      intro D hnn _
      rw [Fin.sum_univ_one]
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0]
      linarith [hnn (Fin.last 0)]
  | succ n ih =>
      intro D hnn h
      rw [Fin.sum_univ_castSucc]
      have hIH := ih (fun j ↦ D j.castSucc) (fun j ↦ hnn _)
        (fun j ↦ by rw [← Fin.succ_castSucc]; exact h j.castSucc)
      have hlast := h (Fin.last n)
      rw [Fin.succ_last] at hlast
      linarith [hnn (Fin.last (n + 1))]

end Fin

namespace Real


theorem sum_range_cast_id (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring


theorem le_sum_max_sub_div_aux {p e n : ℕ} (hn : n ≤ p) {x : ℝ} :
    (n : ℝ) * x - (n : ℝ) * ((n : ℝ) - 1) / 2 / e
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
  have hstep : ∑ i ∈ Finset.range n, (x - (i : ℕ) / (e : ℝ))
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦ le_max_right 0 _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hn))
      fun i _ _ ↦ le_max_left _ _
  refine le_trans (le_of_eq ?_) hstep
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_range_cast_id]


theorem le_sum_max_sub_div {p e : ℕ} (hp : 0 < p) (hple : p ≤ e + 1) (he : 1 ≤ e) {x : ℝ}
    (hx : 0 ≤ x) :
    (p : ℝ) * min (x / 2) (x ^ 2 / 4)
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
  have hep : (0 : ℝ) < e := by exact_mod_cast he
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp
  have hple' : (p : ℝ) ≤ (e : ℝ) + 1 := by exact_mod_cast hple
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  rcases le_or_gt ((p : ℝ) - 1) (x * e) with hcase | hcase
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hpp.le) ?_
    refine le_trans ?_ (le_sum_max_sub_div_aux (le_refl p) (e := e) (x := x))
    have hd1 : ((p : ℝ) - 1) / e ≤ x := (div_le_iff₀ hep).mpr hcase
    have hd2 : (p : ℝ) * ((p : ℝ) - 1) / 2 / e = (p : ℝ) * (((p : ℝ) - 1) / e) / 2 := by
      field_simp
    rw [hd2]
    have := mul_le_mul_of_nonneg_left hd1 hpp.le
    linarith
  · set N : ℕ := ⌊x * e⌋₊ with hN
    have hfl : (N : ℝ) ≤ x * e := Nat.floor_le (by positivity)
    have hfl' : x * e < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hNp : N + 1 ≤ p := by
      have h1 : (N : ℝ) + 1 < (p : ℝ) := by linarith
      have h2 : N + 1 < p := by exact_mod_cast h1
      omega
    have hkey := le_sum_max_sub_div_aux (n := N + 1) (e := e) hNp (x := x)
    have hkey' : ((N : ℝ) + 1) * x - ((N : ℝ) + 1) * (N : ℝ) / 2 / e
        ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
      refine le_trans (le_of_eq ?_) hkey
      push_cast
      ring
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hpp.le) (le_trans ?_ hkey')
    have h2e : (p : ℝ) ≤ 2 * e := by linarith
    have hNe : (N : ℝ) / e ≤ x := (div_le_iff₀ hep).mpr hfl
    have hA : ((N : ℝ) + 1) * (N : ℝ) / 2 / e = ((N : ℝ) + 1) * ((N : ℝ) / e) / 2 := by
      field_simp
    have hstep1 : ((N : ℝ) + 1) * x / 2
        ≤ ((N : ℝ) + 1) * x - ((N : ℝ) + 1) * (N : ℝ) / 2 / e := by
      rw [hA]
      have := mul_le_mul_of_nonneg_left hNe (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
      linarith
    have hstep2 : x * e * x / 2 ≤ ((N : ℝ) + 1) * x / 2 := by
      have := mul_le_mul_of_nonneg_right hfl'.le hx
      linarith
    have hstep3 : (p : ℝ) * (x ^ 2 / 4) ≤ x * e * x / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h2e (sq_nonneg x)]
    linarith


theorem roth_numeric {mm θ t x s c : ℝ} (hmm : 0 ≤ mm) (hθ0 : 0 < θ) (hθ : θ < 1 / 2)
    (hs : s ≤ θ ^ 2) (hx : x = t - s) (hc : c ≤ 2 * mm + 2)
    (ht : 2 * (mm + 2) * θ < t) (hmin : min (x / 2) (x ^ 2 / 4) ≤ c * θ ^ 2 + s) : False := by
  have hθ2 : θ ^ 2 < θ / 2 := by nlinarith
  have hxlb : (2 * mm + 3.5) * θ < x := by nlinarith
  have hub : c * θ ^ 2 + s ≤ (2 * mm + 3) * θ ^ 2 := by nlinarith
  have hx0 : 0 < x := by nlinarith
  rcases min_cases (x / 2) (x ^ 2 / 4) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hmin
    have hgap : (0 : ℝ) < (2 * mm + 3) * (θ / 2 - θ ^ 2) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [hgap]
  · rw [h] at hmin
    have hpos : (0 : ℝ) < (2 * mm + 3.5) * θ := mul_pos (by linarith) hθ0
    have hsq : ((2 * mm + 3.5) * θ) ^ 2 < x ^ 2 := by
      rw [sq, sq]
      exact mul_self_lt_mul_self hpos.le hxlb
    have hfin : (2 * mm + 3) * θ ^ 2 * 4 ≤ ((2 * mm + 3.5) * θ) ^ 2 := by
      nlinarith [sq_nonneg θ, mul_nonneg (mul_nonneg hmm hmm) (sq_nonneg θ),
        mul_nonneg hmm (sq_nonneg θ)]
    linarith

end Real

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/RothLemma.lean
section




section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace MvPolynomial


def rothConst (m : ℕ) : ℝ := 2 * (m + 1)

theorem rothConst_le (m : ℕ) : rothConst m ≤ 2 * m + 2 := le_of_eq (by rw [rothConst]; ring)

theorem rothConst_nonneg (m : ℕ) : 0 ≤ rothConst m := by
  rw [rothConst]
  positivity

theorem rothConst_succ (m : ℕ) : rothConst (m + 1) = 2 * (m + 2) := by
  rw [rothConst]
  push_cast
  ring


def RothProp (K : Type*) [Field K] [NumberField K] (m : ℕ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ^ 2 ^ m ≤ 1 / 2 →
    ∀ d : Fin (m + 1) → ℕ, (∀ j, 1 ≤ d j) →
      (∀ j : Fin m, (d j.castSucc : ℝ) ≤ θ ^ 2 ^ m * d j.succ) →
      ∀ P : MvPolynomial (Fin (m + 1)) K, P ≠ 0 → (∀ j, P.degreeOf j ≤ d j) →
        ∀ ξ : Fin (m + 1) → K,
          (∀ j, P.logHeight + 4 * (m + 1) * d (Fin.last m) * totalWeight K
                  ≤ θ ^ 2 ^ m * (d j * logHeight₁ (ξ j))) →
          index (fun j ↦ (d j : ℝ)) ξ P ≤ ENNReal.ofReal (rothConst m * θ)

variable {K : Type*} [Field K] [NumberField K]


theorem rothProp_zero : RothProp K 0 := by
  let _ : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun j ↦ Fin.ext (by omega)⟩
  intro θ hθ0 hθ1 d hd1 _ P hP hdeg ξ hheight
  simp only [pow_zero, pow_one] at hθ1 hheight
  have hlast : (Fin.last 0 : Fin (0 + 1)) = default := Fin.ext (by omega)
  have hfun : (fun j : Fin (0 + 1) ↦ (d j : ℝ))
      = fun _ : Fin (0 + 1) ↦ ((d default : ℕ) : ℝ) :=
    _root_.funext fun j ↦ by rw [show j = default from Fin.ext (by omega)]
  rw [hfun]
  refine le_trans (index_le_base hP (hd1 default) (hdeg default) ξ hθ0 ?_) ?_
  · have h := hheight default
    rw [hlast] at h
    push_cast at h ⊢
    linarith
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [rothConst]
    push_cast
    linarith


theorem logHeight_det_le_roth {m p : ℕ} {d : Fin (m + 2) → ℕ} {P : MvPolynomial (Fin (m + 2)) K}
    (hP : P ≠ 0) (hdeg : ∀ j, P.degreeOf j ≤ d j)
    (hdd : ∀ j : Fin (m + 1), 2 * (d j.castSucc : ℝ) ≤ d j.succ)
    (hple : p ≤ d 0 + 1) (ρ : Fin p → Fin p → (Fin (m + 2) →₀ ℕ)) :
    (Matrix.of fun i j ↦ hasseDeriv (ρ i j) P).det.logHeight
      ≤ p * (P.logHeight + 4 * (d (Fin.last (m + 1)) : ℝ) * totalWeight K) := by
  have hmono : Monotone fun j ↦ (d j : ℝ) := Fin.monotone_iff_le_succ.mpr fun j ↦ by
    have h := hdd j
    have h0 : (0 : ℝ) ≤ (d j.castSucc : ℝ) := Nat.cast_nonneg _
    linarith
  set M : ℝ := (d (Fin.last (m + 1)) : ℝ) with hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hd0M : (d 0 : ℝ) ≤ M := hmono (Fin.zero_le _)
  have hDsum : ∑ j, (d j : ℝ) ≤ 2 * M :=
    Fin.sum_le_two_mul_last _ (fun j ↦ Nat.cast_nonneg _) hdd
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hplereal : (p : ℝ) ≤ M + 1 := by
    have hpd : (p : ℝ) ≤ (d 0 : ℝ) + 1 := by exact_mod_cast hple
    linarith
  have hlogp : Real.log p ≤ M := by
    rcases Nat.eq_zero_or_pos p with rfl | hpp
    · simpa using hM0
    · refine le_trans (Real.log_le_log (by exact_mod_cast hpp) hplereal) ?_
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < M + 1 by linarith)
      linarith
  have hfact : Real.log (p.factorial : ℝ) ≤ (p : ℝ) * M := by
    have h1 : ((p.factorial : ℕ) : ℝ) ≤ ((p ^ p : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le_pow p
    refine le_trans (Real.log_le_log (by exact_mod_cast p.factorial_pos) h1) ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlogp hp0
  have hlog2' : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : 2 * (∑ j, (d j : ℝ)) * p * Real.log 2 ≤ 4 * M * p * Real.log 2 := by
    nlinarith [hDsum, mul_nonneg hp0 hlog2']
  have hB : 4 * M * p * Real.log 2 ≤ 4 * M * p * 0.6931471808 := by
    nlinarith [Real.log_two_lt_d9, mul_nonneg hM0 hp0]
  have hkey : Real.log (p.factorial : ℝ) + 2 * (∑ j, (d j : ℝ)) * p * Real.log 2
      ≤ 4 * (p : ℝ) * M := by
    nlinarith [hfact, hA, hB, mul_nonneg hp0 hM0]
  have htw : (0 : ℝ) ≤ (totalWeight K : ℝ) := Nat.cast_nonneg _
  refine le_trans (logHeight_det_hasseDeriv_le hP hdeg ρ) ?_
  nlinarith [hkey, htw]


theorem _root_.Finsupp.sum_div_le_degree_div {σ : Type*} (μ : σ →₀ ℕ) {D : σ → ℝ} {e : ℝ}
    (he : 0 < e) (hD : ∀ l, e ≤ D l) :
    (μ.sum fun l k ↦ (k : ℝ) / D l) ≤ ((μ.degree : ℕ) : ℝ) / e := by
  have hDpos : ∀ l, 0 < D l := fun l ↦ lt_of_lt_of_le he (hD l)
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.sum_div, Finsupp.sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) he (hD l)


theorem rothProp_succ {m : ℕ} (ih : RothProp K m) : RothProp K (m + 1) := by
  intro θ hθ0 hθ1 d hd1 hratio P hP hdeg ξ hheight
  set s : ℝ := θ ^ 2 ^ (m + 1) with hsdef
  obtain ⟨dr, hdrf⟩ : ∃ dr : Fin (m + 2) → ℝ, dr = fun j ↦ (d j : ℝ) := ⟨_, rfl⟩
  have hdr : ∀ j, dr j = (d j : ℝ) := fun j ↦ by rw [hdrf]
  rw [← hdrf]
  have hdrpos : ∀ j, 0 < dr j := fun j ↦ by
    rw [hdr]
    exact_mod_cast hd1 j
  have hdrnn : ∀ j, 0 ≤ dr j := fun j ↦ (hdrpos j).le
  have hθlt1 : θ < 1 := by
    by_contra hc
    push Not at hc
    exact absurd hθ1 (by nlinarith [one_le_pow₀ hc (n := 2 ^ (m + 1))])
  have hs0 : 0 < s := by
    rw [hsdef]
    positivity
  have hsθ2 : s ≤ θ ^ 2 := by
    rw [hsdef]
    exact pow_le_pow_of_le_one hθ0.le hθlt1.le
      (by simpa using Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 1 ≤ m + 1 by omega))
  have hshalf : s ≤ 1 / 2 := hθ1
  have hdd : ∀ j : Fin (m + 1), 2 * dr j.castSucc ≤ dr j.succ := by
    intro j
    have h := hratio j
    have h2 : s * dr j.succ ≤ (1 / 2) * dr j.succ :=
      mul_le_mul_of_nonneg_right hshalf (hdrnn _)
    rw [hdr, hdr]
    rw [hdr] at h2
    linarith
  have hTcard : index dr ξ P ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
    have h := index_le_card hdrpos hP (fun j ↦ by rw [hdr]; exact_mod_cast hdeg j) ξ
    simpa using h
  rcases le_or_gt (1 / 2 : ℝ) θ with hbig | hsmall
  · refine le_trans hTcard ?_
    rw [← ENNReal.ofReal_natCast, rothConst_succ]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    nlinarith
  by_contra hcon
  push Not at hcon
  have hTne : index dr ξ P ≠ ⊤ := ne_top_of_le_ne_top (by simp) hTcard
  set t : ℝ := (index dr ξ P).toReal with htdef
  have hTeq : index dr ξ P = ENNReal.ofReal t := (ENNReal.ofReal_toReal hTne).symm
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have htlb : rothConst (m + 1) * θ < t := by
    by_contra hle
    push Not at hle
    have hbad : index dr ξ P ≤ ENNReal.ofReal (rothConst (m + 1) * θ) := by
      rw [hTeq]
      exact ENNReal.ofReal_le_ofReal hle
    exact absurd hbad (not_le.mpr hcon)
  obtain ⟨p, f, g, hp0, hple, hfind, hgind, hdecomp⟩ := exists_tensor_decomposition hP
  obtain ⟨μ, hμord, hWf0⟩ := exists_genWronskian_ne_zero hfind
  obtain ⟨ν, hνord, hWg0⟩ := exists_genWronskian_ne_zero hgind
  set Wf := genWronskian μ f with hWfd
  set Wg := genWronskian ν g with hWgd
  set U := (hasseDerivMatrix μ ν P).det with hUd
  have hple' : p ≤ d 0 + 1 := le_trans hple (Nat.add_le_add_right (hdeg 0) 1)
  have hUeq : U = rename Fin.succ Wf * rename (lastVar (m + 1)) Wg :=
    det_hasseDerivMatrix f g hdecomp μ ν
  have hrenWf0 : rename (Fin.succ : Fin (m + 1) → Fin (m + 2)) Wf ≠ 0 :=
    fun h ↦ hWf0 (rename_injective _ (Fin.succ_injective _) (by rw [h, map_zero]))
  have hrenWg0 : rename (lastVar (m + 1)) Wg ≠ 0 :=
    fun h ↦ hWg0 (rename_injective _ (lastVar_injective _) (by rw [h, map_zero]))
  have hU0 : U ≠ 0 := by
    rw [hUeq]
    exact mul_ne_zero hrenWf0 hrenWg0
  have hdisj : Disjoint (Set.range (Fin.succ : Fin (m + 1) → Fin (m + 2)))
      (Set.range (lastVar (m + 1))) := by
    rw [range_lastVar, Set.disjoint_singleton_right]
    exact zero_notMem_range_succ
  have hEdeg : ∀ (i j : Fin p) (l : Fin (m + 2)),
      (hasseDerivMatrix μ ν P i j).degreeOf l ≤ d l := fun i j l ↦
    le_trans (le_trans (degreeOf_hasseDeriv_le _ _ _) (Nat.sub_le _ _)) (hdeg l)
  have hUdeg : ∀ l, U.degreeOf l ≤ p * d l := fun l ↦
    degreeOf_det_le _ l fun i j ↦ hEdeg i j l
  have hWfdeg : ∀ j : Fin (m + 1), Wf.degreeOf j ≤ p * d j.succ := by
    intro j
    have h1 : U.degreeOf j.succ = (rename Fin.succ Wf).degreeOf j.succ
        + (rename (lastVar (m + 1)) Wg).degreeOf j.succ := by
      rw [hUeq, degreeOf_mul_eq hrenWf0 hrenWg0]
    rw [degreeOf_rename_eq_zero (notMem_range_lastVar (Fin.succ_ne_zero j)),
      degreeOf_rename_of_injective (Fin.succ_injective _), add_zero] at h1
    rw [← h1]
    exact hUdeg j.succ
  have hWgdeg : Wg.degreeOf default ≤ p * d 0 := by
    have hdf : (default : Fin 1) = 0 := Subsingleton.elim _ _
    have h2 : (rename (lastVar (m + 1)) Wg).degreeOf 0 = Wg.degreeOf 0 :=
      degreeOf_rename_of_injective (lastVar_injective (m + 1)) (0 : Fin 1)
    have h1 : U.degreeOf 0 = (rename (Fin.succ : Fin (m + 1) → Fin (m + 2)) Wf).degreeOf 0
        + (rename (lastVar (m + 1)) Wg).degreeOf 0 := by
      rw [hUeq, degreeOf_mul_eq hrenWf0 hrenWg0]
    rw [degreeOf_rename_eq_zero zero_notMem_range_succ, zero_add, h2] at h1
    rw [hdf, ← h1]
    exact hUdeg 0
  have hdd' : ∀ j : Fin (m + 1), 2 * (d j.castSucc : ℝ) ≤ (d j.succ : ℝ) := fun j ↦ by
    rw [← hdr, ← hdr]
    exact hdd j
  have hUheight : U.logHeight
      ≤ p * (P.logHeight + 4 * (d (Fin.last (m + 1)) : ℝ) * totalWeight K) :=
    logHeight_det_le_roth hP hdeg hdd' hple'
      (fun i j ↦ (μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar (m + 1)))
  have hsplit : Wf.logHeight + Wg.logHeight = U.logHeight := by
    rw [hUeq]
    exact (logHeight_rename_mul_rename_of_disjoint (Fin.succ_injective _)
      (lastVar_injective _) hdisj hWf0 hWg0).symm
  have hWfh : Wf.logHeight ≤ U.logHeight := by
    have h := MvPolynomial.logHeight_nonneg Wg
    linarith [hsplit]
  have hWgh : Wg.logHeight ≤ U.logHeight := by
    have h := MvPolynomial.logHeight_nonneg Wf
    linarith [hsplit]
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have htw : (0 : ℝ) ≤ (totalWeight K : ℝ) := Nat.cast_nonneg _
  have hpow : (θ ^ 2) ^ 2 ^ m = s := by
    rw [hsdef, ← pow_mul, pow_succ]
    ring_nf
  have hmono : Monotone dr := Fin.monotone_iff_le_succ.mpr fun j ↦ by
    have h := hdd j
    have h0 := hdrnn j.castSucc
    linarith
  have hIHf : index (fun j : Fin (m + 1) ↦ ((p * d j.succ : ℕ) : ℝ)) (fun j ↦ ξ j.succ) Wf
      ≤ ENNReal.ofReal (rothConst m * θ ^ 2) := by
    refine ih (θ ^ 2) (by positivity) (by rw [hpow]; exact hθ1) (fun j ↦ p * d j.succ)
      (fun j ↦ Nat.mul_pos hp0 (hd1 j.succ)) (fun j ↦ ?_) Wf hWf0 hWfdeg
      (fun j ↦ ξ j.succ) (fun j ↦ ?_)
    · rw [hpow]
      have h := hratio j.succ
      rw [← Fin.succ_castSucc] at h
      push_cast
      nlinarith [h, hpr]
    · rw [hpow, Fin.succ_last]
      have hh := mul_le_mul_of_nonneg_left (hheight j.succ) hpr.le
      push_cast at hh ⊢
      nlinarith [hWfh, hUheight, hh]
  have hIHg : index (fun _ : Fin 1 ↦ ((p * d 0 : ℕ) : ℝ)) (fun _ ↦ ξ 0) Wg
      ≤ ENNReal.ofReal s := by
    refine index_le_base hWg0 (Nat.mul_pos hp0 (hd1 0)) hWgdeg (fun _ ↦ ξ 0) hs0 ?_
    have hh := mul_le_mul_of_nonneg_left (hheight 0) hpr.le
    have hd0M : (d 0 : ℝ) ≤ (d (Fin.last (m + 1)) : ℝ) := by
      rw [← hdr, ← hdr]
      exact hmono (Fin.zero_le _)
    have hmm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    push_cast at hh ⊢
    have hWgU : Wg.logHeight ≤ (p : ℝ) * P.logHeight
        + 4 * (p : ℝ) * (d (Fin.last (m + 1)) : ℝ) * (totalWeight K : ℝ) := by
      nlinarith [hWgh, hUheight]
    have hA : 4 * ((p : ℝ) * (d 0 : ℝ)) * (totalWeight K : ℝ)
        ≤ 4 * ((p : ℝ) * (d (Fin.last (m + 1)) : ℝ)) * (totalWeight K : ℝ) := by
      have h1 : (0 : ℝ) ≤ 4 * (p : ℝ) * (totalWeight K : ℝ) := by positivity
      nlinarith [hd0M, h1]
    have hB : (8 : ℝ) * (p : ℝ) * (d (Fin.last (m + 1)) : ℝ) * (totalWeight K : ℝ)
        ≤ 4 * ((m : ℝ) + 1 + 1) * ((p : ℝ) * (d (Fin.last (m + 1)) : ℝ))
          * (totalWeight K : ℝ) := by
      have h2 : (0 : ℝ) ≤ (p : ℝ) * (d (Fin.last (m + 1)) : ℝ) * (totalWeight K : ℝ) := by
        positivity
      nlinarith [hmm, h2]
    linarith [hWgU, hA, hB, hh]
  have hcastf : (fun j : Fin (m + 1) ↦ ((p * d j.succ : ℕ) : ℝ))
      = fun j : Fin (m + 1) ↦ (p : ℝ) * dr j.succ := by
    funext j
    rw [hdr]
    push_cast
    ring
  have hcastg : (fun _ : Fin 1 ↦ ((p * d 0 : ℕ) : ℝ)) = fun _ : Fin 1 ↦ (p : ℝ) * dr 0 := by
    funext j
    rw [hdr]
    push_cast
    ring
  rw [hcastf] at hIHf
  rw [hcastg] at hIHg
  have hUup : index (fun l ↦ (p : ℝ) * dr l) ξ U
      ≤ ENNReal.ofReal (rothConst m * θ ^ 2 + s) := by
    rw [hUeq, index_mul _ (fun l ↦ mul_nonneg hpr.le (hdrnn l)) ξ,
      index_rename (Fin.succ_injective _), index_rename (lastVar_injective _),
      ENNReal.ofReal_add (mul_nonneg (rothConst_nonneg m) (sq_nonneg θ)) hs0.le]
    exact add_le_add hIHf hIHg
  have hdr0succ : dr 0 ≤ s * dr (Fin.succ 0) := by
    have h := hratio 0
    rw [Fin.castSucc_zero] at h
    rw [hdr, hdr]
    exact h
  have hμbound : ∀ i : Fin p, ((μ i).sum fun l k ↦ (k : ℝ) / dr l.succ) ≤ s := by
    intro i
    have hminw : ∀ l : Fin (m + 1), dr (Fin.succ 0) ≤ dr l.succ := fun l ↦
      hmono (Fin.succ_le_succ_iff.mpr (Fin.zero_le l))
    refine le_trans (Finsupp.sum_div_le_degree_div (μ i) (hdrpos _) hminw) ?_
    rw [div_le_iff₀ (hdrpos _)]
    have h1 : (((μ i).degree : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hμord i
    have hi : ((i : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
    have h2 : (p : ℝ) ≤ dr 0 + 1 := by
      rw [hdr]
      exact_mod_cast hple'
    linarith [hdr0succ]
  have hνbound : ∀ j : Fin p, ((ν j).sum fun _ k ↦ (k : ℝ) / dr 0) ≤ ((j : ℕ) : ℝ) / dr 0 := by
    intro j
    refine le_trans (Finsupp.sum_div_le_degree_div (ν j) (hdrpos 0) fun _ ↦ le_refl _) ?_
    have h1 : (((ν j).degree : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hνord j
    gcongr
    exact hdrnn 0
  have hweight : ∀ i j : Fin p,
      (((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar (m + 1))).sum
          fun l k ↦ (k : ℝ) / dr l)
        ≤ s + ((j : ℕ) : ℝ) / dr 0 := by
    intro i j
    rw [Finsupp.sum_add_index' (fun l ↦ by simp) (fun l k₁ k₂ ↦ by push_cast; ring),
      sum_mapDomain_div (Fin.succ_injective _), sum_mapDomain_div (lastVar_injective _)]
    exact add_le_add (hμbound i) (hνbound j)
  have hentry : ∀ i j : Fin p,
      index dr ξ P - ENNReal.ofReal (s + ((j : ℕ) : ℝ) / dr 0)
        ≤ index dr ξ (hasseDerivMatrix μ ν P i j) := by
    intro i j
    rw [tsub_le_iff_right, hasseDerivMatrix_apply]
    exact le_trans (index_le_hasseDeriv_add dr hdrnn ξ P
        ((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar (m + 1))))
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hweight i j)))
  have hlow : ∑ j : Fin p, (index dr ξ P - ENNReal.ofReal (s + ((j : ℕ) : ℝ) / dr 0))
      ≤ index dr ξ U := by
    rw [hUd]
    exact le_index_det dr hdrnn ξ _ hentry
  have hSum : ∑ j : Fin p, (index dr ξ P - ENNReal.ofReal (s + ((j : ℕ) : ℝ) / dr 0))
      = ENNReal.ofReal (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ le_max_left _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnn : (0 : ℝ) ≤ s + ((j : ℕ) : ℝ) / dr 0 :=
      add_nonneg hs0.le (div_nonneg (Nat.cast_nonneg _) (hdrnn 0))
    have hcg : t - (s + ((j : ℕ) : ℝ) / dr 0) = t - s - ((j : ℕ) : ℝ) / dr 0 := by ring
    rw [hTeq, ← ENNReal.ofReal_sub _ hnn, hcg]
    rcases le_or_gt 0 (t - s - ((j : ℕ) : ℝ) / dr 0) with hge | hlt
    · rw [max_eq_right hge]
    · rw [max_eq_left hlt.le, ENNReal.ofReal_of_nonpos hlt.le, ENNReal.ofReal_zero]
  have hcomb : (p : ℝ)⁻¹ * (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0))
      ≤ rothConst m * θ ^ 2 + s := by
    have h1 : ENNReal.ofReal ((p : ℝ)⁻¹)
        * ENNReal.ofReal (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0))
        ≤ ENNReal.ofReal (rothConst m * θ ^ 2 + s) := by
      calc ENNReal.ofReal ((p : ℝ)⁻¹)
            * ENNReal.ofReal (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0))
          ≤ ENNReal.ofReal ((p : ℝ)⁻¹) * index dr ξ U := by
            gcongr
            exact hSum ▸ hlow
        _ = index (fun l ↦ (p : ℝ) * dr l) ξ U :=
            (index_const_mul_weights dr hpr hdrnn ξ U).symm
        _ ≤ ENNReal.ofReal (rothConst m * θ ^ 2 + s) := hUup
    rw [← ENNReal.ofReal_mul (by positivity)] at h1
    refine (ENNReal.ofReal_le_ofReal_iff ?_).mp h1
    exact add_nonneg (mul_nonneg (rothConst_nonneg m) (sq_nonneg θ)) hs0.le
  have hrc : rothConst (m + 1) * θ = 2 * ((m : ℝ) + 2) * θ := by
    rw [rothConst_succ]
  rw [hrc] at htlb
  have hts : (0 : ℝ) ≤ t - s := by
    have h2 : θ ^ 2 < θ := by nlinarith
    have hmm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith [htlb, hsθ2, hθ0]
  have hS : (p : ℝ) * min ((t - s) / 2) ((t - s) ^ 2 / 4)
      ≤ ∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0) := by
    have heq : ∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0)
        = ∑ j ∈ Finset.range p, max 0 (t - s - (j : ℝ) / ((d 0 : ℕ) : ℝ)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ max 0 (t - s - (j : ℝ) / ((d 0 : ℕ) : ℝ))) p]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hdr]
    rw [heq]
    exact Real.le_sum_max_sub_div hp0 hple' (hd1 0) hts
  have hmin : min ((t - s) / 2) ((t - s) ^ 2 / 4) ≤ rothConst m * θ ^ 2 + s := by
    refine le_of_mul_le_mul_left ?_ hpr
    refine le_trans hS ?_
    have h := mul_le_mul_of_nonneg_left hcomb hpr.le
    rw [← mul_assoc, mul_inv_cancel₀ hpr.ne', one_mul] at h
    exact h
  exact Real.roth_numeric (Nat.cast_nonneg m) hθ0 hsmall hsθ2 rfl (rothConst_le m) htlb hmin


theorem rothConst_le_two_mul (m : ℕ) : rothConst m ≤ 2 * ((m : ℝ) + 1) :=
  le_of_eq (by rw [rothConst])


theorem rothProp_of (m : ℕ) : RothProp K m := by
  induction m with
  | zero => exact rothProp_zero
  | succ m ih => exact rothProp_succ ih


theorem index_le_of_degree_ratio {m : ℕ} {d : Fin (m + 1) → ℕ} (hd1 : ∀ j, 1 ≤ d j)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hratio : ∀ j : Fin m, (d j.succ : ℝ) ≤ σ * d j.castSucc)
    {P : MvPolynomial (Fin (m + 1)) K} (hP : P ≠ 0) (hdeg : ∀ j, P.degreeOf j ≤ d j)
    (ξ : Fin (m + 1) → K)
    (hheight : ∀ j, P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
        ≤ σ * (d j * logHeight₁ (ξ j))) :
    index (fun j ↦ (d j : ℝ)) ξ P
      ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1) * σ ^ ((1 / 2 : ℝ) ^ m)) := by
  set θ : ℝ := σ ^ ((1 / 2 : ℝ) ^ m) with hθdef
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hσ0 _
  have hθpow : θ ^ 2 ^ m = σ := by
    rw [hθdef, ← Real.rpow_natCast (σ ^ ((1 / 2 : ℝ) ^ m)) (2 ^ m), ← Real.rpow_mul hσ0.le]
    rw [show ((1 / 2 : ℝ) ^ m) * ((2 ^ m : ℕ) : ℝ) = 1 by
      push_cast
      rw [div_pow, one_pow, div_mul_cancel₀]
      positivity]
    exact Real.rpow_one σ
  have hkey := rothProp_of (K := K) m θ hθ0 (by rw [hθpow]; exact hσ1)
    (fun j ↦ d j.rev) (fun j ↦ hd1 _) (fun j ↦ ?_) (rename Fin.rev P)
    (fun h ↦ hP (rename_injective _ Fin.rev_injective (by rw [h, map_zero]))) (fun j ↦ ?_)
    (fun j ↦ ξ j.rev) (fun j ↦ ?_)
  · rw [index_rename Fin.rev_injective] at hkey
    simp only [Fin.rev_rev] at hkey
    refine le_trans hkey (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (rothConst_le_two_mul m) hθ0.le
  · rw [hθpow]
    have h := hratio j.rev
    rw [← Fin.rev_castSucc, ← Fin.rev_succ] at h
    exact h
  · have h := hdeg j.rev
    have h2 : (rename Fin.rev P).degreeOf j = P.degreeOf j.rev := by
      have := degreeOf_rename_of_injective (p := P) Fin.rev_injective j.rev
      rwa [Fin.rev_rev] at this
    rw [h2]
    exact h
  · rw [hθpow, Fin.rev_last, logHeight_rename_of_injective Fin.rev_injective]
    exact hheight j.rev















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









































































































end MvPolynomial

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/FormIndex.lean
section




section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial




theorem prod_X_pow_eq_monomial_finset_sum {σ α R : Type*} [CommSemiring R] (s : Finset α)
    (f : α → σ) (j : α → ℕ) :
    ∏ a ∈ s, (X (f a) : MvPolynomial σ R) ^ j a
      = monomial (∑ a ∈ s, Finsupp.single (f a) (j a)) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial,
        monomial_mul, one_mul]


def orderIdeal (R : Type*) [CommRing R] {σ : Type*} (w : σ → ℝ≥0∞) (c : ℝ≥0∞) :
    Ideal (MvPolynomial σ R) where
  carrier := {Q | c ≤ weightedOrder w Q}
  add_mem' := fun {P Q} hP hQ ↦
    le_trans (le_min (hP : c ≤ weightedOrder w P) (hQ : c ≤ weightedOrder w Q))
      (le_weightedOrder_add w P Q)
  zero_mem' := by simp
  smul_mem' := fun a {Q} hQ ↦ by
    have h1 : c ≤ weightedOrder w (a * Q) :=
      le_trans (hQ : c ≤ weightedOrder w Q) (le_trans le_add_self (add_le_weightedOrder_mul w a Q))
    simpa [smul_eq_mul] using h1

@[simp]
theorem mem_orderIdeal {R : Type*} [CommRing R] {σ : Type*} {w : σ → ℝ≥0∞} {c : ℝ≥0∞}
    {Q : MvPolynomial σ R} : Q ∈ orderIdeal R w c ↔ c ≤ weightedOrder w Q := Iff.rfl

variable {K : Type*} [Field K] {κ ι : Type*}



section MonExp

variable [Fintype κ]

theorem prod_X_pow_blockDiag (i₀ : κ → ι) (j : κ → ℕ) :
    ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ j h
      = monomial (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (j h)) 1 :=
  prod_X_pow_eq_monomial_finset_sum _ _ _

variable [DecidableEq ι]

theorem blockDiag_exp_apply (i₀ : κ → ι) (j : κ → ℕ) (h : κ) (i : ι) :
    (∑ h', Finsupp.single ((h', i₀ h') : κ × ι) (j h')) (h, i) = if i = i₀ h then j h else 0 := by
  classical
  rw [Finset.sum_apply',
    Finset.sum_eq_single_of_mem h (Finset.mem_univ h)
      (fun h' _ hne ↦ by simp [Prod.mk.injEq, hne]),
    Finsupp.single_apply]
  by_cases hi : i = i₀ h
  · subst hi; simp
  · simp [Prod.mk.injEq, hi, Ne.symm hi]

end MonExp



section Weight

variable [Fintype κ] [DecidableEq ι]


def formWeight (i₀ : κ → ι) (d : κ → ℝ) : κ × ι → ℝ≥0∞ :=
  fun p ↦ if p.2 = i₀ p.1 then ENNReal.ofReal (d p.1)⁻¹ else 0

variable [Finite ι]

theorem weight_formWeight {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (ν : κ × ι →₀ ℕ) :
    Finsupp.weight (formWeight i₀ d) ν
      = ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (hd h)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (i₀ h) (Finset.mem_univ _)
      (fun i _ hi ↦ by simp [formWeight, hi])]
  simp only [formWeight, ite_true]
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]

theorem weight_blockDiag_exp {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (j : κ → ℕ) :
    Finsupp.weight (formWeight i₀ d) (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (j h))
      = ENNReal.ofReal (∑ h, (j h : ℝ) / d h) := by
  rw [weight_formWeight hd]
  refine congrArg _ (Finset.sum_congr rfl fun h _ ↦ ?_)
  rw [blockDiag_exp_apply]
  simp

end Weight



section Ideals

variable [Fintype κ] [DecidableEq ι]


def monIdeal (t : ℝ) (d : κ → ℝ) (i₀ : κ → ι) : Ideal (MvPolynomial (κ × ι) K) :=
  Ideal.span {p | ∃ j : κ → ℕ, t ≤ ∑ h, (j h : ℝ) / d h ∧
    p = ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ j h}

variable [Finite ι]


theorem mem_monIdeal_iff {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (t : ℝ)
    (Q : MvPolynomial (κ × ι) K) :
    Q ∈ monIdeal t d i₀ ↔ ENNReal.ofReal t ≤ weightedOrder (formWeight i₀ d) Q := by
  classical
  constructor
  · intro hQ
    refine (Ideal.span_le.mpr ?_ : monIdeal t d i₀ ≤ orderIdeal K (formWeight i₀ d) _) hQ
    rintro p ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, mem_orderIdeal, prod_X_pow_blockDiag,
      weightedOrder_monomial (one_ne_zero), weight_blockDiag_exp hd]
    exact ENNReal.ofReal_le_ofReal hj
  · intro hQ
    rw [Q.as_sum]
    refine Ideal.sum_mem _ fun ν hν ↦ ?_
    have hle : (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (ν (h, i₀ h))) ≤ ν := by
      intro p
      obtain ⟨h, i⟩ := p
      rw [blockDiag_exp_apply]
      by_cases hi : i = i₀ h
      · subst hi; simp
      · simp [hi]
    have hsplit : monomial ν (Q.coeff ν)
        = monomial (ν - ∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (ν (h, i₀ h))) (Q.coeff ν)
          * ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ ν (h, i₀ h) := by
      rw [prod_X_pow_blockDiag, monomial_mul, mul_one, tsub_add_cancel_of_le hle]
    rw [hsplit]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨fun h ↦ ν (h, i₀ h), ?_, rfl⟩)
    have hw := le_trans hQ (weightedOrder_le_of_coeff_ne_zero
      (w := formWeight i₀ d) (mem_support_iff.mp hν))
    rw [weight_formWeight hd] at hw
    exact (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (hd h))).mp hw

end Ideals



section Subst

variable [Fintype ι] [DecidableEq ι]



variable (i₀ : κ → ι) (M : κ → ι → K)


def substForm : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial (κ × ι) K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then blockForm M p.1 else X p


def substFormInv : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial (κ × ι) K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then
      C (M p.1 (i₀ p.1))⁻¹ *
        (X p - ∑ i ∈ univ.erase (i₀ p.1), C (M p.1 i) * X ((p.1, i) : κ × ι))
    else X p

@[simp]
theorem substForm_X_self (h : κ) : substForm i₀ M (X (h, i₀ h)) = blockForm M h := by
  simp [substForm]

theorem substForm_X_of_ne {h : κ} {i : ι} (hi : i ≠ i₀ h) :
    substForm i₀ M (X (h, i)) = X (h, i) := by
  simp [substForm, hi]

@[simp]
theorem substFormInv_X_self (h : κ) :
    substFormInv i₀ M (X (h, i₀ h))
      = C (M h (i₀ h))⁻¹ *
        (X (h, i₀ h) - ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι)) := by
  simp [substFormInv]

theorem substFormInv_X_of_ne {h : κ} {i : ι} (hi : i ≠ i₀ h) :
    substFormInv i₀ M (X (h, i)) = X (h, i) := by
  simp [substFormInv, hi]

variable {i₀ M}

theorem substForm_substFormInv (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    substForm i₀ M (substFormInv i₀ M P) = P := by
  have key : (substForm i₀ M).comp (substFormInv i₀ M)
      = AlgHom.id K (MvPolynomial (κ × ι) K) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rcases eq_or_ne i (i₀ h) with rfl | hi
    · rw [AlgHom.comp_apply, substFormInv_X_self, map_mul, MvPolynomial.algHom_C, map_sub,
        substForm_X_self, map_sum, AlgHom.id_apply]
      have hrest : ∑ i ∈ univ.erase (i₀ h), substForm i₀ M (C (M h i) * X ((h, i) : κ × ι))
          = ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          substForm_X_of_ne i₀ M (Finset.mem_erase.mp hi).1]
      rw [MvPolynomial.algebraMap_eq, hrest, blockForm,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (i₀ h)), add_sub_cancel_left,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hM h), map_one, one_mul]
    · rw [AlgHom.comp_apply, substFormInv_X_of_ne i₀ M hi, substForm_X_of_ne i₀ M hi,
        AlgHom.id_apply]
  exact congrArg (fun f ↦ f P) key

theorem substFormInv_substForm (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    substFormInv i₀ M (substForm i₀ M P) = P := by
  have key : (substFormInv i₀ M).comp (substForm i₀ M)
      = AlgHom.id K (MvPolynomial (κ × ι) K) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rcases eq_or_ne i (i₀ h) with rfl | hi
    · rw [AlgHom.comp_apply, substForm_X_self, blockForm, map_sum, AlgHom.id_apply,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (i₀ h))]
      have hrest : ∑ i ∈ univ.erase (i₀ h), substFormInv i₀ M (C (M h i) * X ((h, i) : κ × ι))
          = ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          substFormInv_X_of_ne i₀ M (Finset.mem_erase.mp hi).1]
      rw [hrest, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        substFormInv_X_self, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (hM h), map_one, one_mul]
      ring
    · rw [AlgHom.comp_apply, substForm_X_of_ne i₀ M hi, substFormInv_X_of_ne i₀ M hi,
        AlgHom.id_apply]
  exact congrArg (fun f ↦ f P) key







end Subst



section Index

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype κ] in
theorem substFormInv_blockForm {i₀ : κ → ι} {M : κ → ι → K} (hM : ∀ h, M h (i₀ h) ≠ 0) (h : κ) :
    substFormInv i₀ M (blockForm M h) = X (h, i₀ h) := by
  have := substFormInv_substForm hM (X ((h, i₀ h) : κ × ι))
  rwa [substForm_X_self] at this


theorem mem_formIdeal_iff {i₀ : κ → ι} {M : κ → ι → K} (hM : ∀ h, M h (i₀ h) ≠ 0) (t : ℝ)
    (d : κ → ℝ) (P : MvPolynomial (κ × ι) K) :
    P ∈ formIdeal t d M ↔ substFormInv i₀ M P ∈ monIdeal t d i₀ := by
  have hfwd : formIdeal t d M ≤ Ideal.comap (substFormInv i₀ M).toRingHom (monIdeal t d i₀) := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨j, hj, rfl⟩
    refine Ideal.mem_comap.mpr (Ideal.subset_span ⟨j, hj, ?_⟩)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [map_pow, substFormInv_blockForm hM]
  have hbwd : monIdeal t d i₀ ≤ Ideal.comap (substForm i₀ M).toRingHom (formIdeal t d M) := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨j, hj, rfl⟩
    refine Ideal.mem_comap.mpr (Ideal.subset_span ⟨j, hj, ?_⟩)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [map_pow, substForm_X_self]
  refine ⟨fun hP ↦ hfwd hP, fun hP ↦ ?_⟩
  have := hbwd hP
  rwa [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substForm_substFormInv hM] at this




theorem formIndex_eq_weightedOrder {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    formIndex d M P = weightedOrder (formWeight i₀ d) (substFormInv i₀ M P) := by
  have hmem : ∀ t : ℝ, P ∈ formIdeal t d M ↔
      ENNReal.ofReal t ≤ weightedOrder (formWeight i₀ d) (substFormInv i₀ M P) := fun t ↦ by
    rw [mem_formIdeal_iff hM, mem_monIdeal_iff hd]
  refine le_antisymm (iSup_le fun t ↦ iSup_le fun ht ↦ (hmem t).mp ht) (le_of_forall_lt ?_)
  intro c hc
  obtain ⟨c', hcc', hc'ω⟩ := exists_between hc
  have hc'top : c' ≠ ⊤ := ne_top_of_lt hc'ω
  have hc'eq : ENNReal.ofReal c'.toReal = c' := ENNReal.ofReal_toReal hc'top
  refine lt_of_lt_of_le hcc' ?_
  rw [← hc'eq]
  exact le_iSup_of_le c'.toReal
    (le_iSup_of_le ((hmem c'.toReal).mpr (by rw [hc'eq]; exact hc'ω.le)) le_rfl)

end Index



section MultiHom

variable [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]



omit [DecidableEq ι] in
theorem isMultiHomogeneous_aeval {d : κ → ℕ} {g : κ × ι → MvPolynomial (κ × ι) K}
    (hg : ∀ p, IsWeightedHomogeneous (blockWeight κ ι) (g p) (blockWeight κ ι p))
    {P : MvPolynomial (κ × ι) K} (hP : IsMultiHomogeneous d P) :
    IsMultiHomogeneous d (aeval g P) := by
  rw [isMultiHomogeneous_iff] at hP ⊢
  exact IsWeightedHomogeneous.aeval hg hP



omit [DecidableEq κ] in

theorem IsMultiHomogeneous.substFormInv {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (i₀ : κ → ι) (M : κ → ι → K) :
    IsMultiHomogeneous d (MvPolynomial.substFormInv i₀ M P) := by
  classical
  refine isMultiHomogeneous_aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  by_cases hi : i = i₀ h
  · have hsum : IsWeightedHomogeneous (blockWeight κ ι)
        (∑ i' ∈ univ.erase (i₀ h), C (M h i') * X ((h, i') : κ × ι))
        (blockWeight κ ι ((h, i) : κ × ι)) := by
      refine IsWeightedHomogeneous.sum _ _ _ fun i' _ ↦ ?_
      have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i') : κ × ι)
      simpa [blockWeight] using hX.C_mul (M h i')
    have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)
    have hsub := (hX.sub hsum).C_mul (M h (i₀ h))⁻¹
    simpa [hi] using hsub
  · simpa [hi] using isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)

end MultiHom



section Valuation

variable [Fintype ι] [DecidableEq ι] [Fintype κ] {d : κ → ℝ} {M : κ → ι → K}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem exists_forall_apply_ne_zero (hM : ∀ h, M h ≠ 0) : ∃ i₀ : κ → ι, ∀ h, M h (i₀ h) ≠ 0 := by
  have hex : ∀ h, ∃ i, M h i ≠ 0 := fun h ↦ Function.ne_iff.mp (hM h)
  choose i₀ hi₀ using hex
  exact ⟨i₀, hi₀⟩

omit [Fintype ι] [Fintype κ] in
theorem formWeight_ne_top (i₀ : κ → ι) (dd : κ → ℝ) (p : κ × ι) : formWeight i₀ dd p ≠ ⊤ := by
  simp only [formWeight]
  split <;> simp













omit [DecidableEq ι] in

theorem formIndex_smul {a : κ → K} (ha : ∀ h, a h ≠ 0) (P : MvPolynomial (κ × ι) K) :
    formIndex d (fun h i ↦ a h * M h i) P = formIndex d M P := by
  have hform : ∀ h, blockForm (fun h i ↦ a h * M h i) h = C (a h) * blockForm M h := by
    intro h
    rw [blockForm, blockForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
  have hexp : ∀ j : κ → ℕ, ∏ h, blockForm (fun h i ↦ a h * M h i) h ^ j h
      = C (∏ h, a h ^ j h) * ∏ h, blockForm M h ^ j h := by
    intro j
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [hform, mul_pow, map_pow]
  have hideal : ∀ t : ℝ, formIdeal t d (fun h i ↦ a h * M h i) = formIdeal t d M := by
    intro t
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro p ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, hexp j]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
    · rintro p ⟨j, hj, rfl⟩
      have hane : (∏ h, a h ^ j h) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun h _ ↦ pow_ne_zero _ (ha h)
      have hback : ∏ h, blockForm M h ^ j h
          = C (∏ h, a h ^ j h)⁻¹ * ∏ h, blockForm (fun h i ↦ a h * M h i) h ^ j h := by
        rw [hexp j, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hane, map_one, one_mul]
      rw [SetLike.mem_coe, hback]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
  simp only [formIndex, hideal]

end Valuation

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

-- Source module DiophantineApproximation/FormSpecialization.lean
section




section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial



section EvalZeroAt

variable {σ R : Type*} [CommRing R] [DecidableEq σ]


def evalZeroAt (t : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun s ↦ if s = t then 0 else X s

theorem coeff_evalZeroAt (t : σ) (P : MvPolynomial σ R) (ν : σ →₀ ℕ) :
    (evalZeroAt t P).coeff ν = if ν t = 0 then P.coeff ν else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
      by_cases hμ : μ t = 0
      · have hprod : (μ.prod fun s k ↦ (if s = t then (0 : MvPolynomial σ R) else X s) ^ k)
            = μ.prod fun s k ↦ X s ^ k :=
          Finset.prod_congr rfl fun s hs ↦ by
            have hst : s ≠ t := fun hc ↦ (Finsupp.mem_support_iff.mp hs) (hc ▸ hμ)
            simp [hst]
        have hev : evalZeroAt t (monomial μ a) = monomial μ a := by
          rw [evalZeroAt, aeval_monomial, hprod, MvPolynomial.algebraMap_eq, ← monomial_eq]
        rw [hev]
        split_ifs with hν
        · rfl
        · have hne : μ ≠ ν := fun hc ↦ hν (hc ▸ hμ)
          simp [MvPolynomial.coeff_monomial, hne]
      · have hts : t ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
        have hev : evalZeroAt t (monomial μ a) = 0 := by
          rw [evalZeroAt, aeval_monomial]
          have hz : (μ.prod fun s k ↦ (if s = t then (0 : MvPolynomial σ R) else X s) ^ k) = 0 := by
            rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hts]
            simp [hμ]
          rw [hz, mul_zero]
        rw [hev]
        split_ifs with hν
        · have hne : μ ≠ ν := fun hc ↦ hμ (hc ▸ hν)
          simp [MvPolynomial.coeff_monomial, hne]
        · simp
  | add p q hp hq =>
      have hsum : ((evalZeroAt t p + evalZeroAt t q).coeff ν)
          = (evalZeroAt t p).coeff ν + (evalZeroAt t q).coeff ν := by simp
      have hpq : ((p + q).coeff ν) = p.coeff ν + q.coeff ν := by simp
      rw [map_add, hsum, hp, hq, hpq]
      split_ifs <;> simp

theorem coeff_evalZeroAt_ne_zero {t : σ} {P : MvPolynomial σ R} {ν : σ →₀ ℕ}
    (h : (evalZeroAt t P).coeff ν ≠ 0) : ν t = 0 ∧ P.coeff ν ≠ 0 := by
  rw [coeff_evalZeroAt] at h
  by_cases hν : ν t = 0
  · exact ⟨hν, by rwa [if_pos hν] at h⟩
  · exact absurd (if_neg hν) h

theorem weightedOrder_le_weightedOrder_evalZeroAt (w : σ → ℝ≥0∞) (t : σ)
    (P : MvPolynomial σ R) :
    weightedOrder w P ≤ weightedOrder w (evalZeroAt t P) :=
  le_weightedOrder fun _ hν ↦
    weightedOrder_le_of_coeff_ne_zero (coeff_evalZeroAt_ne_zero hν).2

end EvalZeroAt



section Commute

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem evalZeroAt_X_self {σ R : Type*} [CommRing R] [DecidableEq σ] (t : σ) :
    evalZeroAt t (X t : MvPolynomial σ R) = 0 := by simp [evalZeroAt]

omit [Fintype ι] [DecidableEq ι] in
theorem evalZeroAt_X_of_ne {σ R : Type*} [CommRing R] [DecidableEq σ] {s t : σ} (h : s ≠ t) :
    evalZeroAt t (X s : MvPolynomial σ R) = X s := by simp [evalZeroAt, h]


def zeroAt (t : κ × ι) (M : κ → ι → K) : κ → ι → K :=
  fun h i ↦ if (h, i) = t then 0 else M h i

omit [Fintype ι] in
theorem zeroAt_apply_of_ne {t : κ × ι} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ≠ t) : zeroAt t M h i = M h i := by simp [zeroAt, hc]


theorem evalZeroAt_substFormInv {i₀ : κ → ι} (M : κ → ι → K) {t : κ × ι} (ht : t.2 ≠ i₀ t.1)
    (P : MvPolynomial (κ × ι) K) :
    evalZeroAt t (substFormInv i₀ M P) = substFormInv i₀ (zeroAt t M) (evalZeroAt t P) := by
  have key : (evalZeroAt t).comp (substFormInv i₀ M)
      = (substFormInv i₀ (zeroAt t M)).comp (evalZeroAt t) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    have hne : ((h, i₀ h) : κ × ι) ≠ t := fun hc ↦ ht (by rw [← hc])
    simp only [AlgHom.comp_apply]
    by_cases hi : i = i₀ h
    · subst hi
      have hsum : ∑ i' ∈ univ.erase (i₀ h), evalZeroAt t (C (M h i') * X ((h, i') : κ × ι))
          = ∑ i' ∈ univ.erase (i₀ h), C (zeroAt t M h i') * X ((h, i') : κ × ι) := by
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
        by_cases hc : ((h, i') : κ × ι) = t
        · rw [hc, evalZeroAt_X_self, mul_zero, zeroAt]
          simp [← hc]
        · rw [evalZeroAt_X_of_ne hc, zeroAt_apply_of_ne M hc]
      rw [evalZeroAt_X_of_ne hne, substFormInv_X_self, substFormInv_X_self,
        zeroAt_apply_of_ne M hne, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        map_sub, evalZeroAt_X_of_ne hne, map_sum, hsum]
    · rw [substFormInv_X_of_ne i₀ M hi]
      by_cases hc : ((h, i) : κ × ι) = t
      · rw [hc, evalZeroAt_X_self, map_zero]
      · rw [evalZeroAt_X_of_ne hc, substFormInv_X_of_ne i₀ _ hi]
  exact congrArg (fun f ↦ f P) key

end Commute



section Elim

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]


theorem exists_layer {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) {t : κ × ι} (ht : t.2 ≠ i₀ t.1)
    {r : κ → ℕ} {P : MvPolynomial (κ × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous r P) :
    ∃ (e : κ × ι →₀ ℕ) (Q : MvPolynomial (κ × ι) K), (∀ s, s ≠ t → e s = 0) ∧ Q ≠ 0 ∧
      (∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + e)) ∧
      (∀ ν ∈ Q.support, ν t = 0) ∧
      (∃ r' : κ → ℕ, (∀ h, r' h ≤ r h) ∧ IsMultiHomogeneous r' Q) ∧
      formIndex d M P ≤ formIndex d (zeroAt t M) Q := by
  classical
  obtain ⟨t₁, t₂⟩ := t
  have hsupp : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hP0 (support_eq_empty.mp hc)
  have hSne : (P.support.image fun ν ↦ ν ((t₁, t₂) : κ × ι)).Nonempty := hsupp.image _
  set k := (P.support.image fun ν ↦ ν ((t₁, t₂) : κ × ι)).min' hSne with hkdef
  have hkle : ∀ ν ∈ P.support, k ≤ ν ((t₁, t₂) : κ × ι) := fun ν hν ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hν)
  obtain ⟨ν₀, hν₀, hν₀t⟩ : ∃ ν₀ ∈ P.support, ν₀ ((t₁, t₂) : κ × ι) = k :=
    Finset.mem_image.mp (Finset.min'_mem _ hSne)
  set e : κ × ι →₀ ℕ := Finsupp.single ((t₁, t₂) : κ × ι) k with hedef
  have hezero : ∀ s, s ≠ ((t₁, t₂) : κ × ι) → e s = 0 := fun s hs ↦ by
    rw [hedef, Finsupp.single_apply, if_neg (Ne.symm hs)]
  have hele : ∀ ν ∈ P.support, e ≤ ν := by
    intro ν hν s
    rcases eq_or_ne s ((t₁, t₂) : κ × ι) with rfl | hs
    · rw [hedef, Finsupp.single_eq_same]
      exact hkle ν hν
    · rw [hezero s hs]
      exact Nat.zero_le _
  have hmod : modMonomial P e = 0 := by
    ext ν
    by_cases hle : e ≤ ν
    · rw [coeff_modMonomial_of_le _ hle]
      simp
    · rw [coeff_modMonomial_of_not_le _ hle]
      have hns : ν ∉ P.support := fun hc ↦ hle (hele ν hc)
      simp [notMem_support_iff.mp hns]
  have hPR : monomial e 1 * divMonomial P e = P := by
    have h := divMonomial_add_modMonomial P e
    rwa [hmod, add_zero] at h
  set R := divMonomial P e with hRdef
  have hcoeffR : ∀ ν, R.coeff ν = P.coeff (ν + e) := fun ν ↦ by
    rw [hRdef, coeff_divMonomial, add_comm]
  set Q := evalZeroAt ((t₁, t₂) : κ × ι) R with hQdef
  have hcoeffQ : ∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + e) := by
    intro ν hν
    rw [hQdef, coeff_evalZeroAt, if_pos (coeff_evalZeroAt_ne_zero (by rwa [← hQdef])).1,
      hcoeffR]
  have hsuppQ : ∀ ν ∈ Q.support, ν ((t₁, t₂) : κ × ι) = 0 := fun ν hν ↦
    (coeff_evalZeroAt_ne_zero (by rw [← hQdef]; exact mem_support_iff.mp hν)).1
  have hQ0 : Q ≠ 0 := by
    have hle0 : e ≤ ν₀ := hele ν₀ hν₀
    refine fun hc ↦ (mem_support_iff.mp hν₀) ?_
    have hcq : Q.coeff (ν₀ - e) = 0 := by rw [hc]; simp
    rw [hQdef, coeff_evalZeroAt] at hcq
    have hz : (ν₀ - e) ((t₁, t₂) : κ × ι) = 0 := by
      have : e ((t₁, t₂) : κ × ι) = k := by rw [hedef, Finsupp.single_eq_same]
      simp [Finsupp.tsub_apply, this, hν₀t]
    rw [if_pos hz, hcoeffR, tsub_add_cancel_of_le hle0] at hcq
    exact hcq
  refine ⟨e, Q, hezero, hQ0, hcoeffQ, hsuppQ,
    ⟨fun h ↦ r h - ∑ i, e (h, i), fun h ↦ Nat.sub_le _ _, ?_⟩, ?_⟩
  · intro ν hν h
    have hPc : P.coeff (ν + e) ≠ 0 := by rw [← hcoeffQ ν hν]; exact hν
    have hr := hP hPc h
    have hsplit : ∑ i, (ν + e) (h, i) = (∑ i, ν (h, i)) + ∑ i, e (h, i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    change ∑ i, ν (h, i) = r h - ∑ i, e (h, i)
    omega
  · have hne : ((t₁, i₀ t₁) : κ × ι) ≠ (t₁, t₂) := fun hc ↦ ht (congrArg Prod.snd hc).symm
    have hM' : ∀ h, zeroAt ((t₁, t₂) : κ × ι) M h (i₀ h) ≠ 0 := by
      intro h
      rw [zeroAt_apply_of_ne M (fun hc ↦ ht (by rw [← hc]))]
      exact hM h
    have hw : formWeight i₀ d ((t₁, t₂) : κ × ι) = 0 := by simp [formWeight, ht]
    have hXt : substFormInv i₀ M (X ((t₁, t₂) : κ × ι)) = X (t₁, t₂) :=
      substFormInv_X_of_ne i₀ M ht
    have hmone : substFormInv i₀ M (monomial e 1) = monomial e 1 := by
      rw [hedef, ← X_pow_eq_monomial, map_pow, hXt]
    have hsubP : substFormInv i₀ M P = monomial e 1 * substFormInv i₀ M R := by
      rw [← hPR, map_mul, hmone]
    have hweight : Finsupp.weight (formWeight i₀ d) e = 0 := by
      rw [hedef, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), hw, smul_zero]
    rw [formIndex_eq_weightedOrder hd hM, formIndex_eq_weightedOrder hd hM', hsubP,
      weightedOrder_mul (formWeight_ne_top i₀ d), weightedOrder_monomial one_ne_zero, hweight,
      zero_add, hQdef, ← evalZeroAt_substFormInv M ht]
    exact weightedOrder_le_weightedOrder_evalZeroAt _ _ _

end Elim



section ElimSet

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]


def zeroOut (T : Finset (κ × ι)) (M : κ → ι → K) : κ → ι → K :=
  fun h i ↦ if (h, i) ∈ T then 0 else M h i

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem zeroOut_empty (M : κ → ι → K) : zeroOut ∅ M = M := by
  funext h i
  simp [zeroOut]

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_zeroAt (t : κ × ι) (T : Finset (κ × ι)) (M : κ → ι → K) :
    zeroOut T (zeroAt t M) = zeroOut (insert t T) M := by
  funext h i
  simp only [zeroOut, zeroAt, Finset.mem_insert]
  split_ifs <;> tauto

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_apply_of_mem {T : Finset (κ × ι)} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ∈ T) : zeroOut T M h i = 0 := by simp [zeroOut, hc]

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_apply_of_notMem {T : Finset (κ × ι)} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ∉ T) : zeroOut T M h i = M h i := by simp [zeroOut, hc]


theorem exists_elimination {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} (T : Finset (κ × ι)) :
    (∀ t ∈ T, t.2 ≠ i₀ t.1) → ∀ (M : κ → ι → K), (∀ h, M h (i₀ h) ≠ 0) →
      ∀ (r : κ → ℕ) (P : MvPolynomial (κ × ι) K), P ≠ 0 → IsMultiHomogeneous r P →
      ∃ (k : κ × ι →₀ ℕ) (Q : MvPolynomial (κ × ι) K),
        (∀ s, s ∉ T → k s = 0) ∧ Q ≠ 0 ∧
        (∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + k)) ∧
        (∀ t ∈ T, ∀ ν ∈ Q.support, ν t = 0) ∧
        (∃ r' : κ → ℕ, (∀ h, r' h ≤ r h) ∧ IsMultiHomogeneous r' Q) ∧
        formIndex d M P ≤ formIndex d (zeroOut T M) Q := by
  classical
  induction T using Finset.induction with
  | empty =>
      intro _ M _ r P hP0 hP
      refine ⟨0, P, fun s _ ↦ rfl, hP0, fun ν _ ↦ by simp, fun t ht ↦ absurd ht (by simp),
        ⟨r, fun _ ↦ le_rfl, hP⟩, ?_⟩
      rw [zeroOut_empty]
  | insert t T htT ih =>
      intro hT M hM r P hP0 hP
      have htne : t.2 ≠ i₀ t.1 := hT t (Finset.mem_insert_self t T)
      obtain ⟨e, P₁, hezero, hP₁0, hP₁coeff, hP₁supp, ⟨r₁, hr₁, hP₁⟩, hP₁idx⟩ :=
        exists_layer hd hM htne hP0 hP
      have hM₁ : ∀ h, zeroAt t M h (i₀ h) ≠ 0 := by
        intro h
        rw [zeroAt_apply_of_ne M (fun hc ↦ htne (by rw [← hc]))]
        exact hM h
      obtain ⟨k, Q, hkzero, hQ0, hQcoeff, hQsupp, ⟨r₂, hr₂, hQ⟩, hQidx⟩ :=
        ih (fun t' ht' ↦ hT t' (Finset.mem_insert_of_mem ht')) (zeroAt t M) hM₁ r₁ P₁ hP₁0 hP₁
      have hkt : k t = 0 := hkzero t htT
      have hQt : ∀ ν, Q.coeff ν ≠ 0 → ν t = 0 := by
        intro ν hν
        have h1 : P₁.coeff (ν + k) ≠ 0 := by rw [← hQcoeff ν hν]; exact hν
        have h2 := hP₁supp (ν + k) (mem_support_iff.mpr h1)
        simpa [hkt] using h2
      refine ⟨k + e, Q, ?_, hQ0, ?_, ?_, ⟨r₂, fun h ↦ (hr₂ h).trans (hr₁ h), hQ⟩, ?_⟩
      · intro s hs
        rw [Finset.mem_insert] at hs
        push Not at hs
        simp [hkzero s hs.2, hezero s hs.1]
      · intro ν hν
        have h1 : P₁.coeff (ν + k) ≠ 0 := by rw [← hQcoeff ν hν]; exact hν
        rw [hQcoeff ν hν, hP₁coeff (ν + k) h1, add_assoc]
      · intro t' ht' ν hν
        rw [Finset.mem_insert] at ht'
        rcases ht' with rfl | ht'
        · exact hQt ν (mem_support_iff.mp hν)
        · exact hQsupp t' ht' ν hν
      · rw [← zeroOut_zeroAt]
        exact le_trans hP₁idx hQidx

end ElimSet



theorem sum_single_apply {α : Type*} [Fintype α] (c : α → ℕ) (a : α) :
    (∑ b, Finsupp.single b (c b)) a = c a := by
  classical
  rw [Finset.sum_apply',
    Finset.sum_eq_single_of_mem (f := fun b ↦ (Finsupp.single b (c b) : α →₀ ℕ) a) a
      (Finset.mem_univ a) (fun b _ hb ↦ by simp [hb])]
  exact Finsupp.single_eq_same

theorem monomial_eq_prod_X_pow {σ K : Type*} [Field K] [Fintype σ] (ν : σ →₀ ℕ) (a : K) :
    monomial ν a = C a * ∏ p : σ, X p ^ ν p := by
  classical
  rw [monomial_eq, Finsupp.prod]
  refine congrArg _ (Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_)
  rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

section DeHom

variable {K : Type*} [Field K] {κ ι : Type*} [DecidableEq ι]


def deHom (i₀ i₁ : κ → ι) : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial κ K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then X p.1 else if p.2 = i₁ p.1 then 1 else 0

variable (i₀ i₁ : κ → ι)

@[simp]
theorem deHom_X_i₀ (h : κ) : deHom i₀ i₁ (X ((h, i₀ h) : κ × ι)) = (X h : MvPolynomial κ K) := by
  simp [deHom]

theorem deHom_X_i₁ {h : κ} (hne : i₁ h ≠ i₀ h) :
    deHom i₀ i₁ (X ((h, i₁ h) : κ × ι)) = (1 : MvPolynomial κ K) := by
  simp [deHom, hne]

theorem deHom_X_other {h : κ} {i : ι} (h0 : i ≠ i₀ h) (h1 : i ≠ i₁ h) :
    deHom i₀ i₁ (X ((h, i) : κ × ι)) = (0 : MvPolynomial κ K) := by
  simp [deHom, h0, h1]

variable [Finite ι] [Fintype κ]

omit [DecidableEq ι] in

def blockProj (ν : κ × ι →₀ ℕ) : κ →₀ ℕ :=
  ∑ h, Finsupp.single h (ν (h, i₀ h))

omit [DecidableEq ι] [Finite ι] in
theorem blockProj_apply (ν : κ × ι →₀ ℕ) (h : κ) : blockProj i₀ ν h = ν (h, i₀ h) :=
  sum_single_apply _ h


theorem deHom_monomial (hne : ∀ h, i₁ h ≠ i₀ h) {ν : κ × ι →₀ ℕ}
    (hdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ν (h, i) = 0) (a : K) :
    deHom i₀ i₁ (monomial ν a) = monomial (blockProj i₀ ν) a := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hblock : ∀ h : κ, ∏ i, deHom i₀ i₁ (X ((h, i) : κ × ι)) ^ ν (h, i)
      = (X h : MvPolynomial κ K) ^ ν (h, i₀ h) := by
    intro h
    rw [Finset.prod_eq_single_of_mem (i₀ h) (Finset.mem_univ _) (fun i _ hi ↦ ?_), deHom_X_i₀]
    by_cases h1 : i = i₁ h
    · rw [h1, deHom_X_i₁ i₀ i₁ (hne h), one_pow]
    · rw [deHom_X_other i₀ i₁ hi h1, hdrop h i hi h1, pow_zero]
  rw [monomial_eq_prod_X_pow, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    map_prod, Fintype.prod_prod_type]
  simp only [map_pow]
  rw [Finset.prod_congr rfl fun h _ ↦ hblock h, blockProj, prod_X_pow_eq_monomial_finset_sum,
    C_mul_monomial, mul_one]

end DeHom



section Compare

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (i₀ i₁ : κ → ι) {M : κ → ι → K}

omit [Fintype ι] [Fintype κ] in
theorem evalZeroAt_eq_self_iff {t : κ × ι} {P : MvPolynomial (κ × ι) K} :
    evalZeroAt t P = P ↔ ∀ ν ∈ P.support, ν t = 0 := by
  constructor
  · intro h ν hν
    rw [← h] at hν
    exact (coeff_evalZeroAt_ne_zero (mem_support_iff.mp hν)).1
  · intro h
    ext ν
    rw [coeff_evalZeroAt]
    split_ifs with hν
    · rfl
    · exact (notMem_support_iff.mp fun hc ↦ hν (h ν hc)).symm

omit [Fintype κ] [DecidableEq κ] in

theorem deHom_substFormInv (hne : ∀ h, i₁ h ≠ i₀ h) (hM1 : ∀ h, M h (i₀ h) = 1)
    (P : MvPolynomial (κ × ι) K) :
    deHom i₀ i₁ (substFormInv i₀ M P)
      = taylorAt (fun h ↦ -(M h (i₁ h))) (deHom i₀ i₁ P) := by
  have key : (deHom i₀ i₁).comp (substFormInv i₀ M)
      = (taylorAt (fun h ↦ -(M h (i₁ h)))).comp (deHom i₀ i₁) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    simp only [AlgHom.comp_apply]
    by_cases hi : i = i₀ h
    · subst hi
      have hsum : ∑ i ∈ univ.erase (i₀ h), deHom i₀ i₁ (C (M h i) * X ((h, i) : κ × ι))
          = C (M h (i₁ h)) := by
        rw [Finset.sum_eq_single_of_mem (i₁ h)
          (Finset.mem_erase.mpr ⟨hne h, Finset.mem_univ _⟩) (fun i hi hi1 ↦ ?_)]
        · rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
            deHom_X_i₁ i₀ i₁ (hne h), mul_one]
        · rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
            deHom_X_other i₀ i₁ (Finset.mem_erase.mp hi).1 hi1, mul_zero]
      rw [substFormInv_X_self, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        map_sub, deHom_X_i₀, map_sum, hsum, hM1 h, inv_one, map_one, one_mul,
        taylorAt_X]
      rw [map_neg]
      ring
    · rw [substFormInv_X_of_ne i₀ M hi]
      by_cases h1 : i = i₁ h
      · rw [h1, deHom_X_i₁ i₀ i₁ (hne h), map_one]
      · rw [deHom_X_other i₀ i₁ hi h1, map_zero]
  exact congrArg (fun f ↦ f P) key

omit [Fintype ι] [Fintype κ] in
theorem zeroAt_eq_self {t : κ × ι} (M : κ → ι → K) (ht : M t.1 t.2 = 0) : zeroAt t M = M := by
  obtain ⟨t₁, t₂⟩ := t
  funext h i
  simp only [zeroAt]
  split_ifs with hc
  · have h1 : h = t₁ := congrArg Prod.fst hc
    have h2 : i = t₂ := congrArg Prod.snd hc
    subst h1
    subst h2
    exact ht.symm
  · rfl

omit [DecidableEq κ] in

theorem deHom_coeff_correspondence (hne : ∀ h, i₁ h ≠ i₀ h) {r : κ → ℕ}
    {S : MvPolynomial (κ × ι) K} (hS : IsMultiHomogeneous r S)
    (hSdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ∀ ν ∈ S.support, ν (h, i) = 0) :
    (∀ ν ∈ S.support, (deHom i₀ i₁ S).coeff (blockProj i₀ ν) = S.coeff ν) ∧
      ∀ l : κ →₀ ℕ, (deHom i₀ i₁ S).coeff l ≠ 0 → ∃ ν ∈ S.support, blockProj i₀ ν = l := by
  classical
  have hdeHom : deHom i₀ i₁ S
      = ∑ ν ∈ S.support, monomial (blockProj i₀ ν) (S.coeff ν) := by
    conv_lhs => rw [S.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun ν hν ↦
      deHom_monomial i₀ i₁ hne (fun h i hi0 hi1 ↦ hSdrop h i hi0 hi1 ν hν) _
  have hpair : ∀ ν ∈ S.support, ∀ h, ν (h, i₀ h) + ν (h, i₁ h) = r h := by
    intro ν hν h
    rw [← hS (mem_support_iff.mp hν) h,
      ← Finset.sum_subset (Finset.subset_univ ({i₀ h, i₁ h} : Finset ι))
        (fun i _ hi ↦ hSdrop h i (fun hc ↦ hi (by simp [hc])) (fun hc ↦ hi (by simp [hc])) ν hν),
      Finset.sum_pair (Ne.symm (hne h))]
  have hinj : ∀ ν ∈ S.support, ∀ ν' ∈ S.support, blockProj i₀ ν = blockProj i₀ ν' → ν = ν' := by
    intro ν hν ν' hν' hbp
    ext p
    obtain ⟨h, i⟩ := p
    have h0 : ν (h, i₀ h) = ν' (h, i₀ h) := by
      rw [← blockProj_apply i₀ ν h, ← blockProj_apply i₀ ν' h, hbp]
    by_cases hi0 : i = i₀ h
    · rw [hi0]; exact h0
    · by_cases hi1 : i = i₁ h
      · have e1 := hpair ν hν h
        have e2 := hpair ν' hν' h
        rw [hi1]
        omega
      · rw [hSdrop h i hi0 hi1 ν hν, hSdrop h i hi0 hi1 ν' hν']
  refine ⟨fun ν hν ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hdeHom, coeff_sum, Finset.sum_eq_single_of_mem ν hν (fun ν' hν' hne' ↦ ?_)]
    · simp [coeff_monomial]
    · rw [coeff_monomial]
      exact if_neg (fun hc ↦ hne' (hinj ν' hν' ν hν hc))
  · by_contra hc
    push Not at hc
    rw [hdeHom, coeff_sum] at hl
    exact hl (Finset.sum_eq_zero fun ν hν ↦ by
      rw [coeff_monomial]
      exact if_neg (hc ν hν))

omit [DecidableEq κ] in

theorem formIndex_eq_index_deHom {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (hne : ∀ h, i₁ h ≠ i₀ h)
    (hM1 : ∀ h, M h (i₀ h) = 1) (hMdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → M h i = 0)
    {r : κ → ℕ} {Q : MvPolynomial (κ × ι) K} (hQ : IsMultiHomogeneous r Q)
    (hQdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ∀ ν ∈ Q.support, ν (h, i) = 0) :
    formIndex d M Q = index d (fun h ↦ -(M h (i₁ h))) (deHom i₀ i₁ Q) := by
  classical
  have hM0 : ∀ h, M h (i₀ h) ≠ 0 := fun h ↦ by rw [hM1 h]; exact one_ne_zero
  have hRdrop : ∀ (h : κ) (i : ι), i ≠ i₀ h → i ≠ i₁ h →
      ∀ ν ∈ (substFormInv i₀ M Q).support, ν (h, i) = 0 := by
    intro h i hi0 hi1
    have hQt : evalZeroAt ((h, i) : κ × ι) Q = Q :=
      evalZeroAt_eq_self_iff.mpr (fun ν hν ↦ hQdrop h i hi0 hi1 ν hν)
    have hcomm := evalZeroAt_substFormInv (t := ((h, i) : κ × ι)) M hi0 Q
    rw [hQt, zeroAt_eq_self M (hMdrop h i hi0 hi1)] at hcomm
    exact evalZeroAt_eq_self_iff.mp hcomm
  obtain ⟨hcoeff, hsurj⟩ :=
    deHom_coeff_correspondence i₀ i₁ hne (hQ.substFormInv i₀ M) hRdrop
  have hwt : ∀ ν : κ × ι →₀ ℕ,
      Finsupp.weight (fun h ↦ ENNReal.ofReal (d h)⁻¹) (blockProj i₀ ν)
        = Finsupp.weight (formWeight i₀ d) ν := by
    intro ν
    rw [weight_formWeight hd, Finsupp.weight_ofReal_inv d hd,
      Finsupp.sum_fintype _ _ (by simp)]
    exact congrArg _ (Finset.sum_congr rfl fun h _ ↦ by rw [blockProj_apply])
  have hord : weightedOrder (formWeight i₀ d) (substFormInv i₀ M Q)
      = weightedOrder (fun h ↦ ENNReal.ofReal (d h)⁻¹)
          (deHom i₀ i₁ (substFormInv i₀ M Q)) := by
    refine le_antisymm (le_weightedOrder fun l hl ↦ ?_) (le_weightedOrder fun ν hν ↦ ?_)
    · obtain ⟨ν, hν, rfl⟩ := hsurj l hl
      rw [hwt]
      exact weightedOrder_le_of_coeff_ne_zero (mem_support_iff.mp hν)
    · rw [← hwt ν]
      exact weightedOrder_le_of_coeff_ne_zero
        (by rw [hcoeff ν (mem_support_iff.mpr hν)]; exact hν)
  rw [formIndex_eq_weightedOrder hd hM0, index_eq_weightedOrder d hd,
    ← deHom_substFormInv i₀ i₁ hne hM1]
  exact hord

end Compare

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

-- Source module DiophantineApproximation/GeneralizedRothLemma.lean
section




section

noncomputable section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Fintype ι] [DecidableEq ι]


theorem mulHeight_le_prod_mulHeight₁_div (b : ι → K) (i₀ : ι) (hb : b i₀ ≠ 0) :
    mulHeight b ≤ ∏ i ∈ univ.erase i₀, mulHeight₁ (b i / b i₀) := by
  classical
  have hci₀ : b i₀ / b i₀ = 1 := div_self hb
  have hbc : mulHeight (fun i ↦ b i / b i₀) = mulHeight b := by
    have hsmul : (fun i ↦ b i / b i₀) = (b i₀)⁻¹ • b := by
      funext i
      simp [div_eq_inv_mul, mul_comm]
    rw [hsmul, mulHeight_smul_eq_mulHeight b (inv_ne_zero hb)]
  have hx : ∀ a : {i : ι // i ∈ univ.erase i₀},
      (![b a.val / b i₀, 1] : Fin 2 → K) ≠ 0 := by
    intro a hc0
    have h1 := congrFun hc0 1
    simp at h1
  have htab := mulHeight_fun_prod_eq (x := fun a : {i : ι // i ∈ univ.erase i₀} ↦
    (![b a.val / b i₀, 1] : Fin 2 → K)) hx
  have hcomp : (fun i ↦ b i / b i₀)
      = (fun I : {i : ι // i ∈ univ.erase i₀} → Fin 2 ↦
          ∏ a, (![b a.val / b i₀, 1] : Fin 2 → K) (I a)) ∘
        (fun i ↦ fun a : {i : ι // i ∈ univ.erase i₀} ↦ if a.val = i then 0 else 1) := by
    funext i
    simp only [Function.comp_apply]
    by_cases hi : i = i₀
    · rw [hi, hci₀]
      refine (Finset.prod_eq_one fun a _ ↦ ?_).symm
      have hane : a.val ≠ i₀ := (Finset.mem_erase.mp a.prop).1
      simp [hane]
    · have hmem : i ∈ univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      rw [Finset.prod_eq_single_of_mem (⟨i, hmem⟩ : {i : ι // i ∈ univ.erase i₀})
        (Finset.mem_univ _) (fun a _ ha ↦ ?_)]
      · simp
      · have hav : a.val ≠ i := fun hc2 ↦ ha (Subtype.ext hc2)
        simp [hav]
  rw [← hbc, hcomp]
  refine le_trans (mulHeight_comp_le _ _) ?_
  rw [htab, ← Finset.prod_coe_sort (univ.erase i₀) (fun i ↦ mulHeight₁ (b i / b i₀))]
  exact le_of_eq (Finset.prod_congr rfl fun a _ ↦ (mulHeight₁_eq_mulHeight _).symm)


theorem exists_logHeight_le_mul_logHeight₁_div (b : ι → K) (i₀ : ι) (hb : b i₀ ≠ 0)
    (hne : (univ.erase i₀).Nonempty) :
    ∃ i₁, i₁ ≠ i₀ ∧
      logHeight b ≤ (#(univ.erase i₀) : ℝ) * logHeight₁ (b i₁ / b i₀) := by
  classical
  obtain ⟨i₁, hi₁, hmax⟩ :=
    Finset.exists_max_image (univ.erase i₀) (fun i ↦ logHeight₁ (b i / b i₀)) hne
  refine ⟨i₁, (Finset.mem_erase.mp hi₁).1, ?_⟩
  have h1 : logHeight b ≤ ∑ i ∈ univ.erase i₀, logHeight₁ (b i / b i₀) := by
    simp only [logHeight_eq_log_mulHeight, logHeight₁_eq_log_mulHeight₁]
    rw [← Real.log_prod (fun i (_ : i ∈ univ.erase i₀) ↦ (mulHeight₁_pos (b i / b i₀)).ne')]
    exact Real.log_le_log (mulHeight_pos b) (mulHeight_le_prod_mulHeight₁_div b i₀ hb)
  refine h1.trans ?_
  have h2 := Finset.sum_le_card_nsmul (univ.erase i₀) (fun i ↦ logHeight₁ (b i / b i₀))
    (logHeight₁ (b i₁ / b i₀)) hmax
  rwa [nsmul_eq_mul] at h2

end Height


namespace MvPolynomial



variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem mulHeight_le_of_coeff_subfamily {σ τ : Type*} {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : ∀ ν ∈ P.support, ∃ μ ∈ Q.support, P.coeff ν = Q.coeff μ) :
    P.mulHeight ≤ Q.mulHeight := by
  classical
  choose f hf hval using h
  rw [MvPolynomial.mulHeight, MvPolynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_subtype (AddMonoidAlgebra.coeff P) (le_of_eq rfl),
    Finsupp.mulHeight_eq_mulHeight_subtype (AddMonoidAlgebra.coeff Q) (le_of_eq rfl)]
  have key := Height.mulHeight_comp_le
      (fun ν : {ν // ν ∈ (AddMonoidAlgebra.coeff P).support} ↦ (⟨f ν.val ν.prop, hf ν.val ν.prop⟩ :
        {μ // μ ∈ (AddMonoidAlgebra.coeff Q).support}))
      (fun μ : {μ // μ ∈ (AddMonoidAlgebra.coeff Q).support} ↦ (AddMonoidAlgebra.coeff Q) μ.val)
  refine le_trans (le_of_eq ?_) key
  exact congrArg Height.mulHeight (_root_.funext fun ν ↦ hval ν.val ν.prop)

theorem logHeight_le_of_coeff_subfamily {σ τ : Type*} {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : ∀ ν ∈ P.support, ∃ μ ∈ Q.support, P.coeff ν = Q.coeff μ) :
    P.logHeight ≤ Q.logHeight :=
  Real.log_le_log (Finsupp.mulHeight_pos _) (mulHeight_le_of_coeff_subfamily h)






















end MvPolynomial

end
end
end

section

noncomputable section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

section

namespace MvPolynomial
end MvPolynomial

open MvPolynomial

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

section Main

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Layer 5.3. The generalized Roth lemma** (Bombieri–Gubler, Lemma 7.5.19): a nonzero
multihomogeneous polynomial of multidegree at most `d`, with degrees dropping by a factor `σ` at
every step and linear forms whose heights are large against the height of the polynomial, has
index at most `2 (m + 1) σ ^ ((1 / 2) ^ m)` along those forms. -/
theorem solution {n m : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {d : Fin (m + 1) → ℕ} (hd1 : ∀ h, 1 ≤ d h)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hratio : ∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc)
    {r : Fin (m + 1) → ℕ} {P : MvPolynomial (Fin (m + 1) × ι) K} (hP0 : P ≠ 0)
    (hP : IsMultiHomogeneous r P) (hrd : ∀ h, r h ≤ d h)
    {M : Fin (m + 1) → ι → K} (hM : ∀ h, M h ≠ 0)
    (hheight : ∀ h, (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)
      ≤ d h * Height.logHeight (M h)) :
    formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1) * σ ^ ((1 / 2 : ℝ) ^ m)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  obtain ⟨N, hNeq, hN1, hNH⟩ : ∃ N : Fin (m + 1) → ι → K,
      formIndex (fun h ↦ (d h : ℝ)) N P = formIndex (fun h ↦ (d h : ℝ)) M P ∧
        (∀ h, N h (i₀ h) = 1) ∧ (∀ h, Height.logHeight (N h) = Height.logHeight (M h)) :=
    ⟨fun h i ↦ (M h (i₀ h))⁻¹ * M h i, formIndex_smul (fun h ↦ inv_ne_zero (hi₀ h)) P,
      fun h ↦ inv_mul_cancel₀ (hi₀ h),
      fun h ↦ Height.logHeight_smul_eq_logHeight (M h) (inv_ne_zero (hi₀ h))⟩
  have hN0 : ∀ h, N h (i₀ h) ≠ 0 := fun h ↦ by rw [hN1 h]; exact one_ne_zero
  have hchoice : ∀ h, ∃ i₁, i₁ ≠ i₀ h ∧
      Height.logHeight (N h) ≤ (n : ℝ) * Height.logHeight₁ (N h i₁) := by
    intro h
    have hcarde : #(univ.erase (i₀ h)) = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      omega
    have hnee : (univ.erase (i₀ h)).Nonempty := by
      rw [← Finset.card_pos, hcarde]
      omega
    obtain ⟨i₁, hi₁ne, hi₁le⟩ :=
      Height.exists_logHeight_le_mul_logHeight₁_div (N h) (i₀ h) (hN0 h) hnee
    exact ⟨i₁, hi₁ne, by rwa [hcarde, hN1 h, div_one] at hi₁le⟩
  choose i₁ hi₁ne hi₁le using hchoice
  obtain ⟨T, hTmem⟩ : ∃ T : Finset (Fin (m + 1) × ι),
      ∀ t : Fin (m + 1) × ι, t ∈ T ↔ (t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1) :=
    ⟨univ.filter (fun t ↦ t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1), fun t ↦ by simp⟩
  obtain ⟨k, Q, hkzero, hQ0, hQcoeff, hQsupp, ⟨r', hr', hQhom⟩, hidx⟩ :=
    exists_elimination (d := fun h ↦ (d h : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (i₀ := i₀) T
      (fun t htT ↦ ((hTmem t).mp htT).1) N hN0 r P hP0 hP
  have hM1 : ∀ h, zeroOut T N h (i₀ h) = 1 := fun h ↦ by
    rw [zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).1 rfl), hN1 h]
  have hMi₁ : ∀ h, zeroOut T N h (i₁ h) = N h (i₁ h) := fun h ↦
    zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).2 rfl)
  have hMdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → zeroOut T N h i = 0 := fun h i h0 h1 ↦
    zeroOut_apply_of_mem N ((hTmem _).mpr ⟨h0, h1⟩)
  have hQdrop : ∀ (h : Fin (m + 1)) (i : ι), i ≠ i₀ h → i ≠ i₁ h →
      ∀ ν ∈ Q.support, ν (h, i) = 0 :=
    fun h i h0 h1 ν hν ↦ hQsupp (h, i) ((hTmem _).mpr ⟨h0, h1⟩) ν hν
  have heq := formIndex_eq_index_deHom i₀ i₁ (d := fun h ↦ (d h : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) hi₁ne hM1 hMdrop hQhom hQdrop
  obtain ⟨hcorr, hsurj⟩ := deHom_coeff_correspondence i₀ i₁ hi₁ne hQhom hQdrop
  have hQ'0 : deHom i₀ i₁ Q ≠ 0 := by
    obtain ⟨ν₀, hν₀⟩ : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hQ0 (support_eq_empty.mp hc)
    intro hc
    refine (mem_support_iff.mp hν₀) ?_
    rw [← hcorr ν₀ hν₀, hc]
    simp
  have hQ'deg : ∀ h, (deHom i₀ i₁ Q).degreeOf h ≤ d h := by
    intro h
    rw [degreeOf_le_iff]
    intro l hl
    obtain ⟨ν, hν, rfl⟩ := hsurj l (mem_support_iff.mp hl)
    rw [blockProj_apply]
    calc ν (h, i₀ h) ≤ ∑ i, ν (h, i) :=
          Finset.single_le_sum (f := fun i ↦ ν (h, i)) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
      _ = r' h := hQhom (mem_support_iff.mp hν) h
      _ ≤ r h := hr' h
      _ ≤ d h := hrd h
  have hlh : (deHom i₀ i₁ Q).logHeight ≤ P.logHeight := by
    refine logHeight_le_of_coeff_subfamily fun l hl ↦ ?_
    obtain ⟨ν, hν, rfl⟩ := hsurj l (mem_support_iff.mp hl)
    refine ⟨ν + k, ?_, ?_⟩
    · rw [mem_support_iff, ← hQcoeff ν (mem_support_iff.mp hν)]
      exact mem_support_iff.mp hν
    · rw [hcorr ν hν, hQcoeff ν (mem_support_iff.mp hν)]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrothheight : ∀ h, (deHom i₀ i₁ Q).logHeight + 4 * (m + 1) * d 0 * totalWeight K
      ≤ σ * (d h * Height.logHeight₁ (-(zeroOut T N h (i₁ h)))) := by
    intro h
    rw [hMi₁ h, Height.logHeight₁_neg]
    have hstep : (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)
        ≤ (d h : ℝ) * ((n : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
      refine le_trans (hheight h) ?_
      rw [← hNH h]
      exact mul_le_mul_of_nonneg_left (hi₁le h) (Nat.cast_nonneg _)
    have hA : P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
        ≤ σ * ((d h : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
      have hfac : (0 : ℝ) < σ / (n : ℝ) := div_pos hσ0 hnpos
      have h3 := mul_le_mul_of_nonneg_left hstep hfac.le
      calc P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
          = (σ / (n : ℝ)) * ((n : ℝ) * σ⁻¹ *
              (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)) := by
            field_simp
        _ ≤ (σ / (n : ℝ)) * ((d h : ℝ) * ((n : ℝ) * Height.logHeight₁ (N h (i₁ h)))) := h3
        _ = σ * ((d h : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
            field_simp
    linarith
  have hroth := index_le_of_degree_ratio hd1 hσ0 hσ1 hratio hQ'0 hQ'deg
    (fun h ↦ -(zeroOut T N h (i₁ h))) hrothheight
  rw [← hNeq]
  exact le_trans hidx (le_trans (le_of_eq heq) hroth)

end Main

end

end

end
