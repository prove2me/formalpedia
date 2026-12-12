-- Prove2me | solution 1 for NumberField.exists_forall_not_chain
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T07:01:12.79431+00:00
-- url     : https://prove2.me/submissions/a3913e2b-73e5-4fec-8065-b2e88844ac16

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data
import Theorems.hex_76.hex_67.Thm_MvPolynomial_exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero
import Theorems.hex_83.hex_f5.Thm_MvPolynomial_formIndex_le_of_degree_ratio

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
-/

-- Source module DiophantineApproximation/LogComparison.lean
section




section


theorem Real.exists_le_and_mul_log_add_lt {B E c D₁ : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ D : ℝ, D₁ ≤ D ∧ 0 < D ∧ B * Real.log (D + 2) + E < c * D := by
  set t : ℝ := 4 * B / c + 1 with htdef
  have ht0 : (0 : ℝ) < t := by positivity
  have hBt : B / t ≤ c / 4 := by
    rw [div_le_div_iff₀ ht0 (by norm_num), htdef]
    field_simp
    nlinarith
  set D : ℝ := max (max D₁ 1) ((c / 2 + B * Real.log t + E + 1) * 4 / (3 * c)) with hDdef
  have hD1 : D₁ ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD0 : (1 : ℝ) ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hDbig : (c / 2 + B * Real.log t + E + 1) * 4 / (3 * c) ≤ D := le_max_right _ _
  refine ⟨D, hD1, by linarith, ?_⟩
  have hlog : Real.log (D + 2) ≤ (D + 2) / t + Real.log t - 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (D + 2) / t) (by positivity)
    rw [Real.log_div (by linarith) ht0.ne'] at h
    linarith
  have hstep : B * Real.log (D + 2) ≤ (c / 4) * (D + 2) + B * Real.log t := by
    calc B * Real.log (D + 2) ≤ B * ((D + 2) / t + Real.log t - 1) := by
          exact mul_le_mul_of_nonneg_left hlog hB
      _ = (B / t) * (D + 2) + B * Real.log t - B := by field_simp
      _ ≤ (c / 4) * (D + 2) + B * Real.log t - B := by
          have : (B / t) * (D + 2) ≤ (c / 4) * (D + 2) :=
            mul_le_mul_of_nonneg_right hBt (by linarith)
          linarith
      _ ≤ (c / 4) * (D + 2) + B * Real.log t := by linarith
  have hfin : (c / 2 + B * Real.log t + E + 1) ≤ (3 * c / 4) * D := by
    rw [div_le_iff₀ (by positivity)] at hDbig
    nlinarith
  nlinarith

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

section LinearIndependent

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]


theorem linearIndependent_fin1 {f : Fin 1 → V} : LinearIndependent K f ↔ f 0 ≠ 0 :=
  linearIndependent_unique_iff

end LinearIndependent

namespace exteriorPower

























section Plucker

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]




theorem plucker_apply (k : ℕ) (v : Fin k → (ι → R)) (s : Set.powersetCard ι k) :
    plucker k v s = (Matrix.of fun i j ↦ v i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
  rw [plucker, Basis.equivFun_apply, basis_repr_apply, ιMultiDual_apply_ιMulti]
  simp






theorem plucker_one_ofSingleton (x : ι → R) (i : ι) :
    plucker 1 ![x] (Set.powersetCard.ofSingleton i) = x i := by
  rw [plucker_apply, Matrix.det_fin_one]
  simp [Set.powersetCard.ofSingleton, Set.powersetCard.ofFinEmbEquiv_symm_apply]


theorem plucker_one_comp (x : ι → R) : plucker 1 ![x] ∘ Set.powersetCard.ofSingleton = x :=
  funext (plucker_one_ofSingleton x)




theorem plucker_eq_smul_iff (k : ℕ) (c : R) (v w : Fin k → (ι → R)) :
    plucker k v = c • plucker k w ↔ ιMulti R k v = c • ιMulti R k w := by
  rw [plucker, plucker, ← map_smul]
  exact (LinearEquiv.injective _).eq_iff



variable {K : Type*} [Field K] {k : ℕ} {v : Fin k → (ι → K)}






theorem plucker_one_ne_zero {x : ι → K} (hx : x ≠ 0) : plucker 1 ![x] ≠ 0 :=
  plucker_ne_zero (linearIndependent_fin1.2 (by simpa using hx))

end Plucker

end exteriorPower

namespace Submodule

open exteriorPower











variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}


private lemma exists_plucker_eq_smul (hV : finrank K V = k) (b b' : Basis (Fin k) K V) :
    ∃ c : K, plucker k (fun i ↦ ((b' i : ι → K))) = c • plucker k fun i ↦ ((b i : ι → K)) := by
  have h1 : finrank K (⋀[K]^k V) = 1 := by rw [exteriorPower.finrank_eq, hV, Nat.choose_self]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (ιMulti K k ⇑b)
    (ιMulti_ne_zero b.linearIndependent)).1 h1 (ιMulti K k ⇑b')
  refine ⟨c, (plucker_eq_smul_iff ..).2 ?_⟩
  have := congrArg (exteriorPower.map k V.subtype) hc
  rwa [map_smul, map_apply_ιMulti, map_apply_ιMulti, eq_comm] at this




theorem pluckerPoint_eq_mk (hV : finrank K V = k) (b : Basis (Fin k) K V)
    (hb : plucker k (fun i ↦ ((b i : ι → K))) ≠ 0) :
    pluckerPoint V hV = Projectivization.mk K (plucker k fun i ↦ ((b i : ι → K))) hb := by
  obtain ⟨c, hc⟩ := exists_plucker_eq_smul hV b (finBasisOfFinrankEq K V hV)
  refine ((Projectivization.mk_eq_mk_iff' K _ _ _ hb).2 ⟨c, hc.symm⟩)


theorem pluckerPoint_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v)
    (hV : finrank K (Submodule.span K (Set.range v)) = k) :
    pluckerPoint (Submodule.span K (Set.range v)) hV =
      Projectivization.mk K (plucker k v) (plucker_ne_zero hv) := by
  have hfun : (fun i ↦ ((Basis.span hv i : ι → K))) = v :=
    _root_.funext fun i ↦ congrArg Subtype.val (Basis.span_apply hv i)
  rw [pluckerPoint_eq_mk hV (Basis.span hv) (by rw [hfun]; exact plucker_ne_zero hv)]
  simp only [hfun]


theorem pluckerPoint_congr {V W : Submodule K (ι → K)} (h : V = W) (hV : finrank K V = k)
    (hW : finrank K W = k) : pluckerPoint V hV = pluckerPoint W hW := by
  subst h
  rfl


theorem pluckerPoint_span_singleton {x : ι → K} (hx : x ≠ 0)
    (hV : finrank K (Submodule.span K {x}) = 1) :
    pluckerPoint (Submodule.span K {x}) hV =
      Projectivization.mk K (plucker 1 ![x]) (plucker_one_ne_zero hx) := by
  have hr : Submodule.span K (Set.range ![x]) = Submodule.span K {x} := by simp
  have hV' : finrank K (Submodule.span K (Set.range ![x])) = 1 := by rw [hr]; exact hV
  rw [← pluckerPoint_congr hr hV' hV]
  exact pluckerPoint_span_range (linearIndependent_fin1.2 (by simpa using hx)) hV'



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



end Set.powersetCard

namespace Projectivization

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Finite ι]





end Projectivization

namespace Submodule

open exteriorPower









variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}



section Relative

variable [Height.AdmissibleAbsValues K]


noncomputable def mulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.mulHeight (V.pluckerPoint rfl)




theorem mulHeight_eq_mulHeight_pluckerPoint (hV : finrank K V = k) :
    V.mulHeight = Projectivization.mulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl



theorem logHeight_eq_log_mulHeight (V : Submodule K (ι → K)) :
    V.logHeight = Real.log V.mulHeight :=
  Projectivization.logHeight_eq_log_mulHeight _


















theorem mulHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).mulHeight = Height.mulHeight x := by
  have hV : finrank K (span K {x} : Submodule K (ι → K)) = 1 := finrank_span_singleton hx
  rw [mulHeight_eq_mulHeight_pluckerPoint hV, pluckerPoint_span_singleton hx hV,
    Projectivization.mulHeight_mk,
    ← Height.mulHeight_comp_equiv Set.powersetCard.ofSingleton (plucker 1 ![x]), plucker_one_comp]


theorem logHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).logHeight = Height.logHeight x := by
  rw [logHeight_eq_log_mulHeight, mulHeight_span_singleton hx,
    Height.logHeight_eq_log_mulHeight]


theorem mulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).mulHeight = Height.mulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [mulHeight_eq_mulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.mulHeight_mk]



end Relative





























































































end Submodule















end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/RowSpace.lean
section




section

namespace Matrix

open _root_.Module Submodule exteriorPower



section Minors

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}


theorem plucker_row_eq_det_submatrix (A : Matrix (Fin m) ι R) (s : Set.powersetCard ι m) :
    plucker m A.row s =
      (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rfl



end Minors








































































































end Matrix















end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/Duality.lean
section




section

open Finset Module Set.powersetCard exteriorPower

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}


theorem mulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    mulHeight y = mulHeight x := by
  have hv (v : AbsoluteValue K ℝ) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi, v.map_neg]
  have hzero : y = 0 ↔ x = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine ⟨fun h0 i ↦ ?_, fun h0 i ↦ ?_⟩ <;> rcases h i with hi | hi
    · rw [← hi]; exact h0 i
    · have := h0 i; rw [hi, neg_eq_zero] at this; exact this
    · rw [hi, h0 i]
    · rw [hi, h0 i, neg_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero.2 rfl]
  · have hy : y ≠ 0 := fun h0 ↦ hx (hzero.1 h0)
    rw [mulHeight_eq hx, mulHeight_eq hy]
    congr 1
    · exact congrArg Multiset.prod (Multiset.map_congr rfl fun v _ ↦ iSup_congr (hv v))
    · exact finprod_congr fun v ↦ iSup_congr (hv v.val)



end Height

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*}





















end NumberField

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {k l : ℕ}


private lemma mul_eq_submatrix_mul_submatrix {m p r : Type*} [Fintype r]
    (X : Matrix m ι R) (Y : Matrix ι p R) (e : r ≃ ι) :
    X * Y = X.submatrix id e * Y.submatrix e id := by
  rw [Matrix.submatrix_mul_equiv X Y id e id, Matrix.submatrix_id_id]

variable [LinearOrder ι]


private noncomputable def enumEquiv {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    Fin k ⊕ Fin l ≃ ι :=
  (Equiv.sumCongr (s.orderIsoOfFin hs).toEquiv
    ((sᶜ.orderIsoOfFin hsc).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ s))

private lemma enumEquiv_inl {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (a : Fin k) :
    enumEquiv hs hsc (Sum.inl a) = s.orderEmbOfFin hs a :=
  Finset.coe_orderIsoOfFin_apply s hs a

private lemma enumEquiv_inr {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (b : Fin l) :
    enumEquiv hs hsc (Sum.inr b) = sᶜ.orderEmbOfFin hsc b :=
  Finset.coe_orderIsoOfFin_apply sᶜ hsc b


private theorem det_submatrix_inl_eq_mul (C D : Matrix (Fin k ⊕ Fin l) ι R) (hCD : C * Dᵀ = 1)
    {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det
      = (C.submatrix id (enumEquiv hs hsc)).det *
          ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc)).det := by
  classical
  have hdual (r c : Fin k ⊕ Fin l) :
      ∑ i, C r i * D c i = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) R) r c := by
    rw [← hCD, Matrix.mul_apply]
    rfl
  set E : Matrix ι (Fin k ⊕ Fin l) R :=
    Matrix.of fun i r ↦ Sum.elim (fun a ↦ if i = s.orderEmbOfFin hs a then 1 else 0)
      (fun b ↦ D (Sum.inr b) i) r with hE
  have hCE : C * E = Matrix.fromBlocks
      ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)) 0
      ((C.submatrix Sum.inr id).submatrix id (s.orderEmbOfFin hs)) 1 := by
    ext r c
    rcases c with a | b
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, mul_ite, Finset.sum_ite_eq' Finset.univ]
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, hdual _ (Sum.inr b), Matrix.one_apply]
  have hEσ : E.submatrix (enumEquiv hs hsc) id = Matrix.fromBlocks 1
      (Matrix.of fun a' b ↦ D (Sum.inr b) (s.orderEmbOfFin hs a')) 0
      ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc))ᵀ := by
    ext r c
    rcases r with a' | b' <;> rcases c with a | b
    · simp only [Matrix.submatrix_apply, id_eq, enumEquiv_inl, hE, Matrix.of_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      exact if_congr ⟨fun h ↦ (s.orderEmbOfFin hs).injective h, fun h ↦ by rw [h]⟩ rfl rfl
    · simp [hE, enumEquiv_inl]
    · have hne : sᶜ.orderEmbOfFin hsc b' ≠ s.orderEmbOfFin hs a := by
        intro hcon
        have h1 : sᶜ.orderEmbOfFin hsc b' ∈ sᶜ := sᶜ.orderEmbOfFin_mem hsc b'
        rw [hcon, Finset.mem_compl] at h1
        exact h1 (s.orderEmbOfFin_mem hs a)
      simp [hE, enumEquiv_inr, hne]
    · simp [hE, enumEquiv_inr, Matrix.transpose_apply]
  have hdet : (C * E).det = ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det := by
    rw [hCE, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [← hdet, mul_eq_submatrix_mul_submatrix C E (enumEquiv hs hsc), Matrix.det_mul, hEσ,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_transpose]

end Matrix

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {r : Type*} [Fintype r] [DecidableEq r]

omit [Fintype ι] in

private lemma det_submatrix_equiv_eq_or_eq_neg (X : Matrix r ι K) (e₁ e₂ : r ≃ ι) :
    (X.submatrix id e₁).det = (X.submatrix id e₂).det ∨
      (X.submatrix id e₁).det = -(X.submatrix id e₂).det := by
  have h : X.submatrix id e₁ = (X.submatrix id e₂).submatrix id (e₁.trans e₂.symm) := by
    ext i j
    simp
  rw [h, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e₁.trans e₂.symm)) with hs | hs <;> rw [hs] <;> simp


private lemma isUnit_det_submatrix_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) (e : r ≃ ι) : IsUnit (C.submatrix id e).det :=
  IsUnit.of_mul_eq_one ((Dᵀ).submatrix e id).det <| by
    rw [← Matrix.det_mul, ← mul_eq_submatrix_mul_submatrix, hCD, Matrix.det_one]

omit [Fintype r] in

private lemma linearIndependent_row_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) : LinearIndependent K C.row := by
  refine linearIndependent_iff'.2 fun t g hg i hi ↦ ?_
  have h := congrArg (· ⬝ᵥ D.row i) hg
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h
  rw [Finset.sum_congr rfl fun j _ ↦ by
    rw [show C.row j ⬝ᵥ D.row i = (C * Dᵀ) j i from rfl, hCD]] at h
  simpa [Matrix.one_apply, Finset.sum_ite_eq' t, hi] using h


private lemma eq_sum_dotProduct_smul_row {C D : Matrix r ι K} (hCD : C * Dᵀ = 1)
    (hcard : Fintype.card r = Fintype.card ι) (x : ι → K) :
    x = ∑ j, (C.row j ⬝ᵥ x) • D.row j := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  have hsq : (Dᵀ.submatrix e id) * (C.submatrix id e) = 1 := by
    refine mul_eq_one_comm.1 ?_
    rw [← mul_eq_submatrix_mul_submatrix, hCD]
  have hDC : Dᵀ * C = 1 := by
    have hsub : (Dᵀ * C).submatrix e e = (Dᵀ.submatrix e id) * (C.submatrix id e) := by
      ext a b
      simp [Matrix.mul_apply]
    have h : (Dᵀ * C).submatrix e e = (1 : Matrix ι ι K).submatrix e e := by
      rw [hsub, hsq, Matrix.submatrix_one_equiv]
    have h2 := congrArg (fun M ↦ M.submatrix e.symm e.symm) h
    simpa [Matrix.submatrix_submatrix] using h2
  funext i
  have hx : x i = ∑ a, (Dᵀ * C) i a * x a := by
    rw [hDC]
    simp [Matrix.one_apply, Finset.sum_ite_eq]
  rw [hx, Finset.sum_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.row, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

end Matrix

namespace Submodule

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {k l : ℕ}


theorem mem_comap_piEquiv_dualAnnihilator {V : Submodule K (ι → K)} {x : ι → K} :
    x ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ↔ ∀ v ∈ V, v ⬝ᵥ x = 0 := by
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  refine forall₂_congr fun v _ ↦ ?_
  rw [show ((Module.piEquiv ι K K).toLinearMap x) v = Module.piEquiv ι K K x v from rfl,
    Module.piEquiv_apply_apply]
  simp [dotProduct]




private lemma span_le_ker_piEquiv {s : Set (ι → K)} {x : ι → K} (h : ∀ v ∈ s, v ⬝ᵥ x = 0) :
    span K s ≤ LinearMap.ker (Module.piEquiv ι K K x) := by
  rw [Submodule.span_le]
  intro v hv
  simpa only [SetLike.mem_coe, LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul,
    dotProduct] using h v hv


private lemma exists_dual_matrices (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ C D : Matrix (Fin k ⊕ Fin l) ι K, C * Dᵀ = 1 ∧
      span K (Set.range (C.submatrix Sum.inl id).row) = V := by
  classical
  obtain ⟨W, hW⟩ := V.exists_isCompl
  have hWrank : finrank K W = l := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, hk, Module.finrank_pi] at h
    omega
  let bV := Module.finBasisOfFinrankEq K V hk
  let bW := Module.finBasisOfFinrankEq K W hWrank
  let c : Module.Basis (Fin k ⊕ Fin l) K (ι → K) :=
    (bV.prod bW).map (V.prodEquivOfIsCompl W hW)
  have hcl (a : Fin k) : c (Sum.inl a) = (bV a : ι → K) := by
    simp only [c, Module.Basis.map_apply]
    rw [show (bV.prod bW) (Sum.inl a) = ((bV a : V), (0 : W)) from
      Prod.ext (bV.prod_apply_inl_fst bW a) (bV.prod_apply_inl_snd bW a)]
    simp [V.coe_prodEquivOfIsCompl' W hW ((bV a : V), (0 : W))]
  refine ⟨Matrix.of fun r ↦ (c r), Matrix.of fun s i ↦ c.coord s (Pi.basisFun K ι i), ?_, ?_⟩
  · ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : ∑ i, c r i * c.coord s (Pi.basisFun K ι i) = c.coord s (c r) := by
      conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (c r)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, smul_eq_mul, Pi.basisFun_repr]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [this, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  · have hrange : Set.range ((Matrix.of fun r ↦ (c r) : Matrix (Fin k ⊕ Fin l) ι K).submatrix
        Sum.inl id).row = V.subtype '' (Set.range bV) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (_root_.funext fun a ↦ hcl a)
    rw [hrange, Submodule.span_image, bV.span_eq, Submodule.map_top,
      Submodule.range_subtype]

variable [LinearOrder ι]

omit [LinearOrder ι] in

private lemma span_range_inr_row_eq {V : Submodule K (ι → K)} {C D : Matrix (Fin k ⊕ Fin l) ι K}
    (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι)
    (hV : span K (Set.range (C.submatrix Sum.inl id).row) = V) :
    span K (Set.range (D.submatrix Sum.inr id).row)
      = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
  have hdual (r t : Fin k ⊕ Fin l) :
      C.row r ⬝ᵥ D.row t = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K) r t := by
    rw [← hCD]
    rfl
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_
  · rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, mem_comap_piEquiv_dualAnnihilator]
    intro v hv
    rw [← hV] at hv
    have hker := span_le_ker_piEquiv (s := Set.range (C.submatrix Sum.inl id).row)
      (x := (D.submatrix Sum.inr id).row b) (fun y hy ↦ ?_) hv
    · simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct]
        using hker
    · obtain ⟨a, rfl⟩ := hy
      rw [show (C.submatrix Sum.inl id).row a ⬝ᵥ (D.submatrix Sum.inr id).row b
        = C.row (Sum.inl a) ⬝ᵥ D.row (Sum.inr b) from rfl, hdual]
      simp
  · rw [mem_comap_piEquiv_dualAnnihilator] at hx
    have hzero (a : Fin k) : C.row (Sum.inl a) ⬝ᵥ x = 0 :=
      hx _ (hV ▸ Submodule.subset_span ⟨a, rfl⟩)
    have hmem : (∑ j, (C.row j ⬝ᵥ x) • D.row j)
        ∈ span K (Set.range (D.submatrix Sum.inr id).row) := by
      rw [Fintype.sum_sum_type]
      simp only [hzero, zero_smul, Finset.sum_const_zero, zero_add]
      exact Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    rwa [← Matrix.eq_sum_dotProduct_smul_row hCD hcard x] at hmem


theorem exists_plucker_eq_plucker_compl (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ (v : Fin k → (ι → K)) (w : Fin l → (ι → K)) (c : K), c ≠ 0 ∧
      LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        exteriorPower.plucker k v s
            = c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s) ∨
          exteriorPower.plucker k v s
            = -(c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s)) := by
  classical
  obtain ⟨C, D, hCD, hV⟩ := exists_dual_matrices V hk hlk
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨e₀⟩ := Fintype.truncEquivOfCardEq hcard
  have hDC : D * Cᵀ = 1 := by
    have h := congrArg Matrix.transpose hCD
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  refine ⟨(C.submatrix Sum.inl id).row, (D.submatrix Sum.inr id).row, (C.submatrix id e₀).det,
    (Matrix.isUnit_det_submatrix_of_mul_transpose_eq_one hCD e₀).ne_zero,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hCD).comp _ Sum.inl_injective,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hDC).comp _ Sum.inr_injective,
    hV, span_range_inr_row_eq hCD hlk hV, fun s ↦ ?_⟩
  have hs : (s : Finset ι).card = k := Set.powersetCard.card_eq s
  have hsc : ((s : Finset ι))ᶜ.card = l := by
    rw [Finset.card_compl, hs]
    omega
  rw [Matrix.plucker_row_eq_det_submatrix, Matrix.plucker_row_eq_det_submatrix,
    Matrix.det_submatrix_inl_eq_mul C D hCD hs hsc]
  rcases Matrix.det_submatrix_equiv_eq_or_eq_neg C (Matrix.enumEquiv hs hsc) e₀ with hsign | hsign
  · refine Or.inl ?_
    rw [hsign]
    rfl
  · refine Or.inr ?_
    rw [hsign, neg_mul]
    rfl

end Submodule

namespace Submodule

open Matrix exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]


private lemma exists_plucker_pair (V : Submodule K (ι → K)) :
    ∃ (k l : ℕ) (hlk : l + k = Fintype.card ι) (v : Fin k → (ι → K)) (w : Fin l → (ι → K))
      (c : K), c ≠ 0 ∧ LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        plucker k v s = c * plucker l w (Set.powersetCard.compl hlk s) ∨
          plucker k v s = -(c * plucker l w (Set.powersetCard.compl hlk s)) := by
  have hle : Module.finrank K V ≤ Fintype.card ι := by
    have h := V.finrank_le (R := K)
    rwa [Module.finrank_pi] at h
  obtain ⟨v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V (l := Fintype.card ι - Module.finrank K V) rfl (by omega)
  exact ⟨_, _, _, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩

section Relative

variable [Height.AdmissibleAbsValues K]


theorem mulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).mulHeight = V.mulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair V
  rw [← hWw, ← hVv, mulHeight_span_range hv, mulHeight_span_range hw,
    Height.mulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    Height.mulHeight_smul_eq_mulHeight _ hc, Height.mulHeight_comp_equiv]


theorem logHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).logHeight = V.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_comap_piEquiv_dualAnnihilator]

end Relative





















end Submodule

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]


theorem eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero
    {V W : Submodule K (ι → K)} (h : ∀ x, x ∈ W ↔ ∀ v ∈ V, v ⬝ᵥ x = 0) :
    W = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap :=
  SetLike.ext fun x ↦ (h x).trans mem_comap_piEquiv_dualAnnihilator.symm

end Submodule

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : Type*}

omit [LinearOrder ι] in

theorem ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator (A : Matrix m ι K) :
    LinearMap.ker A.mulVecLin =
      (Submodule.span K (Set.range A.row)).dualAnnihilator.comap
        (Module.piEquiv ι K K).toLinearMap := by
  refine Submodule.eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero fun x ↦ ?_
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ _root_.funext fun i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hker := Submodule.span_le_ker_piEquiv (s := Set.range A.row) (x := x)
    (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact congrFun h i) hv
  simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct] using hker

section Relative

variable [Height.AdmissibleAbsValues K]




theorem logHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).logHeight = (Submodule.span K (Set.range A.row)).logHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.logHeight_comap_piEquiv_dualAnnihilator]

end Relative





















end Matrix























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
  rw [LinearMap.comp_apply, hasseDeriv_coeff]
  simp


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




theorem hasseDeriv_comp_of_disjoint {μ ν : σ →₀ ℕ} (h : Disjoint μ.support ν.support)
    (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P) = hasseDeriv (μ + ν) P := by
  rw [hasseDeriv_comp]
  have : (μ.prod fun j k ↦ (k + ν j).choose k) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hν : ν j = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hj)
    simp only [hν, add_zero, Nat.choose_self]
  rw [this, one_smul]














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




theorem boxMonomial_injective : Function.Injective (boxMonomial d) := by
  intro I J h
  funext j
  exact Fin.ext (by simpa using congrFun (congrArg (⇑) h) j)


theorem exists_boxMonomial_eq {ν : σ →₀ ℕ} (h : ∀ j, ν j ≤ d j) :
    ∃ I : ∀ j, Fin (d j + 1), boxMonomial d I = ν := by
  refine ⟨fun j ↦ ⟨ν j, Nat.lt_succ_of_le (h j)⟩, ?_⟩
  ext j
  simp


theorem mem_range_boxMonomial_of_mem_support {R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    (hP : ∀ j, P.degreeOf j ≤ d j) {ν : σ →₀ ℕ} (hν : ν ∈ P.support) :
    ν ∈ Set.range (boxMonomial d) :=
  exists_boxMonomial_eq fun j ↦ le_trans (degreeOf_le_iff.mp le_rfl ν hν) (hP j)



end Monomials





































section Height

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
  {d : σ → ℕ}


theorem mulHeight_eq_mulHeight_coeff_box (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    P.mulHeight = Height.mulHeight fun I : (∀ j, Fin (d j + 1)) ↦ P.coeff (boxMonomial d I) :=
  Finsupp.mulHeight_eq_mulHeight_comp _ (boxMonomial d) boxMonomial_injective
    fun _ ha ↦ mem_range_boxMonomial_of_mem_support hP ha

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

-- Source module DiophantineApproximation/MvPolynomialEvalBound.lean
section




section

open Finset

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]





theorem card_support_le {d : σ → ℕ} {P : MvPolynomial σ K} (hP : ∀ j, P.degreeOf j ≤ d j) :
    #P.support ≤ ∏ j, (d j + 1) := by
  classical
  have hsub : P.support ⊆ Finset.image (boxMonomial d) Finset.univ := fun ν hν ↦ by
    obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hP hν
    exact Finset.mem_image_of_mem _ (Finset.mem_univ I)
  calc #P.support ≤ #(Finset.image (boxMonomial d) (Finset.univ : Finset (∀ j, Fin (d j + 1)))) :=
        Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset (∀ j, Fin (d j + 1))) := Finset.card_image_le
    _ = ∏ j, (d j + 1) := by simp [Fintype.card_pi]











theorem iSup_coeff_boxMonomial (v : AbsoluteValue K ℝ) {d : σ → ℕ} {P : MvPolynomial σ K}
    (hP : ∀ j, P.degreeOf j ≤ d j) :
    (⨆ I : (∀ j, Fin (d j + 1)), v (P.coeff (boxMonomial d I))) = ⨆ ν, v (P.coeff ν) := by
  refine le_antisymm (Real.iSup_le (fun I ↦ le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v) _)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)) ?_
  refine Real.iSup_le (fun ν ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  rcases eq_or_ne (P.coeff ν) 0 with h | h
  · rw [h, AbsoluteValue.map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hP (mem_support_iff.mpr h)
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range
      fun I : (∀ j, Fin (d j + 1)) ↦ v (P.coeff (boxMonomial d I)))) I

















end MvPolynomial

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

-- Source module DiophantineApproximation/FundamentalInequality.lean
section




section

open Height

namespace NumberField

















variable {K : Type*} [Field K] [NumberField K]


theorem FinitePlace.hasFiniteMulSupport_max_one {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 :=
  Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hv ↦ by
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun h ↦ hv (by rw [h, max_self])





variable (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))









































end NumberField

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

-- Source module DiophantineApproximation/GlobalBound.lean
section




section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]


theorem FinitePlace.hasFiniteMulSupport_max_one' (x : K) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero, max_eq_right zero_le_one]
    exact Function.hasFiniteMulSupport_one
  · exact FinitePlace.hasFiniteMulSupport_max_one hx


theorem one_le_of_forall_apply_le
    {y : K} (hy : y ≠ 0) {γ : Type*} [Finite γ] {x : γ → K} (hx : x ≠ 0)
    {ι : Type*} [Fintype ι] (β : ι → K) (e : ι → ℕ)
    {C : ℝ} (hC : 1 ≤ C)
    {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {s : InfinitePlace K → ℝ} {t : FinitePlace K → ℝ}
    (hs0 : ∀ v, 0 ≤ s v)
    (hs1 : ∀ v ∉ Sinf, s v = 1) (ht1 : ∀ v ∉ Sfin, t v = 1)
    (hinf : ∀ v : InfinitePlace K,
      v y ≤ C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * s v)
    (hfin : ∀ v : FinitePlace K,
      v y ≤ (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * t v) :
    1 ≤ C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
      * ((∏ v ∈ Sinf, s v ^ v.mult) * ∏ v ∈ Sfin, t v) := by
  have hsup : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hmax : ∀ (v : AbsoluteValue K ℝ) (i : ι), (0 : ℝ) ≤ max (v (β i)) 1 :=
    fun v i ↦ le_trans zero_le_one (le_max_right _ _)
  have hprodmax : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ∏ i, max (v (β i)) 1 ^ e i :=
    fun v ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hmax v i) _
  -- the infinite places
  have hInf : (∏ v : InfinitePlace K, v y ^ v.mult)
      ≤ C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
        * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
        * ∏ v ∈ Sinf, s v ^ v.mult := by
    calc (∏ v : InfinitePlace K, v y ^ v.mult)
        ≤ ∏ v : InfinitePlace K,
            (C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * s v) ^ v.mult :=
          Finset.prod_le_prod (fun v _ ↦ pow_nonneg (v.1.nonneg _) _)
            fun v _ ↦ pow_le_pow_left₀ (v.1.nonneg _) (hinf v) _
      _ = (∏ _v : InfinitePlace K, C ^ _v.mult)
            * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * (∏ v : InfinitePlace K, (∏ i, max (v (β i)) 1 ^ e i) ^ v.mult)
            * ∏ v : InfinitePlace K, s v ^ v.mult := by
          simp only [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
            * ∏ v ∈ Sinf, s v ^ v.mult := by
          congr 1
          · congr 1
            · congr 1
              · rw [Finset.prod_pow_eq_pow_sum, ← totalWeight_eq_sum_mult]
            · calc ∏ v : InfinitePlace K, (∏ i, max (v (β i)) 1 ^ e i) ^ v.mult
                  = ∏ v : InfinitePlace K, ∏ i, (max (v (β i)) 1 ^ v.mult) ^ e i := by
                    refine Finset.prod_congr rfl fun v _ ↦ ?_
                    rw [← Finset.prod_pow]
                    exact Finset.prod_congr rfl fun i _ ↦ by
                      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
                _ = ∏ i, ∏ v : InfinitePlace K, (max (v (β i)) 1 ^ v.mult) ^ e i :=
                    Finset.prod_comm
                _ = ∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i :=
                    Finset.prod_congr rfl fun i _ ↦ Finset.prod_pow _ _ _
          · exact (Finset.prod_subset (Finset.subset_univ Sinf)
              fun v _ hv ↦ by rw [hs1 v hv, one_pow]).symm
  -- the finite places
  have hfsup : Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ i, v (x i) :=
    FinitePlace.hasFiniteMulSupport_iSup hx
  have hfmax : ∀ i, Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v (β i)) 1 ^ e i :=
    fun i ↦ Set.Finite.subset (FinitePlace.hasFiniteMulSupport_max_one' (β i)) fun v hv ↦ by
      simp only [Function.mem_mulSupport] at hv ⊢
      exact fun h ↦ hv (by rw [h, one_pow])
  have hfprod : Function.HasFiniteMulSupport
      fun v : FinitePlace K ↦ ∏ i, max (v (β i)) 1 ^ e i :=
    Set.Finite.subset ((Finset.univ : Finset ι).finite_toSet.biUnion fun i _ ↦ hfmax i)
      (Finset.mulSupport_prod Finset.univ _)
  have hmulsupp : ∀ {f g : FinitePlace K → ℝ}, Function.HasFiniteMulSupport f →
      Function.HasFiniteMulSupport g → Function.HasFiniteMulSupport fun v ↦ f v * g v :=
    fun {f g} hf hg ↦ Set.Finite.subset (Set.Finite.union hf hg) (Function.mulSupport_mul f g)
  have hft : Function.HasFiniteMulSupport t :=
    Set.Finite.subset Sfin.finite_toSet fun v hv ↦ by
      by_contra hmem
      exact hv (ht1 v hmem)
  have hFin : (∏ᶠ v : FinitePlace K, v y)
      ≤ (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
        * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
        * ∏ v ∈ Sfin, t v := by
    calc (∏ᶠ v : FinitePlace K, v y)
        ≤ ∏ᶠ v : FinitePlace K, (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * t v :=
          finprod_le_finprod (FinitePlace.hasFiniteMulSupport hy) (fun v ↦ v.1.nonneg _)
            (hmulsupp (hmulsupp hfsup hfprod) hft) hfin
      _ = (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
            * (∏ᶠ v : FinitePlace K, ∏ i, max (v (β i)) 1 ^ e i)
            * ∏ᶠ v : FinitePlace K, t v := by
          rw [finprod_mul_distrib (hmulsupp hfsup hfprod) hft,
            finprod_mul_distrib hfsup hfprod]
      _ = (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
            * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
            * ∏ v ∈ Sfin, t v := by
          congr 1
          · congr 1
            rw [finprod_prod_comm _ _ fun i _ ↦ hfmax i]
            exact Finset.prod_congr rfl fun i _ ↦
              (finprod_pow (FinitePlace.hasFiniteMulSupport_max_one' (β i)) (e i)).symm
          · exact finprod_eq_prod_of_mulSupport_subset t fun v hv ↦ by
              by_contra hmem
              exact hv (ht1 v hmem)
  -- putting the two halves together
  have hInf0 : (0 : ℝ) ≤ C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
      * ∏ v ∈ Sinf, s v ^ v.mult := by
    have h1 : (0 : ℝ) ≤ C ^ totalWeight K := pow_nonneg (le_trans zero_le_one hC) _
    have h2 : (0 : ℝ) ≤ ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (hsup v.1) _
    have h3 : (0 : ℝ) ≤ ∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg
        (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hmax v.1 i) _) _
    have h4 : (0 : ℝ) ≤ ∏ v ∈ Sinf, s v ^ v.mult :=
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (hs0 v) _
    positivity
  calc (1 : ℝ) = (∏ v : InfinitePlace K, v y ^ v.mult) * ∏ᶠ v : FinitePlace K, v y :=
        (prod_abs_eq_one hy).symm
    _ ≤ (C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
          * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
          * ∏ v ∈ Sinf, s v ^ v.mult)
        * ((∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
          * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
          * ∏ v ∈ Sfin, t v) :=
        mul_le_mul hInf hFin (finprod_nonneg fun v ↦ v.1.nonneg _) hInf0
    _ = C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
          * ((∏ v ∈ Sinf, s v ^ v.mult) * ∏ v ∈ Sfin, t v) := by
        have hxsplit : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) = mulHeight x := (mulHeight_eq hx).symm
        have hβsplit : (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
            * ∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i
              = ∏ i, mulHeight₁ (β i) ^ e i := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [mulHeight₁_eq, mul_pow]
        rw [← hxsplit, ← hβsplit]
        ring


















end NumberField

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


theorem toMatrix'_pi_apply [DecidableEq ι] (l : ι → Dual K (ι → K)) (i j : ι) :
    LinearMap.toMatrix' (LinearMap.pi l) i j = l i (Pi.single j 1) := by
  simp [LinearMap.toMatrix'_apply]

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






variable [Fintype ι]



















































end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/SubspaceNormal.lean
section




section

noncomputable section

open Finset Module exteriorPower Matrix

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]



end Submodule

namespace Set.powersetCard

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}


def omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) : Set.powersetCard ι n :=
  (Set.powersetCard.compl hlk).symm (Set.powersetCard.ofSingleton k)

theorem compl_omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) :
    Set.powersetCard.compl hlk (omitOne hlk k) = Set.powersetCard.ofSingleton k :=
  Equiv.apply_symm_apply _ _



end Set.powersetCard

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}















end exteriorPower

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}

theorem exists_normal {V : Submodule K (ι → K)} {y : Fin n → ι → K}
    (hy : LinearIndependent K y) (hVy : span K (Set.range y) = V)
    (hlk : 1 + n = Fintype.card ι) :
    ∃ ζ : ι → K, ζ ≠ 0 ∧ (∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0) ∧
      ∀ k : ι, (plucker n y (Set.powersetCard.omitOne hlk k) = 0 ↔ ζ k = 0) := by
  have hV : finrank K V = n := by
    rw [← hVy]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin n)
  obtain ⟨v, w, c, hc, hv, hw, hspanv, hspanw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V hV hlk
  refine ⟨w 0, hw.ne_zero 0, ?_, ?_⟩
  · -- the kernel description
    have hmem : ∀ x ∈ V, w 0 ⬝ᵥ x = 0 := by
      intro x hx
      have hz : w 0 ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
        rw [← hspanw]; exact subset_span ⟨0, rfl⟩
      rw [mem_comap_piEquiv_dualAnnihilator] at hz
      rw [dotProduct_comm]
      exact hz x hx
    have hf0 : Module.piEquiv ι K K (w 0) ≠ 0 := by
      simpa using (Module.piEquiv ι K K).map_eq_zero_iff.not.mpr (hw.ne_zero 0)
    have hle : V ≤ LinearMap.ker (Module.piEquiv ι K K (w 0)) := by
      intro x hx
      simp only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
      have := hmem x hx
      rw [dotProduct_comm] at this
      simpa [dotProduct] using this
    have hlt : finrank K (LinearMap.ker (Module.piEquiv ι K K (w 0))) < Fintype.card ι := by
      have := Submodule.finrank_lt (K := K) (V := ι → K)
        (s := LinearMap.ker (Module.piEquiv ι K K (w 0))) (by rwa [Ne, LinearMap.ker_eq_top])
      rwa [finrank_fintype_fun_eq_card] at this
    have heq : V = LinearMap.ker (Module.piEquiv ι K K (w 0)) :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [hV]; omega)
    intro x
    rw [heq]
    simp only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
    rw [dotProduct_comm]
    simp [dotProduct]
  · intro k
    have h1 : finrank K (span K (Set.range y)) = n := by rw [hVy]; exact hV
    have h2 : finrank K (span K (Set.range v)) = n := by rw [hspanv]; exact hV
    have hpt : Projectivization.mk K (plucker n y) (plucker_ne_zero hy)
        = Projectivization.mk K (plucker n v) (plucker_ne_zero hv) := by
      rw [← pluckerPoint_span_range hy h1, ← pluckerPoint_span_range hv h2]
      exact pluckerPoint_congr (hVy.trans hspanv.symm) h1 h2
    obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 hpt
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      exact plucker_ne_zero hy (by simpa using hlam.symm)
    have hw' : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    have hpw : plucker 1 w (Set.powersetCard.ofSingleton k) = w 0 k := by
      rw [hw']
      exact plucker_one_ofSingleton (w 0) k
    have hvk := hpl (Set.powersetCard.omitOne hlk k)
    rw [Set.powersetCard.compl_omitOne, hpw] at hvk
    have hyk : plucker n y (Set.powersetCard.omitOne hlk k)
        = lam * plucker n v (Set.powersetCard.omitOne hlk k) := by
      rw [← hlam]
      rfl
    rw [hyk]
    rcases hvk with h | h <;> rw [h] <;>
      simp [hlam0, hc]

end Submodule

end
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









variable [DecidableEq ι] [Fintype κ] [DecidableEq κ]



















end Monomials

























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



theorem substFormInv_injective (hM : ∀ h, M h (i₀ h) ≠ 0) :
    Function.Injective (substFormInv i₀ M) :=
  Function.LeftInverse.injective (substForm_substFormInv hM)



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



















section Valuation

variable [Fintype ι] [DecidableEq ι] [Fintype κ] {d : κ → ℝ} {M : κ → ι → K}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem exists_forall_apply_ne_zero (hM : ∀ h, M h ≠ 0) : ∃ i₀ : κ → ι, ∀ h, M h (i₀ h) ≠ 0 := by
  have hex : ∀ h, ∃ i, M h i ≠ 0 := fun h ↦ Function.ne_iff.mp (hM h)
  choose i₀ hi₀ using hex
  exact ⟨i₀, hi₀⟩

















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

-- Source module DiophantineApproximation/PolynomialGrid.lean
section




section

open Finset

noncomputable section

namespace Polynomial




theorem exists_eval_hasseDeriv_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {F : R[X]} (hF : F ≠ 0) {e B : ℕ} (hB : 0 < B) (hdeg : F.natDegree ≤ e) :
    ∃ z : ℤ, z.natAbs ≤ B ∧ ∃ i : ℕ, B * i ≤ e ∧ (hasseDeriv i F).eval (z : R) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hMB : B * (e / B) ≤ e := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self e B
  have hdvd : ∀ z : ℤ, z.natAbs ≤ B → (X - C ((z : R))) ^ (e / B + 1) ∣ F := by
    intro z hz
    have h0 : (X : R[X]) ^ (e / B + 1) ∣ taylor (z : R) F := by
      rw [X_pow_dvd_iff]
      intro d hd
      rw [taylor_coeff]
      exact hcon z hz d (le_trans (Nat.mul_le_mul_left B (by omega)) hMB)
    obtain ⟨q, hq⟩ := h0
    refine ⟨taylor (-(z : R)) q, ?_⟩
    have hinv : taylor (-(z : R)) (taylor (z : R) F) = F := by
      rw [taylor_taylor, neg_add_cancel, taylor_zero]
    calc F = taylor (-(z : R)) (taylor (z : R) F) := hinv.symm
      _ = taylorAlgHom (-(z : R)) ((X : R[X]) ^ (e / B + 1) * q) := by rw [hq]; rfl
      _ = (X - C (z : R)) ^ (e / B + 1) * taylor (-(z : R)) q := by
          rw [map_mul, map_pow]
          have hx : (taylorAlgHom (-(z : R))) X = X - C (z : R) := by
            rw [show (taylorAlgHom (-(z : R))) X = taylor (-(z : R)) X from rfl, taylor_X, map_neg,
              ← sub_eq_add_neg]
          rw [hx]
          rfl
  have hmul : ∀ z : ℤ, z.natAbs ≤ B → e / B + 1 ≤ rootMultiplicity ((z : R)) F :=
    fun z hz ↦ (le_rootMultiplicity_iff hF).mpr (hdvd z hz)
  set Z : Finset R := (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun z : ℤ ↦ (z : R)) with hZ
  have hcard : #Z = 2 * B + 1 := by
    rw [hZ, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hcount : ∀ z ∈ Z, e / B + 1 ≤ F.roots.count z := by
    intro z hzZ
    rw [hZ, Finset.mem_image] at hzZ
    obtain ⟨w, hw, rfl⟩ := hzZ
    rw [Finset.mem_Icc] at hw
    rw [count_roots]
    exact hmul w (by omega)
  have hsub : Z ⊆ F.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, ← Multiset.count_pos]
    exact lt_of_lt_of_le (Nat.succ_pos _) (hcount z hz)
  have h1 : ∑ z ∈ Z, F.roots.count z ≤ Multiset.card F.roots := by
    rw [← Multiset.toFinset_sum_count_eq F.roots]
    exact Finset.sum_le_sum_of_subset hsub
  have h2 : #Z * (e / B + 1) ≤ ∑ z ∈ Z, F.roots.count z := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_le_sum fun z hz ↦ by simpa using hcount z hz
  have h3 : Multiset.card F.roots ≤ e := le_trans (card_roots' F) hdeg
  have h4 : e < B * (e / B + 1) := by
    have h5 := Nat.div_add_mod e B
    have h6 := Nat.mod_lt e hB
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h7 : B * (e / B + 1) ≤ #Z * (e / B + 1) := by
    rw [hcard]
    exact Nat.mul_le_mul_right _ (by omega)
  omega


end Polynomial

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [DecidableEq σ]




theorem prod_update_eq (n : σ →₀ ℕ) (g : σ → R) (a : σ) (t : R) :
    (n.prod fun j k ↦ (Function.update g a t) j ^ k)
      = t ^ n a * ∏ j ∈ n.support.erase a, g j ^ n j := by
  classical
  rw [Finsupp.prod]
  by_cases ha : a ∈ n.support
  · rw [← Finset.mul_prod_erase _ _ ha, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  · rw [Finset.erase_eq_of_notMem ha, Finsupp.notMem_support_iff.mp ha, pow_zero, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (by rintro rfl; exact ha hj)]


theorem erase_support_sub_single (m : σ →₀ ℕ) (a : σ) (i : ℕ) :
    (m - Finsupp.single a i).support.erase a = m.support.erase a := by
  ext j
  simp only [Finset.mem_erase, Finsupp.mem_support_iff, Finsupp.tsub_apply, ne_eq,
    and_congr_right_iff]
  intro hj
  rw [Finsupp.single_eq_of_ne hj, Nat.sub_zero]


noncomputable def toPolynomial (a : σ) (u : σ → R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval (Function.update (fun j ↦ Polynomial.C (u j)) a Polynomial.X)


theorem toPolynomial_monomial (a : σ) (u : σ → R) (m : σ →₀ ℕ) (b : R) :
    toPolynomial a u (monomial m b)
      = Polynomial.C (b * ∏ j ∈ m.support.erase a, u j ^ m j) * Polynomial.X ^ m a := by
  rw [toPolynomial, aeval_monomial, prod_update_eq]
  simp only [map_mul, map_prod, map_pow, Polynomial.algebraMap_eq]
  ring


theorem natDegree_toPolynomial_le (a : σ) (u : σ → R) (P : MvPolynomial σ R) :
    (toPolynomial a u P).natDegree ≤ P.degreeOf a := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [toPolynomial_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  exact le_trans (Polynomial.natDegree_monomial_le _) (degreeOf_le_iff.mp (le_refl _) m hm)


theorem eval_hasseDeriv_toPolynomial (a : σ) (u : σ → R) (t : R) (i : ℕ)
    (P : MvPolynomial σ R) :
    (Polynomial.hasseDeriv i (toPolynomial a u P)).eval t
      = eval (Function.update u a t) (hasseDeriv (Finsupp.single a i) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m b =>
      rw [toPolynomial_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, hasseDeriv_monomial,
        Finsupp.prod_single_index (by simp), eval_monomial, prod_update_eq,
        Finsupp.tsub_apply, Finsupp.single_eq_same, erase_support_sub_single]
      have hj : ∀ j ∈ m.support.erase a, u j ^ (m - Finsupp.single a i) j = u j ^ m j := by
        intro j hj
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.sub_zero]
      rw [Finset.prod_congr rfl hj]
      ring
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, Polynomial.eval_add, hp, hq]





theorem exists_eval_hasseDeriv_ne_zero {k : Type*} [Field k] [CharZero k] {σ : Type*}
    [Finite σ] {f : MvPolynomial σ k} (hf : f ≠ 0) {e : σ → ℕ}
    (he : ∀ j, f.degreeOf j ≤ e j) {B : ℕ} (hB : 0 < B) :
    ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ, (∀ j, B * i j ≤ e j) ∧
      eval (fun j ↦ ((z j : k))) (hasseDeriv i f) ≠ 0 := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have : Infinite k := CharZero.infinite k
  obtain ⟨w, hw⟩ : ∃ w : σ → k, eval w f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (MvPolynomial.funext fun x ↦ by rw [hcon x, map_zero])
  have key : ∀ s : Finset σ, ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ,
      (∀ j, B * i j ≤ e j) ∧ (∀ j, j ∉ s → i j = 0) ∧
      eval (fun j ↦ if j ∈ s then ((z j : k)) else w j) (hasseDeriv i f) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨fun _ ↦ 0, fun j ↦ by simp, 0, fun j ↦ by simp, fun j _ ↦ rfl, ?_⟩
        simpa [hasseDeriv_zero_apply] using hw
    | insert a s ha ih =>
        obtain ⟨z, hz, i, hi, hisupp, hne⟩ := ih
        set u : σ → k := fun j ↦ if j ∈ s then ((z j : k)) else w j with hu
        set g : MvPolynomial σ k := hasseDeriv i f with hg
        have hF0 : toPolynomial a u g ≠ 0 := by
          intro hc
          refine hne ?_
          have := eval_hasseDeriv_toPolynomial a u (u a) 0 g
          rw [hc] at this
          simp only [map_zero, Polynomial.eval_zero, Finsupp.single_zero,
            hasseDeriv_zero_apply] at this
          rw [Function.update_eq_self] at this
          exact this.symm
        have hdeg : (toPolynomial a u g).natDegree ≤ e a :=
          le_trans (natDegree_toPolynomial_le a u g)
            (le_trans (le_trans (degreeOf_hasseDeriv_le i f a) (Nat.sub_le _ _)) (he a))
        obtain ⟨za, hza, ia, hia, hval⟩ :=
          Polynomial.exists_eval_hasseDeriv_ne_zero hF0 hB hdeg
        rw [eval_hasseDeriv_toPolynomial] at hval
        refine ⟨Function.update z a za, ?_, Finsupp.single a ia + i, ?_, ?_, ?_⟩
        · intro j
          rcases eq_or_ne j a with rfl | hj
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hj]; exact hz j
        · intro j
          rcases eq_or_ne j a with rfl | hj
          · rw [Finsupp.add_apply, Finsupp.single_eq_same, hisupp j ha, Nat.add_zero]
            exact hia
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, Nat.zero_add]
            exact hi j
        · intro j hj
          rw [Finset.mem_insert] at hj
          push Not at hj
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj.1, Nat.zero_add]
          exact hisupp j hj.2
        · have hdisj : Disjoint (Finsupp.single a ia).support i.support := by
            refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
            have hja : j = a := by simpa using Finsupp.support_single_subset hj1
            subst hja
            exact Finsupp.mem_support_iff.mp hj2 (hisupp j ha)
          rw [← hasseDeriv_comp_of_disjoint hdisj]
          have hpt : (fun j ↦ if j ∈ insert a s then ((Function.update z a za j : k)) else w j)
              = Function.update u a ((za : k)) := by
            funext j
            rcases eq_or_ne j a with rfl | hj
            · rw [Function.update_self, Function.update_self,
                if_pos (Finset.mem_insert_self _ _)]
            · rw [Function.update_of_ne hj, Function.update_of_ne hj, hu]
              simp only [Finset.mem_insert, hj, false_or]
          rw [hpt]
          exact hval
  obtain ⟨z, hz, i, hi, _, hne⟩ := key Finset.univ
  exact ⟨z, hz, i, hi, by simpa using hne⟩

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

-- Source module DiophantineApproximation/SmallPoint.lean
section




section

open Finset

noncomputable section

namespace MvPolynomial



section Shift

variable {σ R : Type*} [CommRing R]


def shift (c : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun j ↦ C (c j) + X j

@[simp]
theorem shift_X (c : σ → R) (j : σ) : shift c (X j) = C (c j) + X j := by simp [shift]


theorem coeff_shift (c : σ → R) (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (shift c P).coeff μ = eval c (hasseDeriv μ P) := by
  have hmap : (MvPolynomial.map (eval c)).comp
      ((aeval (fun j ↦ C (X j) + X j) :
          MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R)) :
        MvPolynomial σ R →+* MvPolynomial σ (MvPolynomial σ R))
      = (shift c : MvPolynomial σ R →+* MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · simp [shift]
    · simp [shift]
  have h := congrArg (fun f ↦ (f P).coeff μ) hmap
  simp only [RingHom.coe_comp, Function.comp_apply, coeff_map, RingHom.coe_coe] at h
  rw [← h, coeff_taylor]

end Shift



section Homogeneous

variable {κ ι R : Type*} [CommRing R] [Fintype ι]


theorem isMultiHomogeneous_monomial (μ : κ × ι →₀ ℕ) (c : R) :
    IsMultiHomogeneous (fun h ↦ ∑ i, μ (h, i)) (monomial μ c) := by
  classical
  intro ν hν h
  rcases eq_or_ne μ ν with rfl | hne
  · rfl
  · rw [coeff_monomial, if_neg hne] at hν
    exact absurd rfl hν


theorem IsMultiHomogeneous.degreeOf_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (h : κ) (i : ι) : P.degreeOf (h, i) ≤ d h := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [← hP (mem_support_iff.mp hm) h]
  exact Finset.single_le_sum (f := fun i ↦ m (h, i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

end Homogeneous



section LinSubst

variable {κ ι ρ R : Type*} [CommRing R] [Fintype ι] [Fintype ρ]


def linSubst (y : κ → ρ → ι → R) :
    MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ρ) R :=
  aeval fun p : κ × ι ↦ ∑ l, C (y p.1 l p.2) * X (p.1, l)

omit [Fintype ι] in
@[simp]
theorem linSubst_X (y : κ → ρ → ι → R) (h : κ) (i : ι) :
    linSubst y (X (h, i)) = ∑ l, C (y h l i) * X ((h, l) : κ × ρ) := by
  simp [linSubst]

omit [Fintype ι] in

theorem eval_linSubst (y : κ → ρ → ι → R) (u : κ × ρ → R) (P : MvPolynomial (κ × ι) R) :
    eval u (linSubst y P) = eval (fun p : κ × ι ↦ ∑ l, u (p.1, l) * y p.1 l p.2) P := by
  have h : ((aeval u : MvPolynomial (κ × ρ) R →ₐ[R] R).comp (linSubst y))
      = aeval (fun p : κ × ι ↦ ∑ l, u (p.1, l) * y p.1 l p.2) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rw [AlgHom.comp_apply, linSubst_X, map_sum, aeval_X]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, aeval_C, aeval_X, mul_comm]; simp
  have h2 := congrArg (fun f ↦ f P) h
  simpa [aeval_eq_eval] using h2

omit [Fintype ι] in

theorem shift_linSubst (y : κ → ρ → ι → R) (z : κ × ρ → R) (P : MvPolynomial (κ × ι) R) :
    shift z (linSubst y P)
      = linSubst y (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2) P) := by
  have h : (shift z).comp (linSubst y)
      = (linSubst y).comp (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2)) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    have hL : shift z (linSubst y (X ((h, i) : κ × ι)))
        = ∑ l, (C (y h l i) * C (z (h, l)) + C (y h l i) * X ((h, l) : κ × ρ)) := by
      rw [linSubst_X, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, shift_X, mul_add]
    have hR : linSubst y
          (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2) (X ((h, i) : κ × ι)))
        = (∑ l, C (y h l i) * C (z (h, l))) + ∑ l, C (y h l i) * X ((h, l) : κ × ρ) := by
      rw [shift_X, map_add, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, linSubst_X]
      refine congrArg (fun q ↦ q + ∑ l, C (y h l i) * X ((h, l) : κ × ρ)) ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, mul_comm]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hL, hR, Finset.sum_add_distrib]
  exact congrArg (fun f ↦ f P) h

variable [Finite κ]


theorem IsMultiHomogeneous.linSubst {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → R) :
    IsMultiHomogeneous d (MvPolynomial.linSubst y P) := by
  classical
  rw [isMultiHomogeneous_iff] at hP ⊢
  refine IsWeightedHomogeneous.aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  refine IsWeightedHomogeneous.finset_sum fun l _ ↦ ?_
  have hX : IsWeightedHomogeneous (blockWeight κ ρ)
      (X ((h, l) : κ × ρ) : MvPolynomial (κ × ρ) R) (blockWeight κ ρ (h, l)) :=
    isWeightedHomogeneous_X R (blockWeight κ ρ) (h, l)
  simpa [blockWeight] using hX.C_mul (y h l i)


theorem exists_coeff_ne_zero_of_coeff_linSubst_ne_zero (y : κ → ρ → ι → R)
    (Q : MvPolynomial (κ × ι) R) {J : κ × ρ →₀ ℕ} (hJ : (linSubst y Q).coeff J ≠ 0) :
    ∃ μ : κ × ι →₀ ℕ, Q.coeff μ ≠ 0 ∧ ∀ h, ∑ l, J (h, l) = ∑ i, μ (h, i) := by
  classical
  have hsum : (linSubst y Q).coeff J
      = ∑ μ ∈ Q.support, (linSubst y (monomial μ (Q.coeff μ))).coeff J := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, coeff_sum]
  rw [hsum] at hJ
  obtain ⟨μ, hμsupp, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  exact ⟨μ, mem_support_iff.mp hμsupp,
    fun h ↦ ((isMultiHomogeneous_monomial μ (Q.coeff μ)).linSubst y) hμ h⟩

end LinSubst



section SmallPoint

variable {k : Type*} [Field k] [CharZero k] {κ ι ρ : Type*} [Fintype ι] [Fintype ρ]
  [Finite κ]


theorem exists_eval_hasseDeriv_add_ne_zero {d : κ → ℕ} {P : MvPolynomial (κ × ι) k}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k) (I : κ × ι →₀ ℕ)
    (hne : linSubst y (hasseDeriv I P) ≠ 0) {B : ℕ} (hB : 0 < B) :
    ∃ z : κ → ρ → ℤ, (∀ h l, (z h l).natAbs ≤ B) ∧ ∃ I' : κ × ι →₀ ℕ,
      (∀ h, B * ∑ i, I' (h, i) ≤ Fintype.card ρ * d h) ∧
      eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv (I + I') P) ≠ 0 := by
  classical
  have hRmh : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i))
      (linSubst y (hasseDeriv I P)) := (hP.hasseDeriv I).linSubst y
  have hdeg : ∀ p : κ × ρ, (linSubst y (hasseDeriv I P)).degreeOf p ≤ d p.1 := by
    intro p
    obtain ⟨h, l⟩ := p
    exact le_trans (hRmh.degreeOf_le h l) (Nat.sub_le _ _)
  obtain ⟨Z, hZ, J, hJ, hval⟩ := exists_eval_hasseDeriv_ne_zero hne hdeg hB
  have h1 : (shift (fun p ↦ ((Z p : k))) (linSubst y (hasseDeriv I P))).coeff J ≠ 0 := by
    rw [coeff_shift]
    exact hval
  rw [shift_linSubst] at h1
  obtain ⟨μ, hμ, hdegs⟩ := exists_coeff_ne_zero_of_coeff_linSubst_ne_zero y _ h1
  rw [coeff_shift, hasseDeriv_comp] at hμ
  refine ⟨fun h l ↦ Z (h, l), fun h l ↦ hZ (h, l), μ, fun h ↦ ?_, ?_⟩
  · calc B * ∑ i, μ (h, i) = B * ∑ l, J (h, l) := by rw [hdegs h]
      _ = ∑ l, B * J (h, l) := Finset.mul_sum _ _ _
      _ ≤ ∑ _l : ρ, d h := Finset.sum_le_sum fun l _ ↦ hJ (h, l)
      _ = Fintype.card ρ * d h := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · rw [add_comm I μ]
    refine right_ne_zero_of_mul (a := ((μ.prod fun j m ↦ (m + I j).choose m : ℕ) : k)) ?_
    rw [← nsmul_eq_mul, ← map_nsmul]
    exact hμ

variable [Fintype κ]


theorem exists_eval_hasseDeriv_ne_zero_of_sum_div_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) k}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k) {η : ℝ} (hη : 0 < η) (I : κ × ι →₀ ℕ)
    (hI : ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η / 2)
    (hne : linSubst y (hasseDeriv I P) ≠ 0) :
    ∃ z : κ → ρ → ℤ, (∀ h l, ((z h l).natAbs : ℝ) ≤ 2 * Fintype.card ρ / η + 1) ∧
      ∃ I' : κ × ι →₀ ℕ, I ≤ I' ∧
        ∑ h, (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η ∧
        eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv I' P) ≠ 0 := by
  classical
  set B : ℕ := max ⌈2 * (Fintype.card ρ : ℝ) / η⌉₊ 1 with hBdef
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ 2 * (Fintype.card ρ : ℝ) / η := by positivity
  have hBge : 2 * (Fintype.card ρ : ℝ) / η ≤ B := by
    rw [hBdef, Nat.cast_max]
    exact le_max_of_le_left (Nat.le_ceil _)
  have hBle : (B : ℝ) ≤ 2 * Fintype.card ρ / η + 1 := by
    rw [hBdef, Nat.cast_max]
    exact max_le (le_of_lt (Nat.ceil_lt_add_one hnn)) (by linarith)
  obtain ⟨z, hz, I₀, hI₀, hval⟩ := exists_eval_hasseDeriv_add_ne_zero hP y I hne hB
  have hcardρ : (Fintype.card ρ : ℝ) ≤ η / 2 * B := by
    rw [div_le_iff₀ hη] at hBge
    linarith
  have hterm : ∀ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ η / 2 := by
    intro h
    have hcast : (B : ℝ) * ∑ i, (I₀ (h, i) : ℝ) ≤ (Fintype.card ρ : ℝ) * (d h : ℝ) := by
      have h0 : ((B * ∑ i, I₀ (h, i) : ℕ) : ℝ) ≤ ((Fintype.card ρ * d h : ℕ) : ℝ) := by
        exact_mod_cast hI₀ h
      push_cast at h0
      exact h0
    rcases Nat.eq_zero_or_pos (d h) with hd | hd
    · rw [hd, Nat.cast_zero, div_zero]
      linarith
    · have hdR : (0 : ℝ) < d h := by exact_mod_cast hd
      rw [div_le_iff₀ hdR]
      refine le_of_mul_le_mul_left ?_ hBR
      calc (B : ℝ) * ∑ i, (I₀ (h, i) : ℝ) ≤ (Fintype.card ρ : ℝ) * (d h : ℝ) := hcast
        _ ≤ (η / 2 * B) * (d h : ℝ) := mul_le_mul_of_nonneg_right hcardρ (le_of_lt hdR)
        _ = B * (η / 2 * (d h : ℝ)) := by ring
  have hI₀sum : ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η / 2 := by
    calc ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ ∑ _h : κ, η / 2 :=
          Finset.sum_le_sum fun h _ ↦ hterm h
      _ = Fintype.card κ * η / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hsplit : ∑ h, (∑ i, (((I + I₀) (h, i) : ℕ) : ℝ)) / (d h : ℝ)
      = (∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ))
        + ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (fun q ↦ q / (d h : ℝ))
      (Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.add_apply]; push_cast; ring)
  refine ⟨z, fun h l ↦ le_trans (by exact_mod_cast hz h l) hBle, I + I₀, le_self_add, ?_, hval⟩
  rw [hsplit]
  linarith

end SmallPoint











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

-- Source module DiophantineApproximation/FormIndexSubspace.lean
section




section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial

section ZeroCoords

variable {σ K : Type*} [Field K] {s : σ → Prop} [DecidablePred s]


def zeroCoords (s : σ → Prop) [DecidablePred s] :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun j ↦ if s j then 0 else X j

theorem zeroCoords_monomial_of_forall {ν : σ →₀ ℕ} (hν : ∀ j, s j → ν j = 0) (a : K) :
    zeroCoords s (monomial ν a) = monomial ν a := by
  rw [zeroCoords, aeval_monomial, MvPolynomial.algebraMap_eq, monomial_eq]
  refine congrArg (fun q ↦ C a * q) (Finsupp.prod_congr fun j hj ↦ ?_)
  have hsj : ¬ s j := fun h ↦ (Finsupp.mem_support_iff.mp hj) (hν j h)
  simp only [hsj, ite_false]

theorem zeroCoords_monomial_of_exists {ν : σ →₀ ℕ} {j : σ} (hj : s j) (hν : ν j ≠ 0) (a : K) :
    zeroCoords s (monomial ν a) = 0 := by
  rw [zeroCoords, aeval_monomial]
  refine mul_eq_zero_of_right _ ?_
  refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hν) ?_
  simp only [hj, ite_true]
  exact zero_pow hν

theorem coeff_zeroCoords (P : MvPolynomial σ K) {μ : σ →₀ ℕ} (hμ : ∀ j, s j → μ j = 0) :
    (zeroCoords s P).coeff μ = P.coeff μ := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  rw [Finset.sum_eq_single μ]
  · by_cases hm : μ ∈ P.support
    · rw [zeroCoords_monomial_of_forall hμ, coeff_monomial, if_pos rfl]
    · rw [notMem_support_iff.mp hm]
      simp
  · intro ν _ hne
    by_cases hall : ∀ j, s j → ν j = 0
    · rw [zeroCoords_monomial_of_forall hall, coeff_monomial, if_neg hne]
    · push Not at hall
      obtain ⟨j, hj, hjν⟩ := hall
      rw [zeroCoords_monomial_of_exists hj hjν]
      simp
  · intro hm
    rw [notMem_support_iff.mp hm]
    simp

theorem eval_zeroCoords (u : σ → K) (P : MvPolynomial σ K) :
    eval u (zeroCoords s P) = eval (fun j ↦ if s j then 0 else u j) P := by
  have key : ((aeval u : MvPolynomial σ K →ₐ[K] K).comp (zeroCoords s))
      = aeval (fun j ↦ if s j then (0 : K) else u j) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, zeroCoords, aeval_X, aeval_X]
    by_cases h : s j <;> simp [h]
  have h2 := congrArg (fun f ↦ f P) key
  simpa [aeval_eq_eval] using h2

variable [Infinite K]

omit [DecidablePred s] in

theorem exists_eval_ne_zero_of_coeff_ne_zero {P : MvPolynomial σ K} {μ : σ →₀ ℕ}
    (hμ : ∀ j, s j → μ j = 0) (hcoeff : P.coeff μ ≠ 0) :
    ∃ w : σ → K, (∀ j, s j → w j = 0) ∧ eval w P ≠ 0 := by
  classical
  have hne : zeroCoords s P ≠ 0 := fun h ↦ hcoeff (by rw [← coeff_zeroCoords P hμ, h]; simp)
  have : ∃ u : σ → K, eval u (zeroCoords s P) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (MvPolynomial.funext fun u ↦ by rw [hc u, map_zero])
  obtain ⟨u, hu⟩ := this
  refine ⟨fun j ↦ if s j then 0 else u j, fun j hj ↦ by simp only [hj, ite_true], ?_⟩
  rwa [eval_zeroCoords] at hu

end ZeroCoords

section FormCoord

variable {K κ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]


def formCoordInv (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l i : ι) : K :=
  if i = i₀ h then (M h (i₀ h))⁻¹ * (if l = i₀ h then 1 else -(M h l))
  else if l = i then 1 else 0

omit [Fintype ι] in
theorem formCoordInv_of_eq (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l : ι) :
    formCoordInv i₀ M h l (i₀ h) = (M h (i₀ h))⁻¹ * (if l = i₀ h then 1 else -(M h l)) := by
  simp [formCoordInv]

omit [Fintype ι] in
theorem formCoordInv_of_ne (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l : ι) {i : ι}
    (hi : i ≠ i₀ h) : formCoordInv i₀ M h l i = if l = i then 1 else 0 := by
  simp [formCoordInv, hi]


theorem substFormInv_eq_linSubst (i₀ : κ → ι) (M : κ → ι → K) :
    substFormInv i₀ M = linSubst (formCoordInv i₀ M) := by
  refine MvPolynomial.algHom_ext fun p ↦ ?_
  obtain ⟨h, i⟩ := p
  rw [linSubst_X]
  rcases eq_or_ne i (i₀ h) with rfl | hi
  · rw [substFormInv_X_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀ h))]
    have hsum : ∑ l ∈ univ.erase (i₀ h), C (formCoordInv i₀ M h l (i₀ h)) * X ((h, l) : κ × ι)
        = -(C (M h (i₀ h))⁻¹ * ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' : l ≠ i₀ h := (Finset.mem_erase.mp hl).1
      rw [formCoordInv_of_eq]
      simp only [hl', ite_false, C_mul, C_neg]
      ring
    rw [hsum, formCoordInv_of_eq, if_pos (rfl : i₀ h = i₀ h), mul_one]
    ring
  · rw [substFormInv_X_of_ne i₀ M hi, Finset.sum_eq_single i]
    · rw [formCoordInv_of_ne i₀ M h i hi, if_pos (rfl : i = i), C_1, one_mul]
    · intro l _ hl
      rw [formCoordInv_of_ne i₀ M h l hi, if_neg hl, C_0, zero_mul]
    · intro hc
      exact absurd (Finset.mem_univ i) hc

end FormCoord

section Bridge

variable {K κ ι ρ : Type*} [Field K] [Infinite K] [Fintype κ] [Fintype ι] [DecidableEq ι]
  [Fintype ρ]

omit [DecidableEq ι] in

theorem exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le
    {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {M : κ → ι → K} (hM : ∀ h, M h ≠ 0)
    {y : κ → ρ → ι → K}
    (hy : ∀ (h : κ) (x : ι → K), ∑ i, M h i * x i = 0 →
      x ∈ Submodule.span K (Set.range (y h)))
    {P : MvPolynomial (κ × ι) K} (hP : P ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : formIndex d M P ≤ ENNReal.ofReal t) :
    ∃ I : κ × ι →₀ ℕ, ∑ h, (∑ i, (I (h, i) : ℝ)) / d h ≤ t ∧
      linSubst y (hasseDeriv I P) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  set Q := substFormInv i₀ M P with hQdef
  have hQ0 : Q ≠ 0 := fun h ↦ hP (substFormInv_injective hi₀ (by rw [hQdef] at h; rw [h, map_zero]))
  obtain ⟨ν, hν, hweq⟩ := exists_coeff_ne_zero_weightedOrder_eq (formWeight i₀ d) hQ0
  have hνt : ∑ h, (ν (h, i₀ h) : ℝ) / d h ≤ t := by
    have h1 : ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) ≤ ENNReal.ofReal t := by
      rw [← weight_formWeight hd i₀ ν, ← hweq, ← formIndex_eq_weightedOrder hd hi₀ P]
      exact ht
    exact (ENNReal.ofReal_le_ofReal_iff ht0).mp h1
  set J : κ × ι →₀ ℕ := ν.filter (fun p ↦ p.2 = i₀ p.1) with hJdef
  have hJapply : ∀ p : κ × ι, J p = if p.2 = i₀ p.1 then ν p else 0 := fun p ↦ by
    rw [hJdef, Finsupp.filter_apply]
  have hJle : J ≤ ν := by
    rw [Finsupp.le_def]
    intro p
    rw [hJapply p]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have hJsum : ∀ h : κ, ∑ i, J (h, i) = ν (h, i₀ h) := fun h ↦ by
    rw [Finset.sum_eq_single (i₀ h)]
    · rw [hJapply, if_pos (rfl : i₀ h = i₀ h)]
    · intro i _ hi
      rw [hJapply, if_neg hi]
    · intro hc
      exact absurd (Finset.mem_univ (i₀ h)) hc
  have hsub0 : ∀ p : κ × ι, p.2 = i₀ p.1 → (ν - J) p = 0 := fun p hp ↦ by
    rw [Finsupp.tsub_apply, hJapply p, if_pos hp, Nat.sub_self]
  have hcoeff : (hasseDeriv J Q).coeff (ν - J) ≠ 0 := by
    rw [hasseDeriv_coeff, tsub_add_cancel_of_le hJle]
    have hone : (J.prod fun j k ↦ ((ν - J) j + k).choose k) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjne : J j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hjp : j.2 = i₀ j.1 := by
        by_contra hc
        exact hjne (by rw [hJapply j, if_neg hc])
      rw [hsub0 j hjp, Nat.zero_add, Nat.choose_self]
    rw [hone, Nat.cast_one, one_mul]
    exact hν
  obtain ⟨w', hw'0, hw'⟩ :=
    exists_eval_ne_zero_of_coeff_ne_zero (s := fun p : κ × ι ↦ p.2 = i₀ p.1)
      (P := hasseDeriv J Q) hsub0 hcoeff
  have hshift : (shift w' Q).coeff J ≠ 0 := by rw [coeff_shift]; exact hw'
  set pt : κ × ι → K := fun p ↦ ∑ l, w' (p.1, l) * formCoordInv i₀ M p.1 l p.2 with hptdef
  have hsl : shift w' Q = linSubst (formCoordInv i₀ M) (shift pt P) := by
    rw [hQdef, substFormInv_eq_linSubst, shift_linSubst]
  obtain ⟨I, hI, hIdeg⟩ :=
    exists_coeff_ne_zero_of_coeff_linSubst_ne_zero (formCoordInv i₀ M) (shift pt P)
      (by rw [← hsl]; exact hshift)
  refine ⟨I, ?_, ?_⟩
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ ↦ ?_)) hνt
    congr 1
    rw [← Nat.cast_sum, ← hIdeg h, hJsum h]
  · have hev : eval pt (hasseDeriv I P) ≠ 0 := by rw [← coeff_shift]; exact hI
    have hker : ∀ h : κ, ∑ i, M h i * pt (h, i) = 0 := by
      intro h
      have h1 : eval pt (blockForm M h) = eval w' (substFormInv i₀ M (blockForm M h)) := by
        rw [substFormInv_eq_linSubst, eval_linSubst]
      rw [substFormInv_blockForm hi₀] at h1
      have h2 : eval pt (blockForm M h) = ∑ i, M h i * pt (h, i) := by
        rw [blockForm, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, eval_C, eval_X]
      rw [h2] at h1
      rw [h1, eval_X, hw'0 (h, i₀ h) rfl]
    have hmem : ∀ h : κ, ∃ u : ρ → K, ∀ i, ∑ l, u l * y h l i = pt (h, i) := by
      intro h
      obtain ⟨u, hu⟩ := Submodule.mem_span_range_iff_exists_fun K |>.mp
        (hy h (fun i ↦ pt (h, i)) (hker h))
      refine ⟨u, fun i ↦ ?_⟩
      have := congrFun hu i
      simpa using this
    choose u hu using hmem
    intro hzero
    have h3 := eval_linSubst y (fun p : κ × ρ ↦ u p.1 p.2) (hasseDeriv I P)
    rw [hzero, map_zero] at h3
    exact hev (by simpa [hu] using h3.symm)

end Bridge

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

-- Source module DiophantineApproximation/SubspaceAuxiliary.lean
section




section

open Finset Height AdmissibleAbsValues Real

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ρ : Type*} [Finite ι] [Finite ρ]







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

















































































end MvPolynomial

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/SubspaceValueBound.lean
section




section

open Finset

noncomputable section

namespace MvPolynomial


section Support

variable {σ K : Type*} [Fintype σ] [Field K]


theorem apply_eval_le_of_forall_support (v : AbsoluteValue K ℝ) {P : MvPolynomial σ K}
    (x : σ → K) {G N : ℝ} (hG : 0 ≤ G)
    (hsupp : ∀ ν ∈ P.support, ∏ j, v (x j) ^ ν j ≤ G) (hN : (#P.support : ℝ) ≤ N) :
    v (eval x P) ≤ N * (⨆ ν, v (P.coeff ν)) * G := by
  have hiSup : ∀ ν : σ →₀ ℕ, v (P.coeff ν) ≤ ⨆ μ, v (P.coeff μ) :=
    fun ν ↦ le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v) ν
  have hnn : (0 : ℝ) ≤ (⨆ ν, v (P.coeff ν)) * G :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) hG
  rw [eval_eq', mul_assoc]
  calc v (∑ ν ∈ P.support, P.coeff ν * ∏ j, x j ^ ν j)
      ≤ ∑ ν ∈ P.support, v (P.coeff ν * ∏ j, x j ^ ν j) := v.sum_le _ _
    _ ≤ ∑ _ν ∈ P.support, (⨆ μ, v (P.coeff μ)) * G := by
        refine Finset.sum_le_sum fun ν hν ↦ ?_
        rw [map_mul, map_prod]
        simp only [map_pow]
        exact mul_le_mul (hiSup ν) (hsupp ν hν)
          (Finset.prod_nonneg fun j _ ↦ by positivity)
          (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    _ = (#P.support : ℝ) * ((⨆ μ, v (P.coeff μ)) * G) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * ((⨆ μ, v (P.coeff μ)) * G) := mul_le_mul_of_nonneg_right hN hnn


theorem apply_eval_le_of_forall_support_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {P : MvPolynomial σ K} (x : σ → K) {G : ℝ} (hG : 0 ≤ G)
    (hsupp : ∀ ν ∈ P.support, ∏ j, v (x j) ^ ν j ≤ G) :
    v (eval x P) ≤ (⨆ ν, v (P.coeff ν)) * G := by
  have hiSup : ∀ ν : σ →₀ ℕ, v (P.coeff ν) ≤ ⨆ μ, v (P.coeff μ) :=
    fun ν ↦ le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v) ν
  have hnn : (0 : ℝ) ≤ (⨆ ν, v (P.coeff ν)) * G :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) hG
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [map_zero, AbsoluteValue.map_zero]
    exact hnn
  rw [eval_eq']
  obtain ⟨ν, hν, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun ν ↦ P.coeff ν * ∏ j, x j ^ ν j)
      (support_nonempty.mpr hP0)
  refine le_trans hle ?_
  rw [map_mul, map_prod]
  simp only [map_pow]
  exact mul_le_mul (hiSup ν) (hsupp ν hν) (Finset.prod_nonneg fun j _ ↦ by positivity)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)

end Support

section Eval

variable {κ ι R : Type*} [CommRing R] [Fintype ι]


theorem eval_blockSubst (A : Matrix ι ι R) (x : κ × ι → R) (P : MvPolynomial (κ × ι) R) :
    eval x (blockSubst A P) = eval (fun p : κ × ι ↦ ∑ i, A p.2 i * x (p.1, i)) P := by
  have h : ((aeval x : MvPolynomial (κ × ι) R →ₐ[R] R).comp (blockSubst A))
      = aeval (fun p : κ × ι ↦ ∑ i, A p.2 i * x (p.1, i)) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, j⟩ := p
    rw [AlgHom.comp_apply, blockSubst_X, map_sum, aeval_X]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, aeval_C, aeval_X]; simp
  have h2 := congrArg (fun f ↦ f P) h
  simpa [aeval_eq_eval] using h2

variable [DecidableEq ι]


theorem eval_eq_eval_blockSubst {A M : Matrix ι ι R} (hMA : M * A = 1) (x : κ × ι → R)
    (P : MvPolynomial (κ × ι) R) :
    eval x P = eval (fun p : κ × ι ↦ ∑ i, A p.2 i * x (p.1, i)) (blockSubst M P) := by
  conv_lhs => rw [← blockSubst_blockSubst hMA P]
  rw [eval_blockSubst]

end Eval



section Pattern

variable {K κ ι : Type*} [Field K] [Fintype κ] [Fintype ι]


theorem abs_sum_mul_sub_le {q : κ → ℝ} (hq : ∀ h, 0 < q h) {d : κ → ℕ} (hd : ∀ h, 0 < d h)
    {D : ℝ} (hdq : ∀ h, D ≤ (d h : ℝ) * q h)
    (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h) {J : κ → ℕ} (hJ : ∀ h, J h ≤ d h) (a : ℝ) :
    a * ∑ h, (J h : ℝ) * q h
      ≤ a * (D * ∑ h, (J h : ℝ) / (d h : ℝ)) + |a| * ∑ h, q h := by
  have hdpos : ∀ h, (0 : ℝ) < (d h : ℝ) := fun h ↦ by exact_mod_cast hd h
  have hratio0 : ∀ h, (0 : ℝ) ≤ (J h : ℝ) / (d h : ℝ) := fun h ↦
    div_nonneg (Nat.cast_nonneg _) (hdpos h).le
  have hratio1 : ∀ h, (J h : ℝ) / (d h : ℝ) ≤ 1 := fun h ↦
    (div_le_one (hdpos h)).mpr (by exact_mod_cast hJ h)
  have hsplit : ∀ h, ((J h : ℝ) / (d h : ℝ)) * ((d h : ℝ) * q h) = (J h : ℝ) * q h := fun h ↦ by
    have hr : ((J h : ℝ) / (d h : ℝ)) * ((d h : ℝ) * q h)
        = (J h : ℝ) * q h * ((d h : ℝ) / (d h : ℝ)) := by ring
    rw [hr, div_self (hdpos h).ne', mul_one]
  have hlow : D * ∑ h, (J h : ℝ) / (d h : ℝ) ≤ ∑ h, (J h : ℝ) * q h := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [← hsplit h, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hdq h) (hratio0 h)
  have hhigh : ∑ h, (J h : ℝ) * q h ≤ D * ∑ h, (J h : ℝ) / (d h : ℝ) + ∑ h, q h := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [← hsplit h]
    calc ((J h : ℝ) / (d h : ℝ)) * ((d h : ℝ) * q h)
        ≤ ((J h : ℝ) / (d h : ℝ)) * (D + q h) :=
          mul_le_mul_of_nonneg_left (hdq' h) (hratio0 h)
      _ = D * ((J h : ℝ) / (d h : ℝ)) + ((J h : ℝ) / (d h : ℝ)) * q h := by ring
      _ ≤ D * ((J h : ℝ) / (d h : ℝ)) + q h := by
          nlinarith [mul_le_mul_of_nonneg_right (hratio1 h) (hq h).le]
  have hqsum : (0 : ℝ) ≤ ∑ h, q h := Finset.sum_nonneg fun h _ ↦ (hq h).le
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    nlinarith [mul_le_mul_of_nonneg_left hhigh ha]
  · rw [abs_of_neg ha]
    nlinarith [mul_le_mul_of_nonpos_left hlow ha.le]



theorem prod_pow_apply_le (v : AbsoluteValue K ℝ) {Z : ℝ} (hZ : 1 ≤ Z)
    {c : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h) {d : κ → ℕ} (hd : ∀ h, 0 < d h)
    {D : ℝ} (hD : 0 ≤ D) (hdq : ∀ h, D ≤ (d h : ℝ) * q h)
    (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    {w : κ × ι → K} (hw : ∀ p : κ × ι, v (w p) ≤ Z * Real.exp (c p.2 * q p.1))
    {J : κ × ι →₀ ℕ} (hJ : ∀ h, ∑ j, J (h, j) ≤ d h)
    {Δ mean : ℝ} (hJc : ∀ j, |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ) :
    ∏ p, v (w p) ^ J p
      ≤ Z ^ (∑ h, d h) * Real.exp (D * (mean * ∑ j, c j + Δ * ∑ j, |c j|)
          + (∑ h, q h) * ∑ j, |c j|) := by
  have hZ0 : (0 : ℝ) < Z := lt_of_lt_of_le zero_lt_one hZ
  have h1 : ∏ p, v (w p) ^ J p ≤ ∏ p : κ × ι, (Z * Real.exp (c p.2 * q p.1)) ^ J p :=
    Finset.prod_le_prod (fun p _ ↦ pow_nonneg (v.nonneg _) _)
      (fun p _ ↦ pow_le_pow_left₀ (v.nonneg _) (hw p) _)
  have h2 : ∏ p : κ × ι, (Z * Real.exp (c p.2 * q p.1)) ^ J p
      = Z ^ (∑ p : κ × ι, J p) * Real.exp (∑ p : κ × ι, c p.2 * q p.1 * (J p : ℝ)) := by
    rw [Finset.prod_congr rfl (fun p (_ : p ∈ (univ : Finset (κ × ι))) ↦ mul_pow Z _ (J p)),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Real.exp_sum]
    refine congrArg (fun r ↦ Z ^ (∑ p : κ × ι, J p) * r) (Finset.prod_congr rfl fun p _ ↦ ?_)
    rw [← Real.exp_nat_mul]
    ring_nf
  have h3 : ∑ p : κ × ι, (J p) ≤ ∑ h, d h := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦ hJ h
  have h5 : ∑ p : κ × ι, c p.2 * q p.1 * (J p : ℝ)
      = ∑ j, c j * ∑ h, (J (h, j) : ℝ) * q h := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by ring
  have hterm : ∀ j, c j * ∑ h, (J (h, j) : ℝ) * q h
      ≤ c j * (D * ∑ h, (J (h, j) : ℝ) / (d h : ℝ)) + |c j| * ∑ h, q h := fun j ↦
    abs_sum_mul_sub_le hq hd hdq hdq' (J := fun h ↦ J (h, j))
      (fun h ↦ le_trans (Finset.single_le_sum (f := fun j' ↦ J (h, j'))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) (hJ h)) (c j)
  have hmean : ∀ j, c j * (∑ h, (J (h, j) : ℝ) / (d h : ℝ)) ≤ c j * mean + |c j| * Δ := by
    intro j
    have hd1 : c j * ((∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean) ≤ |c j| * Δ := by
      calc c j * ((∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean)
          ≤ |c j * ((∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean)| := le_abs_self _
        _ = |c j| * |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| := abs_mul _ _
        _ ≤ |c j| * Δ := mul_le_mul_of_nonneg_left (hJc j) (abs_nonneg _)
    nlinarith [hd1]
  have h6 : ∑ j, c j * ∑ h, (J (h, j) : ℝ) * q h
      ≤ D * (mean * ∑ j, c j + Δ * ∑ j, |c j|) + (∑ h, q h) * ∑ j, |c j| := by
    calc ∑ j, c j * ∑ h, (J (h, j) : ℝ) * q h
        ≤ ∑ j, (c j * (D * ∑ h, (J (h, j) : ℝ) / (d h : ℝ)) + |c j| * ∑ h, q h) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = D * ∑ j, c j * (∑ h, (J (h, j) : ℝ) / (d h : ℝ)) + (∑ h, q h) * ∑ j, |c j| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ D * ∑ j, (c j * mean + |c j| * Δ) + (∑ h, q h) * ∑ j, |c j| := by
          have hsum := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) ↦ hmean j) hD
          linarith
      _ = D * (mean * ∑ j, c j + Δ * ∑ j, |c j|) + (∑ h, q h) * ∑ j, |c j| := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          ring
  refine le_trans h1 (le_trans (le_of_eq h2) ?_)
  refine mul_le_mul (pow_le_pow_right₀ hZ h3) ?_ (Real.exp_nonneg _)
    (pow_nonneg hZ0.le _)
  rw [Real.exp_le_exp, h5]
  exact h6

end Pattern




section Expansion

variable {K κ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Nonempty ι]

omit [DecidableEq κ] in

theorem apply_eval_le_expansion (v : AbsoluteValue K ℝ) {A M : Matrix ι ι K} (hMA : M * A = 1)
    {T : MvPolynomial (κ × ι) K} {X : κ × ι → K}
    {Z : ℝ} (hZ : 1 ≤ Z) {c : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i)) ≤ Z * Real.exp (c j * q h))
    {Δ mean : ℝ}
    (hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h)
    (hJc : ∀ J ∈ (blockSubst M T).support, ∀ j,
      |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ)
    (hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ ∑ h, d h)
    {N : ℝ} (hN : (#(blockSubst M T).support : ℝ) ≤ N) :
    v (eval X T)
      ≤ N * ((#T.support : ℝ) * ((⨆ ν, v (T.coeff ν))
          * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ (∑ h, d h)))
        * (Z ^ (∑ h, d h) * Real.exp (D * (mean * ∑ j, c j + Δ * ∑ j, |c j|)
            + (∑ h, q h) * ∑ j, |c j|)) := by
  have hZ0 : (0 : ℝ) < Z := lt_of_lt_of_le zero_lt_one hZ
  set w : κ × ι → K := fun p ↦ ∑ i, A p.2 i * X (p.1, i) with hwdef
  set G : ℝ := Z ^ (∑ h, d h) * Real.exp (D * (mean * ∑ j, c j + Δ * ∑ j, |c j|)
      + (∑ h, q h) * ∑ j, |c j|) with hGdef
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    positivity
  have hsupp : ∀ J ∈ (blockSubst M T).support, ∏ p, v (w p) ^ J p ≤ G := by
    intro J hJ
    exact prod_pow_apply_le v hZ hq hd hD hdq hdq' (fun p ↦ hX p.1 p.2) (hJdeg J hJ) (hJc J hJ)
  have hmain := apply_eval_le_of_forall_support v (P := blockSubst M T) w hG0 hsupp hN
  rw [eval_eq_eval_blockSubst hMA X T]
  refine le_trans hmain ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (le_trans (by positivity) hN))
    hG0
  exact iSup_coeff_blockSubst_le v M hTsupp

omit [DecidableEq κ] [Nonempty ι] in

theorem apply_eval_le_expansion_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {A M : Matrix ι ι K} (hMA : M * A = 1)
    {T : MvPolynomial (κ × ι) K} {X : κ × ι → K}
    {Z : ℝ} (hZ : 1 ≤ Z) {c : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i)) ≤ Z * Real.exp (c j * q h))
    {Δ mean : ℝ}
    (hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h)
    (hJc : ∀ J ∈ (blockSubst M T).support, ∀ j,
      |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ)
    (hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ ∑ h, d h) :
    v (eval X T)
      ≤ (⨆ ν, v (T.coeff ν)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ (∑ h, d h)
        * (Z ^ (∑ h, d h) * Real.exp (D * (mean * ∑ j, c j + Δ * ∑ j, |c j|)
            + (∑ h, q h) * ∑ j, |c j|)) := by
  have hZ0 : (0 : ℝ) < Z := lt_of_lt_of_le zero_lt_one hZ
  set w : κ × ι → K := fun p ↦ ∑ i, A p.2 i * X (p.1, i) with hwdef
  set G : ℝ := Z ^ (∑ h, d h) * Real.exp (D * (mean * ∑ j, c j + Δ * ∑ j, |c j|)
      + (∑ h, q h) * ∑ j, |c j|) with hGdef
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    positivity
  have hsupp : ∀ J ∈ (blockSubst M T).support, ∏ p, v (w p) ^ J p ≤ G := by
    intro J hJ
    exact prod_pow_apply_le v hZ hq hd hD hdq hdq' (fun p ↦ hX p.1 p.2) (hJdeg J hJ) (hJc J hJ)
  have hmain :=
    apply_eval_le_of_forall_support_of_isNonarchimedean hv (P := blockSubst M T) w hG0 hsupp
  rw [eval_eq_eval_blockSubst hMA X T]
  refine le_trans hmain ?_
  exact mul_le_mul_of_nonneg_right (iSup_coeff_blockSubst_le_of_isNonarchimedean hv M hTsupp) hG0

end Expansion



section Place

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Nonempty ι]

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] in

theorem IsMultiHomogeneous.totalDegree_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) : P.totalDegree ≤ ∑ h, d h := by
  refine Finset.sup_le fun ν hν ↦ ?_
  rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  exact le_of_eq (Finset.sum_congr rfl fun h _ ↦ hP (mem_support_iff.mp hν) h)

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] in

theorem IsMultiHomogeneous.card_support_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) : #P.support ≤ ∏ p : κ × ι, (d p.1 + 1) :=
  MvPolynomial.card_support_le fun p ↦ hP.degreeOf_le p.1 p.2

variable {ρ : Type*} [Fintype ρ] [Nonempty ρ]

omit [DecidableEq κ] in

theorem apply_eval_hasseDeriv_le_place (v : AbsoluteValue K ℝ) {A M : Matrix ι ι K}
    (hMA : M * A = 1) {d : κ → ℕ} (hd : ∀ h, 0 < d h) {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) {X : κ × ι → K}
    {Pb : ℝ} (hPb : 1 ≤ Pb) (hW : (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 ≤ Pb)
    {cc : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i))
      ≤ (Fintype.card ρ : ℝ) * Pb * Real.exp (cc j * q h))
    {Δ mean : ℝ}
    (hJc : ∀ J ∈ (blockSubst M (hasseDeriv I P)).support, ∀ j,
      |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ) :
    v (eval X (hasseDeriv I P))
      ≤ ((∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
          * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
        * (⨆ ν, v (P.coeff ν))
        * (Pb ^ (2 * ∑ h, d h)
          * Real.exp (D * (mean * ∑ j, cc j + Δ * ∑ j, |cc j|) + (∑ h, q h) * ∑ j, |cc j|)) := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set T := hasseDeriv I P with hTdef
  set Nbox : ℝ := ∏ p : κ × ι, ((d p.1 : ℝ) + 1) with hNbox
  have hPb0 : (0 : ℝ) < Pb := lt_of_lt_of_le zero_lt_one hPb
  have hcardι : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hT : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) T := hP.hasseDeriv I
  have hTle : ∀ h, d h - ∑ i, I (h, i) ≤ d h := fun h ↦ Nat.sub_le _ _
  have hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ Dsum := by
    intro ν hν
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦
      le_trans (le_of_eq (hT (mem_support_iff.mp hν) h)) (hTle h)
  have hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h := by
    intro J hJ h
    exact le_trans (le_of_eq ((hT.blockSubst M) (mem_support_iff.mp hJ) h)) (hTle h)
  have hNbox0 : (1 : ℝ) ≤ Nbox := by
    rw [hNbox]
    refine Finset.one_le_prod fun p _ ↦ ?_
    have : (0 : ℝ) ≤ (d p.1 : ℝ) := Nat.cast_nonneg _
    linarith
  have hnat : ∀ Pq : MvPolynomial (κ × ι) K,
      IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) Pq → (#Pq.support : ℝ) ≤ Nbox := by
    intro Pq hPq
    have h0 : #Pq.support ≤ ∏ p : κ × ι, (d p.1 + 1) :=
      le_trans hPq.card_support_le (Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun p _ ↦ by omega)
    have h1 : (#Pq.support : ℝ) ≤ ((∏ p : κ × ι, (d p.1 + 1) : ℕ) : ℝ) := by exact_mod_cast h0
    refine le_trans h1 (le_of_eq ?_)
    rw [hNbox, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _ ↦ by push_cast; ring
  have hN : (#(blockSubst M T).support : ℝ) ≤ Nbox := hnat _ (hT.blockSubst M)
  have hNT : (#T.support : ℝ) ≤ Nbox := hnat _ hT
  have hcardρ : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hZ : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) * Pb := by nlinarith
  have hmain := apply_eval_le_expansion v hMA hZ hq hd hD hdq hdq' hX hJdeg hJc hTsupp hN
  refine le_trans hmain ?_
  set S : ℝ := ⨆ ν, v (P.coeff ν) with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ v.nonneg _
  set gain : ℝ := Real.exp (D * (mean * ∑ j, cc j + Δ * ∑ j, |cc j|) + (∑ h, q h) * ∑ j, |cc j|)
    with hgain
  have hgain0 : 0 ≤ gain := Real.exp_nonneg _
  have hW0 : (0 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_trans zero_le_one le_sup_right
  have hSupT : (⨆ ν, v (T.coeff ν)) ≤ 2 ^ Dsum * S := by
    refine le_trans (iSup_coeff_hasseDeriv_le v I P) ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hP.totalDegree_le) hS0
  have hcard0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := by positivity
  have hc1 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) :=
    mul_nonneg hcard0 hW0
  have hpow : ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum
      ≤ ((Fintype.card ι : ℝ) * Pb) ^ Dsum :=
    pow_le_pow_left₀ hc1 (mul_le_mul_of_nonneg_left hW hcard0) _
  have hbc : (⨆ ν, v (T.coeff ν))
        * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum
      ≤ (2 ^ Dsum * S) * ((Fintype.card ι : ℝ) * Pb) ^ Dsum :=
    mul_le_mul hSupT hpow (pow_nonneg hc1 _) (by positivity)
  have habc : (#T.support : ℝ)
        * ((⨆ ν, v (T.coeff ν))
          * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum)
      ≤ Nbox * ((2 ^ Dsum * S) * ((Fintype.card ι : ℝ) * Pb) ^ Dsum) :=
    mul_le_mul hNT hbc
      (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (pow_nonneg hc1 _))
      (le_trans zero_le_one hNbox0)
  have hstep : Nbox * ((#T.support : ℝ) * ((⨆ ν, v (T.coeff ν))
        * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum))
      * (((Fintype.card ρ : ℝ) * Pb) ^ Dsum * gain)
      ≤ Nbox * (Nbox * ((2 ^ Dsum * S) * ((Fintype.card ι : ℝ) * Pb) ^ Dsum))
        * (((Fintype.card ρ : ℝ) * Pb) ^ Dsum * gain) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habc ?_) ?_
    · linarith
    · positivity
  refine le_trans hstep (le_of_eq ?_)
  rw [mul_pow ((Fintype.card ι : ℝ)) Pb, mul_pow ((Fintype.card ρ : ℝ)) Pb,
    mul_pow (2 * (Fintype.card ι : ℝ)) ((Fintype.card ρ : ℝ)),
    mul_pow (2 : ℝ) ((Fintype.card ι : ℝ)), Nat.two_mul, pow_add]
  ring

omit [DecidableEq κ] [Nonempty ι] [Nonempty ρ] in

theorem apply_eval_hasseDeriv_le_place_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {A M : Matrix ι ι K}
    (hMA : M * A = 1) {d : κ → ℕ} (hd : ∀ h, 0 < d h) {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) {X : κ × ι → K}
    {Pb : ℝ} (hPb : 1 ≤ Pb) (hW : (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 ≤ Pb)
    {cc : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i)) ≤ Pb * Real.exp (cc j * q h))
    {Δ mean : ℝ}
    (hJc : ∀ J ∈ (blockSubst M (hasseDeriv I P)).support, ∀ j,
      |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ) :
    v (eval X (hasseDeriv I P))
      ≤ (⨆ ν, v (P.coeff ν))
        * (Pb ^ (2 * ∑ h, d h)
          * Real.exp (D * (mean * ∑ j, cc j + Δ * ∑ j, |cc j|) + (∑ h, q h) * ∑ j, |cc j|)) := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set T := hasseDeriv I P with hTdef
  have hPb0 : (0 : ℝ) < Pb := lt_of_lt_of_le zero_lt_one hPb
  have hT : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) T := hP.hasseDeriv I
  have hTle : ∀ h, d h - ∑ i, I (h, i) ≤ d h := fun h ↦ Nat.sub_le _ _
  have hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ Dsum := by
    intro ν hν
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦
      le_trans (le_of_eq (hT (mem_support_iff.mp hν) h)) (hTle h)
  have hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h := by
    intro J hJ h
    exact le_trans (le_of_eq ((hT.blockSubst M) (mem_support_iff.mp hJ) h)) (hTle h)
  have hmain := apply_eval_le_expansion_of_isNonarchimedean hv hMA hPb hq hd hD hdq hdq' hX
    hJdeg hJc hTsupp
  refine le_trans hmain ?_
  set S : ℝ := ⨆ ν, v (P.coeff ν) with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ v.nonneg _
  set gain : ℝ := Real.exp (D * (mean * ∑ j, cc j + Δ * ∑ j, |cc j|) + (∑ h, q h) * ∑ j, |cc j|)
    with hgain
  have hgain0 : 0 ≤ gain := Real.exp_nonneg _
  have hW0 : (0 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_trans zero_le_one le_sup_right
  have hSupT : (⨆ ν, v (T.coeff ν)) ≤ S := iSup_coeff_hasseDeriv_le_of_isNonarchimedean hv I P
  have hpow : ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ Dsum ≤ Pb ^ Dsum :=
    pow_le_pow_left₀ hW0 hW _
  have hstep : (⨆ ν, v (T.coeff ν)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ Dsum
      * (Pb ^ Dsum * gain) ≤ S * Pb ^ Dsum * (Pb ^ Dsum * gain) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul hSupT hpow (pow_nonneg hW0 _) hS0) ?_
    positivity
  refine le_trans hstep (le_of_eq ?_)
  rw [Nat.two_mul, pow_add]
  ring

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty ρ] in

theorem apply_eval_hasseDeriv_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) {X : κ × ι → K}
    {Pb : ℝ} (hPb : 1 ≤ Pb) (hXle : ∀ p, v (X p) ≤ Pb) :
    v (eval X (hasseDeriv I P)) ≤ (⨆ ν, v (P.coeff ν)) * Pb ^ (2 * ∑ h, d h) := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set T := hasseDeriv I P with hTdef
  have hPb0 : (0 : ℝ) < Pb := lt_of_lt_of_le zero_lt_one hPb
  have hT : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) T := hP.hasseDeriv I
  have hTle : ∀ h, d h - ∑ i, I (h, i) ≤ d h := fun h ↦ Nat.sub_le _ _
  have hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ Dsum := by
    intro ν hν
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦
      le_trans (le_of_eq (hT (mem_support_iff.mp hν) h)) (hTle h)
  have hsupp : ∀ ν ∈ T.support, ∏ p, v (X p) ^ ν p ≤ Pb ^ Dsum := by
    intro ν hν
    calc ∏ p, v (X p) ^ ν p ≤ ∏ p : κ × ι, Pb ^ ν p :=
          Finset.prod_le_prod (fun p _ ↦ pow_nonneg (v.nonneg _) _)
            (fun p _ ↦ pow_le_pow_left₀ (v.nonneg _) (hXle p) _)
      _ = Pb ^ (∑ p : κ × ι, ν p) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ Pb ^ Dsum := pow_le_pow_right₀ hPb (hTsupp ν hν)
  have hmain := apply_eval_le_of_forall_support_of_isNonarchimedean hv (P := T) X
    (pow_nonneg hPb0.le _) hsupp
  refine le_trans hmain ?_
  set S : ℝ := ⨆ ν, v (P.coeff ν) with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hSupT : (⨆ ν, v (T.coeff ν)) ≤ S := iSup_coeff_hasseDeriv_le_of_isNonarchimedean hv I P
  calc (⨆ ν, v (T.coeff ν)) * Pb ^ Dsum ≤ S * Pb ^ Dsum :=
        mul_le_mul_of_nonneg_right hSupT (pow_nonneg hPb0.le _)
    _ ≤ S * Pb ^ (2 * Dsum) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hPb (by omega)) hS0



end Place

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

-- Source module DiophantineApproximation/SubspaceKeyInequality.lean
section




section

open Finset Module

noncomputable section

namespace Height

variable {K : Type*} [Field K]


theorem one_le_prod_max_one' {Θ : Type*} (v : AbsoluteValue K ℝ) (β : Θ → K)
    (s : Finset Θ) : (1 : ℝ) ≤ ∏ θ' ∈ s, max (v (β θ')) 1 := by
  calc (1 : ℝ) = ∏ _θ' ∈ s, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ ∏ θ' ∈ s, max (v (β θ')) 1 :=
        Finset.prod_le_prod (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_max_right _ _)

theorem le_prod_max_one {Θ : Type*} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K) (θ : Θ) :
    max (v (β θ)) 1 ≤ ∏ θ', max (v (β θ')) 1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ θ)]
  exact le_mul_of_one_le_right (le_trans zero_le_one (le_max_right _ _))
    (one_le_prod_max_one' v β _)


theorem apply_le_prod_max_one {Θ : Type*} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K)
    (θ : Θ) : v (β θ) ≤ ∏ θ', max (v (β θ')) 1 :=
  le_trans (le_max_left _ _) (le_prod_max_one v β θ)


theorem one_le_prod_max_one {Θ : Type*} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K) :
    (1 : ℝ) ≤ ∏ θ', max (v (β θ')) 1 :=
  one_le_prod_max_one' v β _


theorem iSup_sup_one_le_prod_max_one {Θ σ : Type*} [Fintype Θ]
    (v : AbsoluteValue K ℝ) (β : Θ → K) (g : σ → Θ) (x : σ → K) (hx : ∀ s, x s = β (g s)) :
    (⨆ s, v (x s)) ⊔ 1 ≤ ∏ θ', max (v (β θ')) 1 := by
  refine sup_le (Real.iSup_le (fun s ↦ ?_) (le_trans zero_le_one (one_le_prod_max_one v β)))
    (one_le_prod_max_one v β)
  rw [hx s]
  exact apply_le_prod_max_one v β (g s)

end Height

namespace AbsoluteValue

variable {K : Type*} [Field K] {ι : Type*}


theorem apply_dual_sum_smul_le {ρ : Type*} [Fintype ρ] (v : AbsoluteValue K ℝ)
    (l : Module.Dual K (ι → K)) (y : ρ → ι → K) (z : ρ → K) {Zb G : ℝ}
    (hZb : 0 ≤ Zb) (hz : ∀ r, v (z r) ≤ Zb) (hy : ∀ r, v (l (y r)) ≤ G) :
    v (l (∑ r, z r • y r)) ≤ (Fintype.card ρ : ℝ) * (Zb * G) := by
  rw [map_sum]
  refine le_trans (v.sum_le _ _) ?_
  calc ∑ r, v (l (z r • y r)) ≤ ∑ _r : ρ, Zb * G := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [map_smul, smul_eq_mul, map_mul]
        exact mul_le_mul (hz r) (hy r) (v.nonneg _) hZb
    _ = (Fintype.card ρ : ℝ) * (Zb * G) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]


theorem apply_dual_sum_smul_le_of_isNonarchimedean {ρ : Type*} [Fintype ρ]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (l : Module.Dual K (ι → K)) (y : ρ → ι → K) (z : ρ → K) {Zb G : ℝ}
    (hZb : 0 ≤ Zb) (hG : 0 ≤ G) (hz : ∀ r, v (z r) ≤ Zb) (hy : ∀ r, v (l (y r)) ≤ G) :
    v (l (∑ r, z r • y r)) ≤ Zb * G := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Finset.univ_eq_empty, Finset.sum_empty, map_zero, AbsoluteValue.map_zero]
    exact mul_nonneg hZb hG
  rw [map_sum]
  obtain ⟨r, _, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun r ↦ l (z r • y r)) Finset.univ_nonempty
  refine le_trans hle ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_mul (hz r) (hy r) (v.nonneg _) hZb

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]


def formMatrix (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (v : AbsoluteValue K ℝ) :
    Matrix ι ι K := LinearMap.toMatrix' (LinearMap.pi (L v))

theorem formMatrix_apply (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (v : AbsoluteValue K ℝ)
    (j i : ι) : formMatrix L v j i = L v j (Pi.single i 1) :=
  LinearMap.toMatrix'_pi_apply _ _ _


theorem sum_formMatrix_mul (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (v : AbsoluteValue K ℝ) (j : ι) (x : ι → K) :
    ∑ i, formMatrix L v j i * x i = L v j x := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : ι → K) := by
    funext i'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, formMatrix_apply, mul_comm]


theorem isUnit_det_formMatrix {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {v : AbsoluteValue K ℝ} (hL : LinearIndependent K (L v)) :
    IsUnit (formMatrix L v).det := by
  rw [formMatrix, LinearMap.det_toMatrix']
  exact isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hL)

theorem inv_mul_formMatrix {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {v : AbsoluteValue K ℝ} (hL : LinearIndependent K (L v)) :
    (formMatrix L v)⁻¹ * formMatrix L v = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_formMatrix hL)

variable [NumberField K]


def approxAbsWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i, |c v.1 i| + ∑ v ∈ Sfin, ∑ i, |c v.1 i|

omit [DecidableEq ι] in
theorem approxAbsWeight_nonneg (Sfin : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) : 0 ≤ approxAbsWeight Sfin c := by
  refine add_nonneg (Finset.sum_nonneg fun v _ ↦ ?_) (Finset.sum_nonneg fun v _ ↦ ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  · exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _



def sPlace (Sfin : Finset (FinitePlace K)) :
    InfinitePlace K ⊕ ↥Sfin → AbsoluteValue K ℝ :=
  Sum.elim (fun w ↦ w.1) fun w ↦ (w : FinitePlace K).1


def refFamily (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (Sfin : Finset (FinitePlace K))
    (B : ℕ) :
    ((InfinitePlace K ⊕ ↥Sfin) × ι × ι) ⊕ ↥(Finset.Icc (-(B : ℤ)) (B : ℤ)) → K :=
  Sum.elim (fun t ↦ (formMatrix L (sPlace Sfin t.1))⁻¹ t.2.1 t.2.2) fun k ↦ ((k : ℤ) : K)

section Point

variable {ρ : Type*} [Fintype ρ]

omit [Fintype ι] [DecidableEq ι] [NumberField K] in

theorem funext_point (z : ρ → ℤ) (y : ρ → ι → K) :
    (fun i ↦ ∑ l, (z l : K) * y l i) = ∑ l, (z l : K) • y l := by
  funext i
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ rfl

omit [NumberField K] in

theorem apply_form_point_le (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (v : AbsoluteValue K ℝ) {cc : ι → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb)
    (hyQ : ∀ (l : ρ) (j : ι), v (L v j (y l)) ≤ Q ^ cc j) (j : ι) :
    v (∑ i, formMatrix L v j i * (∑ l, (z l : K) * y l i))
      ≤ (Fintype.card ρ : ℝ) * Pb * Real.exp (cc j * Real.log Q) := by
  rw [sum_formMatrix_mul, funext_point]
  have hexp : Q ^ cc j = Real.exp (cc j * Real.log Q) := by
    rw [Real.rpow_def_of_pos hQ, mul_comm]
  rw [mul_assoc]
  refine le_trans (AbsoluteValue.apply_dual_sum_smul_le v (L v j) y (fun l ↦ ((z l : K)))
    (le_trans zero_le_one hPb) hzPb fun l ↦ hyQ l j) ?_
  rw [hexp]

omit [NumberField K] in

theorem apply_form_point_le_of_isNonarchimedean (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {cc : ι → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb)
    (hyQ : ∀ (l : ρ) (j : ι), v (L v j (y l)) ≤ Q ^ cc j) (j : ι) :
    v (∑ i, formMatrix L v j i * (∑ l, (z l : K) * y l i))
      ≤ Pb * Real.exp (cc j * Real.log Q) := by
  rw [sum_formMatrix_mul, funext_point]
  have hexp : Q ^ cc j = Real.exp (cc j * Real.log Q) := by
    rw [Real.rpow_def_of_pos hQ, mul_comm]
  refine le_trans (AbsoluteValue.apply_dual_sum_smul_le_of_isNonarchimedean hv (L v j) y
    (fun l ↦ ((z l : K))) (le_trans zero_le_one hPb) (Real.rpow_nonneg hQ.le _) hzPb
    fun l ↦ hyQ l j) ?_
  rw [hexp]

omit [Fintype ι] [DecidableEq ι] [NumberField K] in

theorem apply_point_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb) (hyv : ∀ (l : ρ) (i : ι), v (y l i) ≤ 1) (i : ι) :
    v (∑ l, (z l : K) * y l i) ≤ Pb := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Finset.univ_eq_empty, Finset.sum_empty, AbsoluteValue.map_zero]
    exact le_trans zero_le_one hPb
  obtain ⟨l, _, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun l ↦ (z l : K) * y l i) Finset.univ_nonempty
  refine le_trans hle ?_
  rw [map_mul]
  calc v ((z l : K)) * v (y l i) ≤ Pb * 1 :=
        mul_le_mul (hzPb l) (hyv l i) (v.nonneg _) (le_trans zero_le_one hPb)
    _ = Pb := mul_one Pb

end Point




section KeyInequality

open MvPolynomial Height

variable {κ ρ : Type*} [Fintype κ] [Fintype ρ] [Nonempty ρ] [Nonempty ι]


theorem subspace_key_inequality
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {Q : κ → ℝ} (hQ : ∀ h, 1 < Q h)
    {y : κ → ρ → ι → K} (hy : ∀ h l, y h l ∈ approxDomain Sfin L cf (Q h))
    {B : ℕ} {z : κ → ρ → ℤ} (hz : ∀ h l, (z h l).natAbs ≤ B)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * Real.log (Q h))
    (hdq' : ∀ h, (d h : ℝ) * Real.log (Q h) ≤ D + Real.log (Q h))
    {P : MvPolynomial (κ × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous d P)
    {I : κ × ι →₀ ℕ}
    (hne : eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : K) * y p.1 l p.2) (hasseDeriv I P) ≠ 0)
    {Δ mean : ℝ}
    (hpat : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (J : κ × ι →₀ ℕ),
      (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I P)).coeff J ≠ 0 →
      ∀ j, |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ) :
    0 ≤ (Height.totalWeight K : ℝ)
        * Real.log ((∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
          * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
      + P.logHeight
      + 2 * ((∑ h, d h : ℕ) : ℝ) * ∑ θ, Real.log (Height.mulHeight₁ (refFamily L Sfin B θ))
      + D * (mean * approxWeight Sfin cf + Δ * approxAbsWeight Sfin cf)
      + (∑ h, Real.log (Q h)) * approxAbsWeight Sfin cf := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set X : κ × ι → K := fun p ↦ ∑ l, (z p.1 l : K) * y p.1 l p.2 with hXdef
  set dd : κ × ι → ℕ := fun p ↦ d p.1 with hdd
  have hdeg : ∀ p, P.degreeOf p ≤ dd p := fun p ↦ hP.degreeOf_le p.1 p.2
  set xc : (∀ p : κ × ι, Fin (dd p + 1)) → K := fun bx ↦ P.coeff (boxMonomial dd bx) with hxcdef
  set β := refFamily L Sfin B with hβdef
  set Pb : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ θ, max (v (β θ)) 1 with hPbdef
  set q : κ → ℝ := fun h ↦ Real.log (Q h) with hqdef
  set gain : AbsoluteValue K ℝ → ℝ := fun v ↦
    Real.exp (D * (mean * ∑ j, cf v j + Δ * ∑ j, |cf v j|) + (∑ h, q h) * ∑ j, |cf v j|)
    with hgaindef
  set C : ℝ := (∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
      * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ Dsum with hCdef
  -- basic positivity
  have hq : ∀ h, 0 < q h := fun h ↦ Real.log_pos (hQ h)
  have hQ0 : ∀ h, 0 < Q h := fun h ↦ lt_trans zero_lt_one (hQ h)
  have hPb1 : ∀ v, (1 : ℝ) ≤ Pb v := fun v ↦ one_le_prod_max_one v β
  have hC1 : (1 : ℝ) ≤ C := by
    refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · refine one_le_pow₀ (Finset.one_le_prod fun p _ ↦ ?_)
      have : (0 : ℝ) ≤ (d p.1 : ℝ) := Nat.cast_nonneg _
      linarith
    · refine one_le_pow₀ ?_
      have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
      have h2 : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) := by exact_mod_cast Fintype.card_pos
      nlinarith
  -- the grid integers and the matrix entries lie in the reference family
  have hzmem : ∀ (h : κ) (l : ρ) (v : AbsoluteValue K ℝ), v ((z h l : K)) ≤ Pb v := by
    intro h l v
    have hmem : z h l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
      rw [Finset.mem_Icc]
      have := hz h l
      omega
    exact apply_le_prod_max_one v β (Sum.inr ⟨z h l, hmem⟩)
  have hWmem : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (v : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, v ((formMatrix L (sPlace Sfin a))⁻¹ p.1 p.2)) ⊔ 1 ≤ Pb v := by
    intro a v
    exact iSup_sup_one_le_prod_max_one v β (fun p : ι × ι ↦ Sum.inl (a, p.1, p.2))
      (fun p ↦ (formMatrix L (sPlace Sfin a))⁻¹ p.1 p.2) fun p ↦ rfl
  -- the coefficient vector
  have hiSup : ∀ v : AbsoluteValue K ℝ, (⨆ bx, v (xc bx)) = ⨆ ν, v (P.coeff ν) :=
    fun v ↦ iSup_coeff_boxMonomial v hdeg
  have hxc0 : xc ≠ 0 := by
    obtain ⟨ν, hν⟩ := support_nonempty.mpr hP0
    obtain ⟨bx, hbx⟩ := mem_range_boxMonomial_of_mem_support hdeg hν
    refine Function.ne_iff.mpr ⟨bx, ?_⟩
    change P.coeff (boxMonomial dd bx) ≠ (0 : K)
    rw [hbx]
    exact mem_support_iff.mp hν
  -- the pattern at a place of `S`
  have hJc : ∀ (a : InfinitePlace K ⊕ ↥Sfin),
      ∀ J ∈ (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I P)).support,
        ∀ j, |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ :=
    fun a J hJ ↦ hpat a J (mem_support_iff.mp hJ)
  set t : FinitePlace K → ℝ := fun v ↦ if v ∈ Sfin then gain v.1 else 1 with htdef
  have hprodpow : ∀ v : AbsoluteValue K ℝ,
      (∏ θ, max (v (β θ)) 1 ^ (2 * Dsum)) = Pb v ^ (2 * Dsum) := fun v ↦ by
    rw [hPbdef, ← Finset.prod_pow]
  -- the bound at an infinite place
  have hinf : ∀ w : InfinitePlace K,
      w (eval X (hasseDeriv I P))
        ≤ C * (⨆ bx, w.1 (xc bx)) * (∏ θ, max (w.1 (β θ)) 1 ^ (2 * Dsum)) * gain w.1 := by
    intro w
    have hMA : ((formMatrix L w.1)⁻¹) * formMatrix L w.1 = 1 := inv_mul_formMatrix (hLinf w)
    have hXb : ∀ (h : κ) (j : ι), w.1 (∑ i, formMatrix L w.1 j i * X (h, i))
        ≤ (Fintype.card ρ : ℝ) * Pb w.1 * Real.exp (cf w.1 j * q h) :=
      fun h j ↦ apply_form_point_le L w.1 (hQ0 h) (hPb1 w.1) (fun l ↦ hzmem h l w.1)
        (fun l j' ↦ (hy h l).1 w j') j
    have hbound := apply_eval_hasseDeriv_le_place (ρ := ρ) w.1 hMA hd hP I (hPb1 w.1)
      (hWmem (Sum.inl w) w.1) hq hD hdq hdq' hXb (hJc (Sum.inl w))
    rw [hprodpow, hiSup w.1, mul_assoc]
    exact hbound
  -- the bound at a finite place
  have hfin : ∀ v : FinitePlace K,
      v (eval X (hasseDeriv I P))
        ≤ (⨆ bx, v.1 (xc bx)) * (∏ θ, max (v.1 (β θ)) 1 ^ (2 * Dsum)) * t v := by
    intro v
    have hna : IsNonarchimedean (v.1 : K → ℝ) := fun a b ↦ v.add_le a b
    by_cases hv : v ∈ Sfin
    · have hMA : ((formMatrix L v.1)⁻¹) * formMatrix L v.1 = 1 :=
        inv_mul_formMatrix (hLfin v hv)
      have hXb : ∀ (h : κ) (j : ι), v.1 (∑ i, formMatrix L v.1 j i * X (h, i))
          ≤ Pb v.1 * Real.exp (cf v.1 j * q h) :=
        fun h j ↦ apply_form_point_le_of_isNonarchimedean L hna (hQ0 h) (hPb1 v.1)
          (fun l ↦ hzmem h l v.1) (fun l j' ↦ (hy h l).2.1 v hv j') j
      have hbound := apply_eval_hasseDeriv_le_place_of_isNonarchimedean hna hMA hd hP I
        (hPb1 v.1) (hWmem (Sum.inr ⟨v, hv⟩) v.1) hq hD hdq hdq' hXb (hJc (Sum.inr ⟨v, hv⟩))
      have htv : t v = gain v.1 := by rw [htdef]; simp only [hv, ite_true]
      rw [hprodpow, hiSup v.1, htv, mul_assoc]
      exact hbound
    · have hXle : ∀ p : κ × ι, v.1 (X p) ≤ Pb v.1 := fun p ↦
        apply_point_le_of_isNonarchimedean hna (hPb1 v.1) (fun l ↦ hzmem p.1 l v.1)
          (fun l i ↦ (hy p.1 l).2.2 v hv i) p.2
      have hbound := apply_eval_hasseDeriv_le_of_isNonarchimedean hna hP I
        (hPb1 v.1) hXle
      have htv : t v = 1 := by rw [htdef]; simp only [hv, ite_false]
      rw [hprodpow, hiSup v.1, htv, mul_one]
      exact hbound
  -- the product formula
  have hmain := one_le_of_forall_apply_le (Sinf := (Finset.univ : Finset (InfinitePlace K)))
    (Sfin := Sfin) hne hxc0 β (fun _ ↦ 2 * Dsum) hC1 (s := fun w : InfinitePlace K ↦ gain w.1)
    (t := t) (fun w ↦ Real.exp_nonneg _) (fun w hw ↦ absurd (Finset.mem_univ w) hw)
    (fun v hv ↦ by rw [htdef]; simp only [hv, ite_false]) hinf hfin
  -- take logarithms
  have hgpos : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) < gain v := fun v ↦ by
    rw [hgaindef]; exact Real.exp_pos _
  have htpos : ∀ v ∈ Sfin, (0 : ℝ) < t v := fun v hv ↦ by
    rw [htdef]; simp only [hv, ite_true]; exact hgpos v.1
  have hpos1 : (0 : ℝ) < C ^ Height.totalWeight K := by positivity
  have hpos2 : (0 : ℝ) < Height.mulHeight xc :=
    lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight xc)
  have hpos3 : (0 : ℝ) < ∏ θ, Height.mulHeight₁ (β θ) ^ (2 * Dsum) :=
    Finset.prod_pos fun θ _ ↦
      pow_pos (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) _
  have hpos4 : (0 : ℝ) < (∏ w : InfinitePlace K, gain w.1 ^ w.mult) * ∏ v ∈ Sfin, t v :=
    mul_pos (Finset.prod_pos fun w _ ↦ pow_pos (hgpos w.1) _)
      (Finset.prod_pos fun v hv ↦ htpos v hv)
  have hlog := Real.log_nonneg hmain
  rw [Real.log_mul (by positivity) hpos4.ne', Real.log_mul (by positivity) hpos3.ne',
    Real.log_mul hpos1.ne' hpos2.ne'] at hlog
  -- the four logarithms
  have hL1 : Real.log (C ^ Height.totalWeight K) = (Height.totalWeight K : ℝ) * Real.log C :=
    Real.log_pow _ _
  have hL2 : Real.log (Height.mulHeight xc) = P.logHeight := by
    rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.mulHeight_eq_mulHeight_coeff_box P
      hdeg]
  have hL3 : Real.log (∏ θ, Height.mulHeight₁ (β θ) ^ (2 * Dsum))
      = 2 * (Dsum : ℝ) * ∑ θ, Real.log (Height.mulHeight₁ (β θ)) := by
    rw [Real.log_prod fun θ _ ↦
      (pow_pos (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) _).ne']
    have hterm : ∀ θ, Real.log (Height.mulHeight₁ (β θ) ^ (2 * Dsum))
        = 2 * (Dsum : ℝ) * Real.log (Height.mulHeight₁ (β θ)) := by
      intro θ
      rw [Real.log_pow]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun θ _ ↦ hterm θ, ← Finset.mul_sum]
  have e1 : ∀ v : AbsoluteValue K ℝ, Real.log (gain v)
      = D * mean * (∑ j, cf v j) + (D * Δ + ∑ h, q h) * ∑ j, |cf v j| := by
    intro v
    simp only [hgaindef, Real.log_exp]
    ring
  have hL4 : Real.log ((∏ w : InfinitePlace K, gain w.1 ^ w.mult) * ∏ v ∈ Sfin, t v)
      = D * (mean * approxWeight Sfin cf + Δ * approxAbsWeight Sfin cf)
        + (∑ h, q h) * approxAbsWeight Sfin cf := by
    rw [Real.log_mul (Finset.prod_pos fun w _ ↦ pow_pos (hgpos w.1) _).ne'
        (Finset.prod_pos fun v hv ↦ htpos v hv).ne',
      Real.log_prod fun w _ ↦ (pow_pos (hgpos w.1) _).ne',
      Real.log_prod fun v hv ↦ (htpos v hv).ne']
    have e2 : ∑ w : InfinitePlace K, Real.log (gain w.1 ^ w.mult)
        = D * mean * (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, cf w.1 j)
          + (D * Δ + ∑ h, q h) * ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, |cf w.1 j| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Real.log_pow, e1]
      ring
    have e3 : ∑ v ∈ Sfin, Real.log (t v)
        = D * mean * (∑ v ∈ Sfin, ∑ j, cf v.1 j)
          + (D * Δ + ∑ h, q h) * ∑ v ∈ Sfin, ∑ j, |cf v.1 j| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have htv : t v = gain v.1 := by rw [htdef]; simp only [hv, ite_true]
      rw [htv, e1]
    rw [e2, e3, approxWeight, approxAbsWeight]
    ring
  rw [hL1, hL2, hL3, hL4] at hlog
  linarith



end KeyInequality

end NumberField

end

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/PenultimateMinimum.lean
section




section

open Finset Module

noncomputable section

namespace NumberField.PenultimateMinimum


theorem le_mul_of_le_mul_div_add_one {ε Scard Qlow D q dh Mh K₁ C₅ C₅' L : ℝ}
    (hε : 0 < ε) (hS : 0 < Scard) (hQlow : 0 < Qlow) (hD : 0 < D) (hq : 0 < q)
    (hQq : Qlow ≤ q) (hMh : 0 ≤ Mh) (hC₅ : C₅ ≤ C₅') (hC₅0 : 0 ≤ C₅')
    (hQbig : 8 * Scard * (K₁ + C₅') / ε ≤ Qlow) (hDbig : 8 * Scard * K₁ / ε ≤ D)
    (hlow : ε * q / (4 * Scard) - C₅ ≤ Mh) (hdh : D / q ≤ dh)
    (hL : L ≤ K₁ * (D / Qlow + 1)) :
    L ≤ dh * Mh := by
  have hεne : ε ≠ 0 := hε.ne'
  have hSne : Scard ≠ 0 := hS.ne'
  have hQne : Qlow ≠ 0 := hQlow.ne'
  have hqne : q ≠ 0 := hq.ne'
  have hr0 : (0 : ℝ) ≤ D / Qlow := (div_pos hD hQlow).le
  have hDq0 : (0 : ℝ) ≤ D / q := (div_pos hD hq).le
  have h8S : (0 : ℝ) < 8 * Scard := by linarith
  set G : ℝ := ε / (8 * Scard) with hGdef
  have hG0 : 0 < G := by rw [hGdef]; exact div_pos hε h8S
  have hKQ : K₁ + C₅' ≤ G * Qlow := by
    have h := mul_le_mul_of_nonneg_left hQbig hG0.le
    have he : G * (8 * Scard * (K₁ + C₅') / ε) = K₁ + C₅' := by rw [hGdef]; field_simp
    rwa [he] at h
  have hKD : K₁ ≤ G * D := by
    have h := mul_le_mul_of_nonneg_left hDbig hG0.le
    have he : G * (8 * Scard * K₁ / ε) = K₁ := by rw [hGdef]; field_simp
    rwa [he] at h
  have hprod : (K₁ + C₅') * (D / Qlow) ≤ G * D := by
    have h1 : (K₁ + C₅') * (D / Qlow) ≤ G * Qlow * (D / Qlow) :=
      mul_le_mul_of_nonneg_right hKQ hr0
    have h2 : G * Qlow * (D / Qlow) = G * D := by field_simp
    rwa [h2] at h1
  have heq : D / q * (ε * q / (4 * Scard) - C₅) = 2 * (G * D) - D / q * C₅ := by
    rw [hGdef]; field_simp; ring
  have hCb : D / q * C₅ ≤ C₅' * (D / Qlow) := by
    have h1 : D / q * C₅ ≤ D / q * C₅' := mul_le_mul_of_nonneg_left hC₅ hDq0
    have h2 : D / q ≤ D / Qlow := div_le_div_of_nonneg_left hD.le hQlow hQq
    have h3 : D / q * C₅' ≤ D / Qlow * C₅' := mul_le_mul_of_nonneg_right h2 hC₅0
    calc D / q * C₅ ≤ D / q * C₅' := h1
      _ ≤ D / Qlow * C₅' := h3
      _ = C₅' * (D / Qlow) := by ring
  have hstep2 : D / q * (ε * q / (4 * Scard) - C₅) ≤ D / q * Mh :=
    mul_le_mul_of_nonneg_left hlow hDq0
  have hstep1 : D / q * Mh ≤ dh * Mh := mul_le_mul_of_nonneg_right hdh hMh
  linarith only [hL, hprod, hKD, heq, hCb, hstep2, hstep1]


theorem not_of_key_inequality {tw n₁ m₁ Ca Cb C₂ Hb bl Ls Dsum D Qlow rr lg ε Qsum AW mixed
    Ph : ℝ}
    (htw0 : 0 ≤ tw) (hn₁ : 0 < n₁) (hm₁ : 0 < m₁) (hCb0 : 0 ≤ Cb)
    (hDsum0 : 0 ≤ Dsum) (hD0 : 0 < D) (hε : 0 < ε) (hrr0 : 0 ≤ rr) (hrr : rr * Qlow = D)
    (hCa : Ca = 2 * tw * n₁) (hCble : tw * bl + C₂ + 2 * Hb ≤ Cb)
    (hLsle : Ls ≤ m₁ * lg) (hDsumle : Dsum ≤ m₁ * (rr + 1)) (hPh : Ph ≤ C₂ * Dsum)
    (hQlowCb : 8 * n₁ * Cb / ε ≤ Qlow) (hmix : mixed ≤ -(m₁ * ε / (4 * n₁)))
    (hkey : 0 ≤ 2 * tw * n₁ * Ls + tw * Dsum * bl + Ph + 2 * Dsum * Hb + D * mixed + Qsum * AW)
    (hDlog : Ca * lg + (Cb + Qsum * AW / m₁) < ε / (8 * n₁) * D) :
    False := by
  subst hCa
  have hεne : ε ≠ 0 := hε.ne'
  have hn₁ne : n₁ ≠ 0 := hn₁.ne'
  have hm₁ne : m₁ ≠ 0 := hm₁.ne'
  have h8n : (0 : ℝ) < 8 * n₁ := by linarith
  set G : ℝ := ε / (8 * n₁) with hGdef
  have hG0 : 0 < G := by rw [hGdef]; exact div_pos hε h8n
  have h1 : 2 * tw * n₁ * Ls ≤ 2 * tw * n₁ * (m₁ * lg) :=
    mul_le_mul_of_nonneg_left hLsle (by positivity)
  have h2 : tw * Dsum * bl + Ph + 2 * Dsum * Hb ≤ Dsum * Cb := by
    have hA : Dsum * (tw * bl + C₂ + 2 * Hb) ≤ Dsum * Cb :=
      mul_le_mul_of_nonneg_left hCble hDsum0
    linarith only [hA, hPh]
  have h3 : Dsum * Cb ≤ m₁ * (rr + 1) * Cb := mul_le_mul_of_nonneg_right hDsumle hCb0
  have h4 : D * mixed ≤ D * -(m₁ * ε / (4 * n₁)) := mul_le_mul_of_nonneg_left hmix hD0.le
  have hCbG : Cb ≤ G * Qlow := by
    have h := mul_le_mul_of_nonneg_left hQlowCb hG0.le
    have he : G * (8 * n₁ * Cb / ε) = Cb := by rw [hGdef]; field_simp
    rwa [he] at h
  have h5 : Cb * rr ≤ G * D := by
    have h := mul_le_mul_of_nonneg_right hCbG hrr0
    rwa [show G * Qlow * rr = G * D by rw [← hrr]; ring] at h
  have h6 : m₁ * (Cb * rr) ≤ m₁ * (G * D) := mul_le_mul_of_nonneg_left h5 hm₁.le
  have h7 := mul_lt_mul_of_pos_left hDlog hm₁
  have he7 : m₁ * (2 * tw * n₁ * lg + (Cb + Qsum * AW / m₁))
      = 2 * tw * n₁ * (m₁ * lg) + m₁ * Cb + Qsum * AW := by field_simp; ring
  rw [he7] at h7
  have he8 : m₁ * (G * D) = m₁ * (ε / (8 * n₁) * D) := by rw [hGdef]
  have hmixeq : D * -(m₁ * ε / (4 * n₁)) = -(2 * (m₁ * (G * D))) := by
    rw [hGdef]; field_simp; ring
  rw [hmixeq] at h4
  rw [← he8] at h7
  linarith only [hkey, h1, h2, h3, h4, h6, h7]


theorem two_mul_mul_le_div {ε AW η n : ℝ} (hε : 0 < ε) (hAW : 0 ≤ AW) (hn : 0 ≤ n)
    (hη0 : 0 < η) (hle : η ≤ ε / (8 * (n + 1) ^ 2 * (AW + 1))) :
    2 * n * η * AW ≤ ε / (4 * (n + 1)) := by
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  have hA1 : (0 : ℝ) < AW + 1 := by linarith
  have hn1ne : n + 1 ≠ 0 := hn1.ne'
  have hA1ne : AW + 1 ≠ 0 := hA1.ne'
  have hηAW : (0 : ℝ) ≤ η * AW := mul_nonneg hη0.le hAW
  have hs1 : 2 * n * η * AW ≤ 2 * (n + 1) * (η * AW) := by
    have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) * n ≤ 2 * (n + 1) by linarith) hηAW
    linarith only [h]
  have hs2 : 2 * (n + 1) * (η * AW)
      ≤ 2 * (n + 1) * (ε / (8 * (n + 1) ^ 2 * (AW + 1)) * AW) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hAW) (by linarith)
  have heq : 2 * (n + 1) * (ε / (8 * (n + 1) ^ 2 * (AW + 1)) * AW)
      = ε / (4 * (n + 1)) * (AW / (AW + 1)) := by field_simp; ring
  have h3 : AW / (AW + 1) ≤ 1 := by rw [div_le_one hA1]; linarith
  have h4 : (0 : ℝ) ≤ ε / (4 * (n + 1)) := by positivity
  have h5 : ε / (4 * (n + 1)) * (AW / (AW + 1)) ≤ ε / (4 * (n + 1)) * 1 :=
    mul_le_mul_of_nonneg_left h3 h4
  linarith only [hs1, hs2, heq, h5]


theorem ceil_div_le_mul_ceil_div {σ D a b : ℝ} (hσ0 : 0 < σ) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * σ⁻¹ * a ≤ b) (hDa : 2 * a ≤ σ * D) :
    ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ σ * ((⌈D / a⌉₊ : ℕ) : ℝ) := by
  have hσne : σ ≠ 0 := hσ0.ne'
  have hane : a ≠ 0 := ha.ne'
  have hqsσ : 2 * a ≤ σ * b := by
    have h0 := mul_le_mul_of_nonneg_left hab hσ0.le
    rwa [show σ * (2 * σ⁻¹ * a) = 2 * a by field_simp] at h0
  have hqc2 : (0 : ℝ) < 2 * a := by linarith
  have hdiv : D / b ≤ σ * D / (2 * a) := by
    rw [div_le_div_iff₀ hb hqc2]
    have h := mul_le_mul_of_nonneg_left hqsσ hD.le
    linarith only [h]
  have h1 : ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ D / b + 1 := (Nat.ceil_lt_add_one (div_pos hD hb).le).le
  have h2 : D / a ≤ ((⌈D / a⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h3 : (1 : ℝ) ≤ σ * D / (2 * a) := by rw [le_div_iff₀ hqc2]; linarith
  calc ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ D / b + 1 := h1
    _ ≤ σ * D / (2 * a) + σ * D / (2 * a) := by linarith
    _ = σ * (D / a) := by field_simp; ring
    _ ≤ σ * ((⌈D / a⌉₊ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2 hσ0.le


theorem log_box_eq {ι ρ : Type*} [Fintype ι] [Fintype ρ] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) (hcardρ : Fintype.card ρ = n) {m : ℕ} (d : Fin (m + 1) → ℕ) :
    Real.log ((∏ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1)) ^ 2
        * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
      = 2 * (((n : ℝ) + 1) * ∑ h, Real.log ((d h : ℝ) + 1))
        + (∑ h, (d h : ℝ)) * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)) := by
  have hne : ∀ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1) ≠ 0 := fun p ↦ by positivity
  have hprodne : (∏ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ hne p
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbaseeq : (2 * (Fintype.card ι : ℝ) * (Fintype.card ρ : ℝ))
      = 2 * ((n : ℝ) + 1) * (n : ℝ) := by
    rw [hcard, hcardρ]; push_cast; ring
  have hbasepos : (0 : ℝ) < 2 * ((n : ℝ) + 1) * (n : ℝ) :=
    mul_pos (by linarith) (by linarith)
  rw [hbaseeq, Real.log_mul (pow_ne_zero 2 hprodne) (pow_ne_zero _ hbasepos.ne'), Real.log_pow,
    Real.log_pow, Real.log_prod (fun p _ ↦ hne p), Fintype.sum_prod_type]
  have hinner : ∀ h : Fin (m + 1), ∑ _i : ι, Real.log ((d h : ℝ) + 1)
      = ((n : ℝ) + 1) * Real.log ((d h : ℝ) + 1) := by
    intro h
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun h _ ↦ hinner h, ← Finset.mul_sum]
  push_cast
  ring

end NumberField.PenultimateMinimum

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*}


theorem exists_basis_subset [Finite ι] {V : Submodule K (ι → K)} {s : Set (ι → K)}
    (hs : Submodule.span K s = V) {n : ℕ} (hn : Module.finrank K V = n) :
    ∃ y : Fin n → ι → K, LinearIndependent K y ∧
      Submodule.span K (Set.range y) = V ∧ ∀ l, y l ∈ s := by
  classical
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent K s
  have hfin : t.Finite := hli.finite
  have : Fintype t := hfin.fintype
  have hspanV : Submodule.span K t = V := by rw [hspan, hs]
  have hcard : Fintype.card t = n := by
    rw [← hn, ← hspanV, finrank_span_set_eq_card hli]
    exact (Set.toFinset_card t).symm
  obtain ⟨e⟩ : Nonempty (t ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcard⟩
  refine ⟨fun l ↦ (e.symm l : ι → K), hli.comp e.symm e.symm.injective, ?_, ?_⟩
  · rw [← hspanV]
    congr 1
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      exact (e.symm l).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩
  · intro l
    exact hts (e.symm l).2

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Height.AdmissibleAbsValues K]

omit [DecidableEq ι] in

theorem logHeight_eq_logHeight_of_forall_dotProduct {V : Submodule K (ι → K)} {ζ : ι → K}
    (hζ : ζ ≠ 0) (hV : ∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0) :
    V.logHeight = Height.logHeight ζ := by
  classical
  set A : Matrix Unit ι K := fun _ ↦ ζ with hA
  have hker : LinearMap.ker A.mulVecLin = V := by
    ext x
    rw [LinearMap.mem_ker, hV x]
    constructor
    · intro h
      exact congrFun h ()
    · intro h
      funext u
      exact h
  have hrow : Submodule.span K (Set.range A.row) = Submodule.span K {ζ} := by
    congr 1
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact rfl
    · intro hx
      exact ⟨(), hx.symm ▸ rfl⟩
  have := Matrix.logHeight_ker_mulVecLin (K := K) A
  rw [hker, hrow, Submodule.logHeight_span_singleton hζ] at this
  exact this

end Submodule

namespace NumberField

open MvPolynomial Height exteriorPower PenultimateMinimum

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [LinearOrder ι] [Nonempty ι]











end NumberField

end

end

end

section

open Finset Module

noncomputable section

section

namespace NumberField
end NumberField

open NumberField

open MvPolynomial Height exteriorPower PenultimateMinimum

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [LinearOrder ι] [Nonempty ι]

omit [DecidableEq ι] in
/-- **No chain of levels of rank `n` whose heights grow with the level**, which is the whole of
Bombieri--Gubler's Steps IV and VI. -/
theorem solution {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) (C₅ : ℝ) :
    ∃ (m : ℕ) (σ Qlow : ℝ), 0 < σ ∧
      ∀ Q : Fin (m + 1) → ℝ, (∀ h, 1 < Q h) → (∀ h, Qlow ≤ Real.log (Q h)) →
        (∀ h : Fin m, 2 * σ⁻¹ * Real.log (Q h.castSucc) ≤ Real.log (Q h.succ)) →
        (∀ h, Module.finrank K (approxSpan Sfin L cf (Q h)) = n) →
        (∀ h, ε * Real.log (Q h)
              / (4 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ)) - C₅
            ≤ (approxSpan Sfin L cf (Q h)).logHeight) → False := by
  classical
  set AW : ℝ := approxAbsWeight Sfin cf with hAWdef
  have hAW0 : 0 ≤ AW := approxAbsWeight_nonneg Sfin cf
  -- the matrices of the forms at the places of `S`
  set A : (InfinitePlace K ⊕ ↥Sfin) → Matrix ι ι K :=
    fun a ↦ formMatrix L (sPlace Sfin a) with hAdef
  have hA : ∀ a, IsUnit (A a).det := by
    rintro (w | w)
    · exact isUnit_det_formMatrix (hLinf w)
    · exact isUnit_det_formMatrix (hLfin w w.2)
  -- the parameter `η`, chosen against the weight of the absolute values of the exponents
  set η : ℝ := min 1 (ε / (8 * ((n : ℝ) + 1) ^ 2 * (AW + 1))) with hηdef
  have hη0 : 0 < η := by
    refine lt_min zero_lt_one (div_pos hε ?_)
    positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηW : 2 * (n : ℝ) * η * AW ≤ ε / (4 * ((n : ℝ) + 1)) :=
    two_mul_mul_le_div hε hAW0 (Nat.cast_nonneg n) hη0 (min_le_right _ _)
  -- the number of blocks
  set Scard : ℝ := ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ) with hScard
  set cardS : ℝ := ((Fintype.card (InfinitePlace K ⊕ ↥Sfin) : ℕ) : ℝ) with hcardS
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 * Real.log (2 * ((n : ℝ) + 1) * cardS)
      < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * ((m : ℝ) + 1) := by
    obtain ⟨m, hmm⟩ := exists_nat_gt
      ((4 * Real.log (2 * ((n : ℝ) + 1) * cardS)) / (((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2))
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ hpos] at hmm
    linarith only [hmm, hpos]
  -- the ratio `σ` of consecutive multidegrees
  set σ : ℝ := (η / 4) ^ (2 ^ m) with hσdef
  have hη40 : (0 : ℝ) < η / 4 := by linarith
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 / 2 := by
    have h1 : σ ≤ (η / 4) ^ 1 :=
      pow_le_pow_of_le_one hη40.le (by linarith) Nat.one_le_two_pow
    rw [pow_one] at h1
    linarith
  have hσrpow : σ ^ ((1 / 2 : ℝ) ^ m) = η / 4 := by
    rw [hσdef, ← Real.rpow_natCast (η / 4) (2 ^ m), ← Real.rpow_mul hη40.le]
    have hmul : ((2 ^ m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 := by
      push_cast
      rw [← mul_pow]
      norm_num
    rw [hmul, Real.rpow_one]
  -- Layer 5.2: the auxiliary polynomial
  have hmκ : 4 * Real.log (2 * ((n : ℝ) + 1) * (Fintype.card (InfinitePlace K ⊕ ↥Sfin) : ℕ))
      < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * (Fintype.card (Fin (m + 1)) : ℕ) := by
    rw [Fintype.card_fin]
    push_cast
    exact hm
  obtain ⟨C₂, C₃, D₀, haux⟩ :=
    MvPolynomial.exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero
      (κ := Fin (m + 1)) hn hcard A hA hη0 hmκ
  -- the constants of the final comparison
  set tw : ℝ := (Height.totalWeight K : ℝ) with htwdef
  set B : ℕ := ⌈2 * (n : ℝ) / η + 1⌉₊ with hBdef
  set Hβ : ℝ := ∑ θ, Real.log (Height.mulHeight₁ (refFamily L Sfin B θ)) with hHβdef
  set Ca : ℝ := 2 * tw * ((n : ℝ) + 1) with hCadef
  set Cb : ℝ :=
    max (tw * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)) + max C₂ 0 + 2 * Hβ) 0 with hCbdef
  set K₁ : ℝ := (n : ℝ) * σ⁻¹ * ((m : ℝ) + 1) * (max C₂ 0 + 4 * tw) with hK1def
  set Qlow : ℝ :=
    max 1 (max (8 * ((n : ℝ) + 1) * Cb / ε) (8 * Scard * (K₁ + max C₅ 0) / ε)) with hQlowdef
  refine ⟨m, σ, Qlow, hσ0, ?_⟩
  intro Q hQ1 hQlowh hgrow hrank hhgt
  have hlk : 1 + n = Fintype.card ι := by rw [hcard]; ring
  set q : Fin (m + 1) → ℝ := fun h ↦ Real.log (Q h) with hqdef
  have hq0 : ∀ h, 0 < q h := fun h ↦ Real.log_pos (hQ1 h)
  have hQlow1 : (1 : ℝ) ≤ Qlow := le_max_left _ _
  set Qsum : ℝ := ∑ h, q h with hQsumdef
  have hqQsum : ∀ h, q h ≤ Qsum :=
    fun h ↦ Finset.single_le_sum (fun h' _ ↦ (hq0 h').le) (Finset.mem_univ h)
  -- a basis of each `V(Q h)` inside the domain, and its normal vector
  have hbasis : ∀ h, ∃ yb : Fin n → ι → K, LinearIndependent K yb ∧
      Submodule.span K (Set.range yb) = approxSpan Sfin L cf (Q h) ∧
      ∀ l, yb l ∈ approxDomain Sfin L cf (Q h) :=
    fun h ↦ Submodule.exists_basis_subset rfl (hrank h)
  choose yb hyb_li hyb_span hyb_mem using hbasis
  have hnormal : ∀ h, ∃ ζ : ι → K, ζ ≠ 0 ∧
      ∀ x, x ∈ approxSpan Sfin L cf (Q h) ↔ ζ ⬝ᵥ x = 0 := by
    intro h
    obtain ⟨ζ, hζ0, hζV, -⟩ := Submodule.exists_normal (hyb_li h) (hyb_span h) hlk
    exact ⟨ζ, hζ0, hζV⟩
  choose M hM0 hMV using hnormal
  have hMh : ∀ h, Height.logHeight (M h) = (approxSpan Sfin L cf (Q h)).logHeight :=
    fun h ↦ (Submodule.logHeight_eq_logHeight_of_forall_dotProduct (hM0 h) (hMV h)).symm
  -- the degree parameter `D`
  set D₁ : ℝ := max (max ((D₀ : ℝ) * Qsum) (2 * Qsum / σ)) (8 * Scard * K₁ / ε) with hD1def
  have htw0 : (0 : ℝ) ≤ tw := Nat.cast_nonneg _
  have hCa0 : (0 : ℝ) ≤ Ca := by positivity
  have hεc : (0 : ℝ) < ε / (8 * ((n : ℝ) + 1)) := by positivity
  obtain ⟨D, hDD₁, hD0, hDlog⟩ := Real.exists_le_and_mul_log_add_lt
    (B := Ca) (E := Cb + Qsum * AW / ((m : ℝ) + 1)) (D₁ := D₁) hCa0 hεc
  -- the multidegree
  set d : Fin (m + 1) → ℕ := fun h ↦ ⌈D / q h⌉₊ with hddef
  have hdq : ∀ h, D ≤ (d h : ℝ) * q h := by
    intro h
    have h1 : D / q h ≤ (d h : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ (hq0 h)] at h1
  have hdq' : ∀ h, (d h : ℝ) * q h ≤ D + q h := by
    intro h
    have hqne : q h ≠ 0 := (hq0 h).ne'
    have h1 : (d h : ℝ) < D / q h + 1 := Nat.ceil_lt_add_one (div_pos hD0 (hq0 h)).le
    have h2 : ((d h : ℝ)) * q h ≤ (D / q h + 1) * q h :=
      mul_le_mul_of_nonneg_right h1.le (hq0 h).le
    have h3 : (D / q h + 1) * q h = D + q h := by field_simp
    linarith
  have hdpos : ∀ h, 0 < d h := fun h ↦ Nat.ceil_pos.mpr (div_pos hD0 (hq0 h))
  have hd1 : ∀ h, 1 ≤ d h := hdpos
  have hdD₀ : ∀ h, D₀ ≤ d h := by
    intro h
    have hbig : (D₀ : ℝ) * Qsum ≤ D :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hDD₁
    have h1 : (D₀ : ℝ) ≤ D / q h := by
      rw [le_div_iff₀ (hq0 h)]
      have : (D₀ : ℝ) * q h ≤ (D₀ : ℝ) * Qsum :=
        mul_le_mul_of_nonneg_left (hqQsum h) (Nat.cast_nonneg _)
      linarith
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hratio : ∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc := by
    intro h
    have hDσ : 2 * Qsum / σ ≤ D :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDD₁
    have hA2 : 2 * Qsum ≤ σ * D := by
      rw [div_le_iff₀ hσ0, mul_comm] at hDσ
      linarith
    have h2qc : 2 * q h.castSucc ≤ σ * D := by linarith [hqQsum h.castSucc]
    exact ceil_div_le_mul_ceil_div hσ0 hD0 (hq0 h.castSucc) (hq0 h.succ) (hgrow h) h2qc
  -- Layer 5.2 at this multidegree
  obtain ⟨P, hP0, hPhom, hPh, -, hPvan⟩ := haux d hdD₀
  set Dsum : ℝ := ∑ h, (d h : ℝ) with hDsumdef
  have hQlowpos : (0 : ℝ) < Qlow := lt_of_lt_of_le zero_lt_one hQlow1
  have hdle : ∀ h, (d h : ℝ) ≤ D / Qlow + 1 := by
    intro h
    have h1 : (d h : ℝ) < D / q h + 1 := Nat.ceil_lt_add_one (div_pos hD0 (hq0 h)).le
    have h2 : D / q h ≤ D / Qlow := div_le_div_of_nonneg_left hD0.le hQlowpos (hQlowh h)
    linarith
  have hDsum0 : 0 ≤ Dsum := Finset.sum_nonneg fun h _ ↦ Nat.cast_nonneg _
  have hDsumle : Dsum ≤ ((m : ℝ) + 1) * (D / Qlow + 1) := by
    calc Dsum ≤ ∑ _h : Fin (m + 1), (D / Qlow + 1) := Finset.sum_le_sum fun h _ ↦ hdle h
      _ = ((m : ℝ) + 1) * (D / Qlow + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hK10 : 0 ≤ K₁ := by
    rw [hK1def]
    have : (0 : ℝ) ≤ max C₂ 0 + 4 * tw := by positivity
    positivity
  have hScard0 : (0 : ℝ) < Scard := by
    rw [hScard]
    have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    have hc : 0 < Fintype.card (InfinitePlace K) + Sfin.card := by omega
    exact_mod_cast hc
  have hr0 : (0 : ℝ) ≤ D / Qlow := (div_pos hD0 hQlowpos).le
  have hQne : Qlow ≠ 0 := hQlowpos.ne'
  have hrrQ : D / Qlow * Qlow = D := by field_simp
  have hPle : P.logHeight ≤ max C₂ 0 * Dsum :=
    le_trans hPh (mul_le_mul_of_nonneg_right (le_max_left _ _) hDsum0)
  have hQbig : 8 * Scard * (K₁ + max C₅ 0) / ε ≤ Qlow :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hDbig : 8 * Scard * K₁ / ε ≤ D := le_trans (le_max_right _ _) hDD₁
  -- the height hypothesis of the generalized Roth lemma
  have hheight53 : ∀ h, (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * ((m : ℝ) + 1) * (d 0 : ℝ) * tw)
      ≤ (d h : ℝ) * Height.logHeight (M h) := by
    intro h
    have hlow : ε * q h / (4 * Scard) - C₅ ≤ Height.logHeight (M h) := by
      rw [hMh h]; exact hhgt h
    have hlhs : (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * ((m : ℝ) + 1) * (d 0 : ℝ) * tw)
        ≤ K₁ * (D / Qlow + 1) := by
      have hPle2 : P.logHeight ≤ max C₂ 0 * (((m : ℝ) + 1) * (D / Qlow + 1)) :=
        le_trans hPle (mul_le_mul_of_nonneg_left hDsumle (le_max_right _ _))
      have hd0 : 4 * ((m : ℝ) + 1) * (d 0 : ℝ) * tw
          ≤ 4 * ((m : ℝ) + 1) * (D / Qlow + 1) * tw :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdle 0) (by positivity)) htw0
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hPle2 hd0)
        (show (0 : ℝ) ≤ (n : ℝ) * σ⁻¹ by positivity)
      refine le_trans hmul (le_of_eq ?_)
      rw [hK1def]; ring
    exact le_mul_of_le_mul_div_add_one hε hScard0 hQlowpos hD0 (hq0 h) (hQlowh h)
      (Height.logHeight_nonneg _) (le_max_left C₅ 0) (le_max_right C₅ 0) hQbig hDbig hlow
      (Nat.le_ceil _) hlhs
  -- Layer 5.3: the index of `P` along the forms is small
  have hindex := MvPolynomial.formIndex_le_of_degree_ratio hn hcard hd1 hσ0 hσ1 hratio hP0 hPhom
    (fun h ↦ le_rfl) hM0 hheight53
  rw [hσrpow] at hindex
  have ht0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * η / 2 := by positivity
  have hindex2 : MvPolynomial.formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (((m : ℝ) + 1) * η / 2) := by
    refine le_trans hindex (le_of_eq ?_)
    congr 1
    ring
  -- the bridge: a derivative of small order surviving on `V(Q 0) × ⋯ × V(Q m)`
  have hyspan : ∀ (h : Fin (m + 1)) (x : ι → K), ∑ i, M h i * x i = 0 →
      x ∈ Submodule.span K (Set.range (yb h)) := by
    intro h x hx
    rw [hyb_span h, hMV h]
    exact hx
  obtain ⟨I, hIsum, hIne⟩ :=
    MvPolynomial.exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le
      (fun h ↦ (Nat.cast_nonneg (d h) : (0 : ℝ) ≤ (d h : ℝ))) hM0 hyspan hP0 ht0 hindex2
  -- Layer 5.5: a small point at which a further derivative does not vanish
  have hI2 : ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ)
      ≤ (Fintype.card (Fin (m + 1)) : ℝ) * η / 2 := by
    rw [Fintype.card_fin]
    push_cast
    linarith only [hIsum]
  obtain ⟨z, hz, I', -, hI'sum, hne'⟩ :=
    MvPolynomial.exists_eval_hasseDeriv_ne_zero_of_sum_div_le hPhom yb hη0 I hI2 hIne
  have hzB : ∀ h l, (z h l).natAbs ≤ B := by
    intro h l
    have h1 : ((z h l).natAbs : ℝ) ≤ 2 * (Fintype.card (Fin n) : ℝ) / η + 1 := hz h l
    rw [Fintype.card_fin] at h1
    have h2 : 2 * (n : ℝ) / η + 1 ≤ (B : ℝ) := by rw [hBdef]; exact Nat.le_ceil _
    exact_mod_cast le_trans h1 h2
  -- the vanishing pattern of Layer 5.2, read as a two-sided bound
  have hpat : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (J : Fin (m + 1) × ι →₀ ℕ),
      (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I' P)).coeff J ≠ 0 →
      ∀ j, |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - ((m : ℝ) + 1) / ((n : ℝ) + 1)|
        ≤ 2 * (n : ℝ) * ((m : ℝ) + 1) * η := by
    intro a J hJ j
    by_contra hc
    refine hJ (hPvan a I' J hI'sum ⟨j, ?_⟩)
    have hc' : 2 * (n : ℝ) * ((m : ℝ) + 1) * η
        < |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - ((m : ℝ) + 1) / ((n : ℝ) + 1)| := not_le.mp hc
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgap : 2 * ((m : ℝ) + 1) * η ≤ 2 * (n : ℝ) * ((m : ℝ) + 1) * η := by
      have h3 : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) * η * ((n : ℝ) - 1) :=
        mul_nonneg (by positivity) (by linarith)
      linarith only [h3]
    rw [Fintype.card_fin]
    push_cast
    rcases abs_cases ((∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - ((m : ℝ) + 1) / ((n : ℝ) + 1)) with
      ⟨he, -⟩ | ⟨he, -⟩
    · rw [he] at hc'
      exact Or.inr (by linarith only [hc'])
    · rw [he] at hc'
      exact Or.inl (by linarith only [hc', hgap])
  -- Step VI: the product formula against the local bounds
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hkey := subspace_key_inequality hLinf hLfin hQ1 hyb_mem hzB hdpos hD0.le hdq hdq'
    hP0 hPhom hne' hpat
  have hcastDsum : ((∑ h, d h : ℕ) : ℝ) = Dsum := by rw [hDsumdef]; push_cast; ring
  have hQsumeq : Qsum = ∑ h, Real.log (Q h) := rfl
  rw [hcastDsum, log_box_eq hn hcard (Fintype.card_fin n) d, ← hDsumdef, ← hAWdef, ← htwdef,
    ← hHβdef, ← hQsumeq] at hkey
  -- the final comparison
  have hLsle : ∑ h, Real.log ((d h : ℝ) + 1) ≤ ((m : ℝ) + 1) * Real.log (D + 2) := by
    have hterm : ∀ h : Fin (m + 1), Real.log ((d h : ℝ) + 1) ≤ Real.log (D + 2) := by
      intro h
      refine Real.log_le_log (by positivity) ?_
      have h1 := hdle h
      have h2 : D / Qlow ≤ D := div_le_self hD0.le hQlow1
      linarith
    calc ∑ h, Real.log ((d h : ℝ) + 1) ≤ ∑ _h : Fin (m + 1), Real.log (D + 2) :=
          Finset.sum_le_sum fun h _ ↦ hterm h
      _ = ((m : ℝ) + 1) * Real.log (D + 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hmix : ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
      + 2 * (n : ℝ) * ((m : ℝ) + 1) * η * AW
      ≤ -(((m : ℝ) + 1) * ε / (4 * ((n : ℝ) + 1))) := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hne1 : ((n : ℝ) + 1) ≠ 0 := hn1.ne'
    have h1 : ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
        ≤ ((m : ℝ) + 1) / ((n : ℝ) + 1) * (-ε / 2) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    have h2 : ((m : ℝ) + 1) * (2 * (n : ℝ) * η * AW)
        ≤ ((m : ℝ) + 1) * (ε / (4 * ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hηW (by positivity)
    have h3 : ((m : ℝ) + 1) / ((n : ℝ) + 1) * (-ε / 2)
        = -(2 * (((m : ℝ) + 1) * ε / (4 * ((n : ℝ) + 1)))) := by field_simp; ring
    have h4 : ((m : ℝ) + 1) * (ε / (4 * ((n : ℝ) + 1)))
        = ((m : ℝ) + 1) * ε / (4 * ((n : ℝ) + 1)) := by ring
    linarith only [h1, h2, h3, h4]
  exact not_of_key_inequality (tw := tw) (n₁ := (n : ℝ) + 1) (m₁ := (m : ℝ) + 1) (Ca := Ca)
    (Cb := Cb) (C₂ := max C₂ 0) (Hb := Hβ)
    (bl := Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)))
    (Ls := ∑ h, Real.log ((d h : ℝ) + 1)) (Dsum := Dsum) (D := D) (Qlow := Qlow)
    (rr := D / Qlow) (lg := Real.log (D + 2)) (ε := ε) (Qsum := Qsum) (AW := AW)
    (mixed := ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
      + 2 * (n : ℝ) * ((m : ℝ) + 1) * η * AW)
    (Ph := P.logHeight)
    htw0 (by positivity) (by positivity) (le_max_right _ _) hDsum0 hD0 hε hr0 hrrQ hCadef
    (le_max_left _ _) hLsle hDsumle hPle (le_trans (le_max_left _ _) (le_max_right _ _)) hmix
    (by linarith only [hkey]) hDlog

end

end

end
