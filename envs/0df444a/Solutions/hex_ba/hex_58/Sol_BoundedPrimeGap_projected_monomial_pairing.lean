-- Prove2me | solution 1 for BoundedPrimeGap.projected_monomial_pairing
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:10:08.159745+00:00
-- url     : https://prove2.me/submissions/6dab1638-cbcc-482d-93d9-b293ed3406ae

import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2

open MeasureTheory Set BoundedPrimeGap
open scoped Classical

namespace Trial

private def weight {n : ℕ} (t : Fin n → ℝ) := ∑ i, t i

private theorem weight_cont (n : ℕ) : Continuous (weight (n := n)) := by
  unfold weight
  fun_prop

private theorem closed_region (R : ℝ) (n : ℕ) : IsClosed (simplex R n) := by
  change IsClosed ({t : Fin n → ℝ | ∀ i, 0 ≤ t i} ∩ {t | weight t ≤ R})
  have he : {t : Fin n → ℝ | ∀ i, 0 ≤ t i} = ⋂ i : Fin n, {t : Fin n → ℝ | 0 ≤ t i} := by ext; simp
  rw [he]
  exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_le (weight_cont n) continuous_const)

private theorem compact_region (R : ℝ) (n : ℕ) : IsCompact (simplex R n) := by
  apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => R)).of_isClosed_subset (closed_region R n)
  intro t ht
  exact ⟨ht.1, fun i => le_trans (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)) ht.2⟩

private theorem weight_insert {n : ℕ} (i : Fin (n+1)) (s : ℝ) (y : Fin n → ℝ) :
    weight (i.insertNth (α := fun _ => ℝ) s y) = s + weight y := by
  simp [weight, Fin.sum_univ_succAbove _ i]

private theorem insert_region {n : ℕ} (i : Fin (n+1)) (s : ℝ) (y : Fin n → ℝ) (R : ℝ) :
    i.insertNth (α := fun _ => ℝ) s y ∈ simplex R (n+1) ↔
      y ∈ simplex R n ∧ s ∈ Icc 0 (R - weight y) := by
  change 0 ≤ i.insertNth (α := fun _ => ℝ) s y ∧ weight _ ≤ R ↔
    (0 ≤ y ∧ weight y ≤ R) ∧ 0 ≤ s ∧ s ≤ R - weight y
  rw [Fin.le_insertNth_iff, weight_insert]
  change (0 ≤ s ∧ 0 ≤ y) ∧ s + weight y ≤ R ↔ _
  constructor
  · rintro ⟨⟨hs,hy⟩,hw⟩
    exact ⟨⟨hy,by linarith⟩,hs,by linarith⟩
  · rintro ⟨⟨hy,_⟩,hs,hw⟩
    exact ⟨⟨hs,hy⟩,by linarith⟩


/-
The beta_step and betaIntegral proofs below are adapted from Axiom Math,
PrimeGapsTheory/Variational/Integration/Beta.lean, revision 1faa7b14.
Copyright (c) 2026 Axiom Math. Released under Apache 2.0.
-/
open scoped Nat

/-- For every real `L`, the beta integral satisfies the recurrence
`∫₀ᴸ (L-t)^(b+1) · t^k = ((b+1)/(k+1)) · ∫₀ᴸ (L-t)^b · t^(k+1)`. -/
private lemma beta_step (b k : ℕ) (L : ℝ) : ∫ t in (0 : ℝ)..L, (L - t) ^ (b + 1) * t ^ k =
      ((b + 1 : ℝ) / (k + 1)) * ∫ t in (0 : ℝ)..L, (L - t) ^ b * t ^ (k + 1) := by
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t ↦ (L - t) ^ (b + 1)) (v := fun t ↦ t ^ (k + 1) / (k + 1))
    (u' := fun t ↦ -((b + 1 : ℝ)) * (L - t) ^ b) (v' := fun t ↦ t ^ k)
    (a := 0) (b := L)
    (by intro x _
        have h1 : HasDerivAt (fun t : ℝ ↦ L - t) (-1) x := (hasDerivAt_id x).const_sub L
        have h2 := h1.pow (b + 1)
        simp only [Nat.add_sub_cancel] at h2
        refine h2.congr_deriv ?_
        push_cast; ring)
    (by intro x _
        have h1raw := hasDerivAt_pow (k + 1) x
        simp only [Nat.add_sub_cancel] at h1raw
        have h2 := (h1raw.congr_deriv (by push_cast; ring :
          (↑(k + 1) * x ^ (k + 1 - 1) : ℝ) = (k + 1 : ℝ) * x ^ k)).div_const (k + 1 : ℝ)
        convert h2 using 1
        field_simp)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [key]
  have hint : (∫ x in (0 : ℝ)..L, -((b + 1 : ℝ)) * (L - x) ^ b * (x ^ (k + 1) / (k + 1))) =
      -((b + 1 : ℝ) / (k + 1)) * ∫ t in (0 : ℝ)..L, (L - t) ^ b * t ^ (k + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by field_simp
  rw [hint, sub_self, zero_pow (by simp), zero_pow (by simp)]
  ring

/-- For every real `L`,
`∫₀ᴸ (L - t)^b · t^k = L^(b+k+1) · (b!·k!)/((b+k+1)!)`. -/
private lemma betaIntegral (b k : ℕ) (L : ℝ) : ∫ t in (0 : ℝ)..L, (L - t) ^ b * t ^
  k =
      L ^ (b + k + 1) * ((b ! * k ! : ℝ) / ((b + k + 1)! : ℝ)) := by
  induction b generalizing k with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, Nat.factorial_zero, Nat.cast_one]
    rw [integral_pow, Nat.factorial_succ, zero_pow (by simp)]
    push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  | succ b ih =>
    rw [beta_step, ih (k + 1), show b + (k + 1) + 1 = b + 1 + k + 1 from by ring,
      Nat.factorial_succ k, Nat.factorial_succ b]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((b + 1 + k + 1)! : ℝ) ≠ 0 := by
      exact_mod_cast (b + 1 + k + 1).factorial_ne_zero
    field_simp

private def powers {n : ℕ} (e : Fin n → ℕ) (t : Fin n → ℝ) : ℝ := ∏ j, t j ^ e j

private theorem powers_cont {n : ℕ} (e : Fin n → ℕ) : Continuous (powers e) := by
  unfold powers
  fun_prop

private noncomputable def monomial {n : ℕ} (R : ℝ) (a : ℕ) (e : Fin n → ℕ) :=
  (simplex R n).indicator (fun t => (R-weight t)^a * powers e t)

private theorem mono_int {n : ℕ} (R : ℝ) (a : ℕ) (e : Fin n → ℕ) :
    Integrable (monomial R a e) := by
  apply IntegrableOn.integrable_indicator _ (closed_region R n).measurableSet
  apply ContinuousOn.integrableOn_compact (compact_region R n)
  exact (((continuous_const.sub (weight_cont n)).pow a).mul (powers_cont e)).continuousOn

private theorem insert_pow {n : ℕ} (e : Fin (n+1) → ℕ) (i : Fin (n+1)) (s : ℝ) (y : Fin n → ℝ) :
    powers e (i.insertNth (α := fun _ => ℝ) s y) =
      s^(e i) * powers (fun j => e (i.succAbove j)) y := by
  simp [powers, Fin.prod_univ_succAbove _ i]

private noncomputable def beta (a b : ℕ) : ℝ := (a.factorial * b.factorial : ℝ) / (a+b+1).factorial

private theorem sliceMono {n : ℕ} (R : ℝ) (a : ℕ) (e : Fin (n+1) → ℕ) (i : Fin (n+1))
    (y : Fin n → ℝ) :
    (∫ s, monomial R a e (i.insertNth (α := fun _ => ℝ) s y)) =
      beta a (e i) * monomial R (a+e i+1) (fun j => e (i.succAbove j)) y := by
  classical
  let A := R-weight y
  let v := powers (fun j => e (i.succAbove j)) y
  by_cases h : y ∈ simplex R n
  · have eqn : (fun s => monomial R a e (i.insertNth (α := fun _ => ℝ) s y)) =
        (Icc 0 A).indicator (fun s => ((A-s)^a*s^(e i))*v) := by
      funext s
      simp only [monomial,indicator_apply,insert_region,h,true_and,weight_insert,insert_pow]
      by_cases hs : s ∈ Icc 0 A <;> simp [A,v,hs,← sub_sub,sub_right_comm,mul_assoc] at *
    rw [eqn, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show 0 ≤ A from sub_nonneg.mpr h.2),
      intervalIntegral.integral_mul_const,betaIntegral,monomial,indicator_of_mem h]
    dsimp [beta,A,v]; ring
  · have eqn : (fun s => monomial R a e (i.insertNth (α := fun _ => ℝ) s y)) = 0 := by
      funext s; simp [monomial,insert_region,h]
    rw [eqn, monomial,indicator_of_notMem h,mul_zero]; simp

/-- Split off coordinate zero, apply the beta integral, and recurse on dimension. -/
private theorem dirichlet (n : ℕ) (R : ℝ) (hR : 0 ≤ R) (a : ℕ) (e : Fin n → ℕ) :
    (∫ t, monomial R a e t) =
     R^(n+a+∑ j,e j) * (a.factorial * ∏ j, ((e j).factorial : ℝ)) / (n+a+∑ j,e j).factorial := by
  induction n generalizing a with
  | zero =>
    have hu : simplex R 0 = univ := by ext t; simp [simplex,hR]
    simp [monomial,hu,weight,powers,measureReal_def,volume_pi]
    field_simp
  | succ n ih =>
    let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    let f := monomial R a e
    have hf : Integrable (f ∘ eqv.symm) := (he.integrable_comp_emb eqv.symm.measurableEmbedding).2 (mono_int ..)
    rw [← he.integral_comp' f, Measure.volume_eq_prod, integral_prod_symm]
    · change (∫ y, ∫ s, monomial R a e ((0 : Fin (n+1)).insertNth (α := fun _ => ℝ) s y)) = _
      simp_rw [sliceMono]
      rw [integral_const_mul, ih, Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.succAbove_zero]
      have hdeg : n + (a + e 0 + 1) + ∑ j : Fin n, e j.succ =
          n+1+a+(e 0 + ∑ j : Fin n, e j.succ) := by omega
      rw [hdeg]
      unfold beta
      field_simp
    · rwa [← Measure.volume_eq_prod]

/-- Expand the difference of the two simplex radii before applying Dirichlet integration. -/
private theorem shifted {n : ℕ} (r R : ℝ) (hr : 0 ≤ r) (d : ℕ) (e : Fin n → ℕ) :
    (∫ y in simplex r n, (R-weight y)^d * powers e y) =
      ∑ j ∈ Finset.range (d+1), (d.choose j : ℝ) * (R-r)^(d-j) *
        (r^(n+j+∑ z,e z) * (j.factorial * ∏ z, ((e z).factorial : ℝ)) / (n+j+∑ z,e z).factorial) := by
  let C (j : ℕ) : ℝ := d.choose j * (R-r)^(d-j)
  have expand (y : Fin n → ℝ) :
      (R-weight y)^d*powers e y = ∑ j ∈ Finset.range (d+1), C j*((r-weight y)^j*powers e y) := by
    rw [show R-weight y = (r-weight y)+(R-r) by ring,add_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [C]; ring
  simp_rw [expand]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    have eqn := dirichlet n r hr j e
    rw [monomial,integral_indicator (closed_region _ _).measurableSet] at eqn
    rw [eqn]
  · intro j _
    have hint := mono_int r j e
    rw [monomial, integrable_indicator_iff (closed_region _ _).measurableSet] at hint
    exact hint.const_mul _

private theorem halfSlice {n : ℕ} (R : ℝ) (a : ℕ) (e : Fin (n+1) → ℕ) (i : Fin (n+1))
    (y : Fin n → ℝ) :
    (∫ s in Ici (0:ℝ), monomial R a e (i.insertNth (α := fun _ => ℝ) s y)) =
      beta a (e i) * monomial R (a+e i+1) (fun j => e (i.succAbove j)) y := by
  rw [← sliceMono]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  apply indicator_of_notMem
  intro h
  exact hs ((insert_region i s y R).mp h).2.1

end Trial

theorem solution :
    (∀ (n : ℕ) (R : ℝ), 0 ≤ R → ∀ (a : ℕ) (e : Fin n → ℕ),
      (∫ t in simplex R n, (R-∑ i,t i)^a * ∏ i, t i^(e i)) =
        R^(n+a+∑ i,e i) * (a.factorial * ∏ i, ((e i).factorial : ℝ)) /
          (n+a+∑ i,e i).factorial) ∧
    ∀ (n : ℕ) (r R : ℝ), 0 ≤ r → r ≤ R →
    ∀ (a b : ℕ) (u v : Fin (n+1) → ℕ) (i : Fin (n+1)),
      let mono := fun (d : ℕ) (e : Fin (n+1) → ℕ) =>
        (simplex R (n+1)).indicator (fun t => (R-∑ j,t j)^d * ∏ j, t j^(e j))
      let line := fun (d : ℕ) (e : Fin (n+1) → ℕ) (y : Fin n → ℝ) =>
        ∫ s in Ici (0:ℝ), mono d e (i.insertNth (α := fun _ => ℝ) s y)
      let B := fun (d h : ℕ) => (d.factorial * h.factorial : ℝ) / (d+h+1).factorial
      let D := (a+u i+1)+(b+v i+1)
      let e := fun j : Fin n => u (i.succAbove j) + v (i.succAbove j)
      (∫ y in simplex r n, line a u y * line b v y) =
        (B a (u i) * B b (v i)) *
          ∑ j ∈ Finset.range (D+1), (D.choose j : ℝ) * (R-r)^(D-j) *
            (r^(n+j+∑ z,e z) * (j.factorial * ∏ z, ((e z).factorial : ℝ)) /
              (n+j+∑ z,e z).factorial) := by
  constructor
  · intro n R hR a e
    have h := Trial.dirichlet n R hR a e
    rwa [Trial.monomial,integral_indicator (Trial.closed_region _ _).measurableSet] at h
  intro n r R hr hrR a b u v i
  dsimp only
  let D := (a+u i+1)+(b+v i+1)
  let e := fun j : Fin n => u (i.succAbove j) + v (i.succAbove j)
  change (∫ y in simplex r n, (∫ s in Ici (0:ℝ), Trial.monomial R a u (i.insertNth s y)) *
    (∫ s in Ici (0:ℝ), Trial.monomial R b v (i.insertNth s y))) = _
  simp_rw [Trial.halfSlice]
  rw [← Trial.shifted r R hr D e, ← integral_const_mul]
  apply setIntegral_congr_fun (Trial.closed_region _ _).measurableSet
  intro y hy
  have hyR : y ∈ simplex R n := ⟨hy.1,hy.2.trans hrR⟩
  simp only [Trial.monomial,indicator_of_mem hyR, Trial.beta, Trial.powers,e,D,pow_add,Finset.prod_mul_distrib]
  ring

/-
License for the two adapted beta integral lemmas above.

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
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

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
