-- Prove2me | solution 1 for NullConeOmega.finrank_le_of_eventually_positive_cycle_cuts
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:24:50.081597+00:00
-- url     : https://prove2.me/submissions/64552766-8566-4193-86a6-19ca2529d54d

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

open scoped BigOperators InnerProductSpace ComplexOrder

-- BEGIN SOLUTION HELPERS
/-
Adapted from the Omega Institute, trureturing, PR 34555 by Lexa (AlyciaBHZ),
revision e6525d749a1540aaee35cf5b41cc0dfd92c9bfa9.
Upstream sources: D5/S3/Quantum/Analysis/NullConeGravity/ClosedTraceFinitenessBoundary.lean
and QuantitativeClosedCutBound.lean. The variance, finite-anchor and Hilbert-basis sections
are reproduced under the Apache License 2.0. Changes: standalone imports and namespaces,
plus an explicit target wrapper for Prove2Me.
https://github.com/the-omega-institute/trureturing/pull/34555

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

   Copyright 2026 The Omega Institute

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

noncomputable section
namespace NullConeOmegaPort
namespace ClosedTraceFinitenessBoundary
section CycleVarianceBound

variable {ι : Type*} [DecidableEq ι]

/-- Positive cycle-union area-variance bound (Chandrasekaran, arXiv:2611.34924v1, Eq. D.25):
if weights satisfy `c ≤ w i ≤ 1` (`0 < c`), values inside `I ⊆ s` lie within `Δs` of `s₀`,
values outside `I` lie within `sMax` of `s₀`, and at most a `1/r` fraction of states in `s`
lie outside `I`, then the weighted mean squared deviation is at most `Δs² + sMax² / (r * c)`. -/
theorem cycle_union_area_variance_bound (s I : Finset ι) (hIs : I ⊆ s) (hs : s.Nonempty)
    (w val : ι → ℝ) (c s₀ Δs sMax : ℝ) (r : ℕ)
    (hc : 0 < c) (_hΔs : 0 ≤ Δs) (_hsMax : 0 ≤ sMax) (hr : 0 < r)
    (hw_lo : ∀ i ∈ s, c ≤ w i) (hw_hi : ∀ i ∈ s, w i ≤ 1)
    (hI_dev : ∀ i ∈ I, |val i - s₀| ≤ Δs)
    (hout_dev : ∀ i ∈ s \ I, |val i - s₀| ≤ sMax)
    (hfrac : ((s \ I).card : ℝ) * (r : ℝ) ≤ (s.card : ℝ)) :
    (∑ i ∈ s, w i * (val i - s₀) ^ 2) / (∑ i ∈ s, w i) ≤
      Δs ^ 2 + sMax ^ 2 / ((r : ℝ) * c) := by
  have hsum_lo : (s.card : ℝ) * c ≤ ∑ i ∈ s, w i := by
    calc
      (s.card : ℝ) * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, w i := Finset.sum_le_sum hw_lo
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hW_pos : 0 < ∑ i ∈ s, w i := lt_of_lt_of_le (mul_pos hcard_pos hc) hsum_lo
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsplit :
      ∑ i ∈ s, w i * (val i - s₀) ^ 2 =
        (∑ i ∈ I, w i * (val i - s₀) ^ 2) + (∑ i ∈ s \ I, w i * (val i - s₀) ^ 2) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hIs]
  have hI_bound :
      ∑ i ∈ I, w i * (val i - s₀) ^ 2 ≤ (∑ i ∈ s, w i) * Δs ^ 2 := by
    calc
      ∑ i ∈ I, w i * (val i - s₀) ^ 2
          ≤ ∑ i ∈ I, w i * Δs ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hw_nn : 0 ≤ w i := le_trans hc.le (hw_lo i (hIs hi))
            have hsq : (val i - s₀) ^ 2 ≤ Δs ^ 2 := by
              rw [← sq_abs (val i - s₀)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hI_dev i hi) 2
            exact mul_le_mul_of_nonneg_left hsq hw_nn
      _ = (∑ i ∈ I, w i) * Δs ^ 2 := by rw [Finset.sum_mul]
      _ ≤ (∑ i ∈ s, w i) * Δs ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact Finset.sum_le_sum_of_subset_of_nonneg hIs
              fun i hi _ => le_trans hc.le (hw_lo i hi)
  have hout_bound :
      ∑ i ∈ s \ I, w i * (val i - s₀) ^ 2 ≤ ((s \ I).card : ℝ) * sMax ^ 2 := by
    calc
      ∑ i ∈ s \ I, w i * (val i - s₀) ^ 2
          ≤ ∑ _i ∈ s \ I, sMax ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have his : i ∈ s := (Finset.mem_sdiff.mp hi).1
            have hw_nn : 0 ≤ w i := le_trans hc.le (hw_lo i his)
            have hsq : (val i - s₀) ^ 2 ≤ sMax ^ 2 := by
              rw [← sq_abs (val i - s₀)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hout_dev i hi) 2
            calc
              w i * (val i - s₀) ^ 2 ≤ w i * sMax ^ 2 := mul_le_mul_of_nonneg_left hsq hw_nn
              _ ≤ 1 * sMax ^ 2 := mul_le_mul_of_nonneg_right (hw_hi i his) (sq_nonneg _)
              _ = sMax ^ 2 := one_mul _
      _ = ((s \ I).card : ℝ) * sMax ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsecond :
      ((s \ I).card : ℝ) * sMax ^ 2 / (∑ i ∈ s, w i) ≤ sMax ^ 2 / ((r : ℝ) * c) := by
    rw [div_le_div_iff₀ hW_pos (mul_pos hr_pos hc)]
    calc
      ((s \ I).card : ℝ) * sMax ^ 2 * ((r : ℝ) * c)
          = (((s \ I).card : ℝ) * (r : ℝ)) * (c * sMax ^ 2) := by ring
      _ ≤ (s.card : ℝ) * (c * sMax ^ 2) :=
            mul_le_mul_of_nonneg_right hfrac (mul_nonneg hc.le (sq_nonneg _))
      _ = sMax ^ 2 * ((s.card : ℝ) * c) := by ring
      _ ≤ sMax ^ 2 * (∑ i ∈ s, w i) := mul_le_mul_of_nonneg_left hsum_lo (sq_nonneg _)
  calc
    (∑ i ∈ s, w i * (val i - s₀) ^ 2) / (∑ i ∈ s, w i)
        = (∑ i ∈ I, w i * (val i - s₀) ^ 2) / (∑ i ∈ s, w i) +
            (∑ i ∈ s \ I, w i * (val i - s₀) ^ 2) / (∑ i ∈ s, w i) := by
          rw [hsplit, add_div]
    _ ≤ ((∑ i ∈ s, w i) * Δs ^ 2) / (∑ i ∈ s, w i) +
          (((s \ I).card : ℝ) * sMax ^ 2) / (∑ i ∈ s, w i) :=
          add_le_add (div_le_div_of_nonneg_right hI_bound hW_pos.le)
            (div_le_div_of_nonneg_right hout_bound hW_pos.le)
    _ ≤ Δs ^ 2 + sMax ^ 2 / ((r : ℝ) * c) := by
          have hcancel : (∑ i ∈ s, w i) * Δs ^ 2 / (∑ i ∈ s, w i) = Δs ^ 2 := by
            field_simp [hW_pos.ne']
          rw [hcancel]
          linarith

end CycleVarianceBound
end ClosedTraceFinitenessBoundary

section FiniteAnchor

variable {ι : Type*} [DecidableEq ι]

variable {m : ℕ}

/-- Eventual positivity bounds every band by padding the anchor with in-band indices. -/
theorem finite_and_card_fiber_le_of_eventually_positive
    (band : ι → Fin m) (w : ι → ℝ) (cutoffAmplitude : Finset ι → ℝ)
    (K δ c d D : ℝ) (r : ℕ) (F₀ : Finset ι)
    (hc : 0 < c) (hδ : 0 < δ) (hK : 0 ≤ K) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hr : 2 ≤ r) (hw : ∀ i, w i ∈ Set.Icc c 1)
    (hsmall : K ^ 2 * (d ^ 2 + D ^ 2 / ((r : ℝ) * c)) ≤ δ ^ 2 / 4)
    (hboost : ∀ (F : Finset ι) (j : Fin m), F.Nonempty →
      (F.filter (fun i => band i ≠ j)).card * r ≤ F.card →
      cutoffAmplitude F ≤
        (∑ i ∈ F, w i) *
          (K * Real.sqrt
            ((∑ i ∈ F, w i * (if band i = j then d else D) ^ 2) /
              (∑ i ∈ F, w i)) - δ / 2))
    (hpositive : ∀ F, F₀ ⊆ F → F.Nonempty → 0 < cutoffAmplitude F) :
    Finite ι ∧ ∀ j : Fin m,
      let qj := (F₀.filter (fun i => band i = j)).card
      Nat.card {i // band i = j} ≤ max 1 (qj + (r - 1) * (F₀.card - qj)) - 1 := by
  classical
  have hbad : ∀ (F : Finset ι) (j : Fin m), F₀ ⊆ F → F.Nonempty →
      (F.filter (fun i => band i ≠ j)).card * r ≤ F.card → False := by
    intro F j hsub hne hfrac
    let I := F.filter (fun i => band i = j)
    let val : ι → ℝ := fun i => if band i = j then d else D
    have hdiff : F \ I = F.filter (fun i => band i ≠ j) := by
      ext i
      simp [I]
      tauto
    have hvar := ClosedTraceFinitenessBoundary.cycle_union_area_variance_bound
      F I (Finset.filter_subset _ _) hne w val c 0 d D r hc hd hD (by omega)
      (fun i _ => (hw i).1) (fun i _ => (hw i).2)
      (by intro i hi; have hb := (Finset.mem_filter.mp hi).2; simp [val, hb, abs_of_nonneg hd])
      (by intro i hi; rw [hdiff] at hi; have hb := (Finset.mem_filter.mp hi).2;
          simp [val, hb, abs_of_nonneg hD])
      (by rw [hdiff]; exact_mod_cast hfrac)
    simp only [sub_zero] at hvar
    have hW : 0 < ∑ i ∈ F, w i := Finset.sum_pos (fun i _ => hc.trans_le (hw i).1) hne
    have hv : 0 ≤ (∑ i ∈ F, w i * (val i)^2) / (∑ i ∈ F, w i) :=
      div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hc.le.trans (hw i).1) (sq_nonneg _)) hW.le
    have hsqrt := Real.sq_sqrt hv
    have hsq := mul_le_mul_of_nonneg_left hvar (sq_nonneg K)
    have hlim : K * Real.sqrt ((∑ i ∈ F, w i * (val i)^2) / (∑ i ∈ F, w i)) ≤ δ / 2 := by
      have hnn := mul_nonneg hK (Real.sqrt_nonneg ((∑ i ∈ F, w i * (val i)^2) / (∑ i ∈ F, w i)))
      nlinarith [sq_nonneg (K * Real.sqrt ((∑ i ∈ F, w i * (val i)^2) / (∑ i ∈ F, w i)) - δ / 2)]
    have hb := hboost F j hne hfrac
    change cutoffAmplitude F ≤ _ * (K * Real.sqrt ((∑ i ∈ F, w i * (val i)^2) / _) - δ / 2) at hb
    exact (not_lt_of_ge (hb.trans (mul_nonpos_of_nonneg_of_nonpos hW.le (sub_nonpos.mpr hlim))))
      (hpositive F hsub hne)
  have hcap : ∀ j : Fin m, ∀ G : Finset {i // band i = j},
      G.card < max 1 ((F₀.filter (fun i => band i = j)).card +
        (r - 1) * (F₀.card - (F₀.filter (fun i => band i = j)).card)) := by
    intro j G
    by_contra! hG
    let B := G.map (Function.Embedding.subtype (fun i => band i = j))
    let F := F₀ ∪ B
    let O := F₀.filter (fun i => band i ≠ j)
    have hB : ∀ i ∈ B, band i = j := by
      intro i hi
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi
      exact x.property
    have hBc : B.card = G.card := Finset.card_map _
    have hO : O.card = F₀.card - (F₀.filter (fun i => band i = j)).card := by
      have h := Finset.card_filter_add_card_filter_not (s := F₀) (fun i => band i = j)
      dsimp [O]
      omega
    have hfilter : F.filter (fun i => band i ≠ j) = O := by
      ext i
      simp only [F, O, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hi | hi, hn⟩
        · exact ⟨hi, hn⟩
        · exact (hn (hB i hi)).elim
      · exact fun ⟨hi, hn⟩ => ⟨Or.inl hi, hn⟩
    have hdis : Disjoint O B := Finset.disjoint_left.mpr fun i hi hiB =>
      (Finset.mem_filter.mp hi).2 (hB i hiB)
    have hsub : O ∪ B ⊆ F := Finset.union_subset
      (fun i hi => Finset.mem_union_left _ (Finset.mem_filter.mp hi).1) (Finset.subset_union_right)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, hBc] at hcard
    have hG1 : 1 ≤ G.card := (le_max_left _ _).trans hG
    have hG2 := (le_max_right 1 _).trans hG
    have hfrac : O.card * r ≤ F.card := by
      have hmul : O.card * r = O.card + (r - 1) * O.card := by
        have hre : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hre, Nat.mul_add, Nat.mul_one]
        ac_rfl
      rw [hmul, hO]
      omega
    exact hbad F j Finset.subset_union_left (Finset.card_pos.mp (by omega)) (by rwa [hfilter])
  have hfib : ∀ j : Fin m, Finite {i // band i = j} := by
    intro j
    by_contra hn
    let : Infinite {i // band i = j} := not_finite_iff_infinite.mp hn
    obtain ⟨G, hG⟩ := Infinite.exists_subset_card_eq {i // band i = j}
      (max 1 ((F₀.filter (fun i => band i = j)).card +
        (r - 1) * (F₀.card - (F₀.filter (fun i => band i = j)).card)))
    exact (Nat.lt_irrefl _) (hG ▸ hcap j G)
  let : ∀ j : Fin m, Finite {i // band i = j} := hfib
  refine ⟨Finite.of_equiv _ (Equiv.sigmaFiberEquiv band), ?_⟩
  intro j
  let := Fintype.ofFinite {i // band i = j}
  have h := hcap j (Finset.univ : Finset {i // band i = j})
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  dsimp
  omega

end FiniteAnchor

section HilbertConsumer

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [DecidableEq ι]

/-- Sum the band capacities and identify the finite Hilbert basis cardinal with the dimension. -/
theorem finrank_le_of_eventually_positive_cycle_cuts {m : ℕ}
    (b : HilbertBasis ι ℂ H)
    (band : ι → Fin m) (w : ι → ℝ) (cutoffAmplitude : Finset ι → ℝ)
    (K δ c d D : ℝ) (r : ℕ) (F₀ : Finset ι)
    (hc : 0 < c) (hδ : 0 < δ) (hK : 0 ≤ K) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hr : 2 ≤ r) (hw : ∀ i, w i ∈ Set.Icc c 1)
    (hsmall : K ^ 2 * (d ^ 2 + D ^ 2 / ((r : ℝ) * c)) ≤ δ ^ 2 / 4)
    (hboost : ∀ (F : Finset ι) (j : Fin m), F.Nonempty →
      (F.filter (fun i => band i ≠ j)).card * r ≤ F.card →
      cutoffAmplitude F ≤
        (∑ i ∈ F, w i) *
          (K * Real.sqrt
            ((∑ i ∈ F, w i * (if band i = j then d else D) ^ 2) /
              (∑ i ∈ F, w i)) - δ / 2))
    (hpositive : ∀ F, F₀ ⊆ F → F.Nonempty → 0 < cutoffAmplitude F) :
    FiniteDimensional ℂ H ∧
      (F₀.card = 0 → Module.finrank ℂ H = 0) ∧
      (F₀.card > 0 → Module.finrank ℂ H ≤ F₀.card * (1 + (m - 1) * (r - 1)) - m) := by
  classical
  obtain ⟨hfinite, hcard⟩ := finite_and_card_fiber_le_of_eventually_positive
    band w cutoffAmplitude K δ c d D r F₀ hc hδ hK hd hD hr hw hsmall hboost hpositive
  let : Finite ι := hfinite
  let : Fintype ι := Fintype.ofFinite ι
  have hfd : FiniteDimensional ℂ H := b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  have hfinrank : Module.finrank ℂ H = Fintype.card ι :=
    Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis
  let qj : Fin m → ℕ := fun j => (F₀.filter (fun i => band i = j)).card
  let nj : Fin m → ℕ := fun j => Fintype.card {i // band i = j}
  have hsum : Fintype.card ι = ∑ j, nj j := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv band), Fintype.card_sigma]
  have hsumq : F₀.card = ∑ j, qj j :=
    Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (by simp)
  have hterm : ∀ j, nj j ≤ max 1 (qj j + (r - 1) * (F₀.card - qj j)) - 1 := by
    intro j
    simpa only [Nat.card_eq_fintype_card, qj, nj] using hcard j
  refine ⟨hfd, ?_, ?_⟩
  · intro hzero
    rw [hfinrank, hsum]
    have hq : F₀ = ∅ := Finset.card_eq_zero.mp hzero
    have hn : ∀ j, nj j = 0 := by
      intro j
      have h := hterm j
      simpa [qj, hq] using h
    simp [hn]
  · intro hpos
    have hm : 1 ≤ m := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt (band i).isLt)
    have hqle : ∀ j, qj j ≤ F₀.card := fun j => Finset.card_le_card (Finset.filter_subset _ _)
    have hcap : ∀ j, nj j + 1 ≤ qj j + (r - 1) * (F₀.card - qj j) := by
      intro j
      have ht := hterm j
      have hmul := Nat.mul_le_mul_right (F₀.card - qj j) (show 1 ≤ r - 1 by omega)
      have hpositiveCap : 1 ≤ qj j + (r - 1) * (F₀.card - qj j) := by
        simp only [one_mul] at hmul
        omega
      rw [max_eq_right hpositiveCap] at ht
      omega
    have hcompsum : (∑ j, (F₀.card - qj j)) = (m - 1) * F₀.card := by
      have h : (∑ j : Fin m, (F₀.card - qj j)) + (∑ j, qj j) = m * F₀.card := by
        rw [← Finset.sum_add_distrib]
        calc
          (∑ j : Fin m, (F₀.card - qj j + qj j)) = ∑ _j : Fin m, F₀.card := by
            exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hqle j))
          _ = m * F₀.card := by simp
      rw [← hsumq] at h
      have hmul : m * F₀.card = (m - 1) * F₀.card + F₀.card := by
        calc
          m * F₀.card = ((m - 1) + 1) * F₀.card := by congr 1; omega
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hsumcap := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun j _ => hcap j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hsumq, hcompsum] at hsumcap
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumcap
    rw [← hsum] at hsumcap
    have heq : F₀.card * (1 + (m - 1) * (r - 1)) =
        F₀.card + (r - 1) * ((m - 1) * F₀.card) := by ring
    rw [hfinrank, heq]
    have hfinal : Fintype.card ι + m ≤ F₀.card + (r - 1) * ((m - 1) * F₀.card) := by
      simpa using hsumcap
    omega

end HilbertConsumer
end NullConeOmegaPort
end

theorem solution {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [DecidableEq ι] {m : ℕ}
    (b : HilbertBasis ι ℂ H)
    (band : ι → Fin m) (w : ι → ℝ) (cutoffAmplitude : Finset ι → ℝ)
    (K δ c d D : ℝ) (r : ℕ) (F₀ : Finset ι)
    (hc : 0 < c) (hδ : 0 < δ) (hK : 0 ≤ K) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hr : 2 ≤ r) (hw : ∀ i, w i ∈ Set.Icc c 1)
    (hsmall : K ^ 2 * (d ^ 2 + D ^ 2 / ((r : ℝ) * c)) ≤ δ ^ 2 / 4)
    (hboost : ∀ (F : Finset ι) (j : Fin m), F.Nonempty →
      (F.filter (fun i => band i ≠ j)).card * r ≤ F.card →
      cutoffAmplitude F ≤
        (∑ i ∈ F, w i) *
          (K * Real.sqrt
            ((∑ i ∈ F, w i * (if band i = j then d else D) ^ 2) /
              (∑ i ∈ F, w i)) - δ / 2))
    (hpositive : ∀ F, F₀ ⊆ F → F.Nonempty → 0 < cutoffAmplitude F) :
    FiniteDimensional ℂ H ∧
      (F₀.card = 0 → Module.finrank ℂ H = 0) ∧
      (F₀.card > 0 → Module.finrank ℂ H ≤ F₀.card * (1 + (m - 1) * (r - 1)) - m) := by
  exact NullConeOmegaPort.finrank_le_of_eventually_positive_cycle_cuts b band w cutoffAmplitude K δ c d D r F₀ hc hδ hK hd hD hr hw hsmall hboost hpositive
