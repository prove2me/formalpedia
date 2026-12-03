-- Prove2me | solution 1 for LeanEval.AlgebraicGeometry.Faltings.finite_setOf_place_notMem
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-02T23:12:33.334405+00:00
-- url     : https://prove2.me/submissions/f12cc6fd-e4ac-47b7-85dc-c3895cba5b54

import Mathlib
import Definitions.hex_61.hex_d3.Def_LeanEval_AlgebraicGeometry_Faltings_Places

/- Adapted for Lean 4.33.1 from AxiomMath/Mordell, revision
82a30cb7857f6e3cfdb1be91f5533c0ccb57d493, and the Stacks-Lean
Krull–Akizuki formalization, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Upstream authors retain their copyrights. Both projects are licensed under Apache-2.0.
Changes include combining the dependency chain, adapting version-specific API calls,
and bridging the upstream Place type to the official Prove2Me definitions.
-/
/-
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
section

private theorem transcendental_ne_zero_for_poles {K F : Type*} [Field K] [Field F]
    [Algebra K F] {z : F} (hz : Transcendental K z) : z ≠ 0 := by
  rintro rfl
  exact hz isAlgebraic_zero

section KrullAkizuki

variable (R : Type*) [CommRing R] [IsDomain R]
variable (K : Type*) [Field K] [instAlgRK : Algebra R K] [instFR : IsFractionRing R K]
variable (L : Type*) [Field L] [instAlgKL : Algebra K L] [instFin : Module.Finite K L]
variable [Algebra R L] [instTower : IsScalarTower R K L]

omit [IsDomain R] in

lemma fg_of_isFiniteLength_subring
    {A : Type*} [CommRing A] [Algebra R A]
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (hM : IsFiniteLength R M) (S : Submodule A M) : S.FG := by
  have hN : IsNoetherian R M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).left
  exact Submodule.FG.of_restrictScalars R (hN.noetherian _)

include K instAlgRK instFR instAlgKL instFin instTower in

lemma exists_nonzero_mem_of_ne_bot
    (A : Subring L)
    [Algebra R A] [IsScalarTower R A L]
    (I : Ideal A) (hI : I ≠ ⊥) :
    ∃ x : R, x ≠ 0 ∧ (algebraMap R A x) ∈ I := by
  -- `L/K` is finite, so every element of `L` (in particular elements of `A`) is
  -- algebraic over `K = Frac R`; this is the start of the denominator-clearing
  -- argument that produces the desired `x ∈ R`.
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  -- Step: pick nonzero a in I
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  -- view a in L
  set aL : L := algebraMap (↥A) L a with haL
  have haLne : aL ≠ 0 := by
    rw [haL]
    simpa using (FaithfulSMul.algebraMap_injective (↥A) L).ne ha0
  -- minimal polynomial of aL over K
  have hint : IsIntegral K aL := Algebra.IsIntegral.isIntegral aL
  set p : Polynomial K := minpoly K aL with hp
  have hc0 : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint haLne
  set q : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) p with hq
  -- aeval aL q = 0
  have hpaeval : (Polynomial.aeval aL) p = 0 := minpoly.aeval K aL
  have haevalL : (Polynomial.aeval aL) q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors R) p hpaeval
  -- q.coeff 0 ≠ 0
  obtain ⟨b, hbM, hbspec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  have hqc0 : q.coeff 0 ≠ 0 := by
    intro hcontra
    have hmap0 : (Polynomial.map (algebraMap R K) q).coeff 0 = 0 := by
      rw [Polynomial.coeff_map, hcontra, map_zero]
    have hb0 : algebraMap R K b ≠ 0 := by
      simpa using (FaithfulSMul.algebraMap_injective R K).ne (nonZeroDivisors.ne_zero hbM)
    rw [hbspec, Polynomial.coeff_smul, Algebra.smul_def] at hmap0
    exact (mul_eq_zero.mp hmap0).elim hb0 hc0
  -- aeval a q = 0 in ↥A (pull back from L via injectivity)
  have haevalA : (Polynomial.aeval a) q = 0 := by
    apply (FaithfulSMul.algebraMap_injective (↥A) L)
    rw [map_zero, ← haevalL, haL]
    exact Eq.symm (Polynomial.aeval_algebraMap_apply L a q)
  -- Decompose q = q.divX * X + C (q.coeff 0); apply aeval a.
  refine ⟨q.coeff 0, hqc0, ?_⟩
  have hexpand : (Polynomial.aeval a) (q.divX) * a + (algebraMap R (↥A)) (q.coeff 0) = 0 := by
    have := congrArg (Polynomial.aeval a) (Polynomial.divX_mul_X_add q)
    rwa [haevalA, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
  rw [eq_neg_of_add_eq_zero_right hexpand]
  exact I.neg_mem (I.mul_mem_left _ haI)

open Pointwise in
omit [IsDomain R] in

lemma length_le_of_forall_fg_submodule_le
    {M : Type*} [AddCommGroup M] [Module R M] {B : ℕ∞}
    (h : ∀ N : Submodule R M, N.FG → Module.length R N ≤ B) :
    Module.length R M ≤ B := by
  -- per-chain bound
  have key : ∀ p : LTSeries (Submodule R M), (p.length : ℕ∞) ≤ B := by
    intro p
    have hstep : ∀ i : Fin p.length, p (i.castSucc) < p (i.succ) := fun i => p.step i
    have hw : ∀ i : Fin p.length, ∃ x ∈ p (i.succ), x ∉ p (i.castSucc) :=
      fun i => SetLike.exists_of_lt (hstep i)
    choose w hwmem hwnmem using hw
    set N : Submodule R M := Submodule.span R (Set.range w) with hN
    have hNfg : N.FG := Submodule.fg_span (Set.finite_range w)
    have hwN : ∀ i, w i ∈ N := fun i => Submodule.subset_span ⟨i, rfl⟩
    have hmono : ∀ i : Fin p.length,
        (p (i.castSucc)).comap N.subtype < (p (i.succ)).comap N.subtype := by
      intro i
      refine lt_of_le_of_ne (Submodule.comap_mono (le_of_lt (hstep i))) ?_
      intro heq
      have hin : (⟨w i, hwN i⟩ : N) ∈ (p (i.succ)).comap N.subtype := hwmem i
      rw [← heq] at hin
      exact hwnmem i hin
    let q : LTSeries (Submodule R N) :=
      RelSeries.mk p.length (fun i => (p i).comap N.subtype) hmono
    have hq : q.length = p.length := rfl
    have h1 : (q.length : WithBot ℕ∞) ≤ Order.krullDim (Submodule R N) :=
      Order.LTSeries.length_le_krullDim q
    rw [← Module.coe_length R N] at h1
    have h2 : (q.length : ℕ∞) ≤ Module.length R N := by exact_mod_cast h1
    rw [hq] at h2
    exact h2.trans (h N hNfg)
  -- assemble via krullDim
  have hcoe : (↑(Module.length R M) : WithBot ℕ∞) ≤ (↑B : WithBot ℕ∞) := by
    rw [Module.coe_length R M, Order.krullDim_eq_iSup_length, WithBot.coe_le_coe]
    exact iSup_le key
  exact_mod_cast hcoe

open Pointwise in
omit [IsDomain R] in

lemma length_quot_xtop_le_of_forall_fg {W : Type*} [AddCommGroup W] [Module R W] (x : R)
    (M : Submodule R W) (b : ℕ∞)
    (hb : ∀ N : Submodule R W, N.FG → N ≤ M →
      Module.length R (N ⧸ (x • ⊤ : Submodule R N)) ≤ b) :
    Module.length R (M ⧸ (x • ⊤ : Submodule R M)) ≤ b := by
  classical
  set mk : (M : Type _) →ₗ[R] QuotSMulTop x (M : Type _) :=
    (x • (⊤ : Submodule R (M : Type _))).mkQ with hmk
  refine length_le_of_forall_fg_submodule_le R fun P hP => ?_
  obtain ⟨t, ht⟩ := hP
  choose g hg using fun q : QuotSMulTop x (M : Type _) =>
    (x • (⊤ : Submodule R (M : Type _))).mkQ_surjective q
  set N₀ : Submodule R (M : Type _) :=
    Submodule.span R (g '' (↑t : Set (QuotSMulTop x (M : Type _)))) with hN₀
  have hN₀fg : N₀.FG := Submodule.fg_span (t.finite_toSet.image g)
  have hmapN₀ : Submodule.map mk N₀ = P := by
    rw [hN₀, Submodule.map_span]
    have himg : mk '' (g '' (↑t : Set (QuotSMulTop x (M : Type _))))
        = (↑t : Set (QuotSMulTop x (M : Type _))) := by
      rw [Set.image_image, Set.image_congr fun q _ => hg q, Set.image_id']
    rw [himg, ht]
  -- a surjection `↥N₀ ↠ ↥P` killing `x • ⊤`
  have hmem : ∀ n : N₀, mk (N₀.subtype n) ∈ P := by
    intro n
    rw [← hmapN₀]
    exact Submodule.mem_map_of_mem n.property
  set f : (N₀ : Type _) →ₗ[R] (P : Type _) :=
    LinearMap.codRestrict P (mk.comp N₀.subtype) hmem with hf
  have hfsurj : Function.Surjective f := by
    rintro ⟨p, hp⟩
    rw [← hmapN₀, Submodule.mem_map] at hp
    obtain ⟨a, ha, hap⟩ := hp
    exact ⟨⟨a, ha⟩, Subtype.ext hap⟩
  have hker : (x • ⊤ : Submodule R (N₀ : Type _)) ≤ LinearMap.ker f := by
    intro z hz
    rw [Submodule.mem_smul_pointwise_iff_exists] at hz
    obtain ⟨n, -, rfl⟩ := hz
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [hf, ZeroMemClass.coe_zero, LinearMap.codRestrict_apply, LinearMap.comp_apply,
      map_smul, Submodule.subtype_apply, hmk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  have hfq : Function.Surjective (Submodule.liftQ _ f hker) := by
    intro p
    obtain ⟨n, rfl⟩ := hfsurj p
    exact ⟨Submodule.Quotient.mk n, by rw [Submodule.liftQ_apply]⟩
  -- transport `N₀ ≤ ↥M` to a submodule of `W`
  set N : Submodule R W := Submodule.map M.subtype N₀
  calc Module.length R (P : Type _)
      ≤ Module.length R ((N₀ : Type _) ⧸ (x • ⊤ : Submodule R (N₀ : Type _))) :=
        Module.length_le_of_surjective _ hfq
    _ = Module.length R ((N : Type _) ⧸ (x • ⊤ : Submodule R (N : Type _))) :=
        (QuotSMulTop.congr x
          (Submodule.equivMapOfInjective M.subtype (Submodule.subtype_injective M) N₀)).length_eq
    _ ≤ b := hb N (hN₀fg.map M.subtype) (Submodule.map_subtype_le M N₀)

open Pointwise in
omit [IsDomain R] in

lemma length_quot_xtop_pi (d : ℕ) {x : R} :
    Module.length R ((Fin d → R) ⧸ (x • ⊤ : Submodule R (Fin d → R)))
      = (d : ℕ∞) * Module.length R (R ⧸ Ideal.span {x}) := by
  -- d=0 (0·⊤=0), x=0, x unit all consistent)
  have hpi : (x • ⊤ : Submodule R (Fin d → R))
      = Submodule.pi Set.univ (fun _ => (x • ⊤ : Submodule R R)) := by
    ext v
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Submodule.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨w, rfl⟩ i
      exact ⟨w i, rfl⟩
    · intro h
      choose w hw using h
      exact ⟨w, funext hw⟩
  have hsm : (x • ⊤ : Submodule R R) = Ideal.span {x} := by
    ext y
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, by ring⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by rw [smul_eq_mul, mul_comm]⟩
  rw [hpi, (Submodule.quotientPi (fun _ => (x • ⊤ : Submodule R R))).length_eq,
    Module.length_pi_of_fintype, hsm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

open Pointwise in
omit [IsDomain R] in

lemma length_quot_xtop_le_of_span
    {M : Type*} [AddCommGroup M] [Module R M] (d : ℕ)
    (π : (Fin d → R) →ₗ[R] M) (hπ : Function.Surjective π) {x : R} :
    Module.length R (M ⧸ (x • ⊤ : Submodule R M))
      ≤ (d : ℕ∞) * Module.length R (R ⧸ Ideal.span {x}) := by
  -- d=0, x=0, x unit, rank-drop all consistent with the ≤ direction)
  have hmap : Submodule.map π (x • ⊤ : Submodule R (Fin d → R))
      = (x • ⊤ : Submodule R M) := by
    rw [Submodule.map_pointwise_smul, Submodule.map_top, LinearMap.range_eq_top.mpr hπ]
  have hle : (x • ⊤ : Submodule R (Fin d → R))
      ≤ Submodule.comap π (x • ⊤ : Submodule R M) := by
    rw [← Submodule.map_le_iff_le_comap, hmap]
  set q : ((Fin d → R) ⧸ (x • ⊤ : Submodule R (Fin d → R)))
      →ₗ[R] (M ⧸ (x • ⊤ : Submodule R M)) :=
    Submodule.mapQ _ _ π hle with hq
  have hqsurj : Function.Surjective q := by
    intro y
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨v, rfl⟩ := hπ m
    exact ⟨Submodule.Quotient.mk v, by rw [hq, Submodule.mapQ_apply]⟩
  calc Module.length R (M ⧸ (x • ⊤ : Submodule R M))
      ≤ Module.length R ((Fin d → R) ⧸ (x • ⊤ : Submodule R (Fin d → R))) :=
        Module.length_le_of_surjective q hqsurj
    _ = (d : ℕ∞) * Module.length R (R ⧸ Ideal.span {x}) :=
        length_quot_xtop_pi R d (x := x)

open Pointwise in
omit [IsDomain R] in

lemma length_quot_xtop_span_range_le {W : Type*} [AddCommGroup W] [Module R W] {d : ℕ}
    (w : Fin d → W) (x : R) :
    Module.length R (Submodule.span R (Set.range w)
        ⧸ (x • ⊤ : Submodule R (Submodule.span R (Set.range w))))
      ≤ (d : ℕ∞) * Module.length R (R ⧸ Ideal.span {x}) := by
  have hmem : ∀ c : Fin d → R,
      Fintype.linearCombination R w c ∈ Submodule.span R (Set.range w) := fun c => by
    simp only [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine length_quot_xtop_le_of_span R d
    (LinearMap.codRestrict _ (Fintype.linearCombination R w) hmem) ?_
  rintro ⟨y, hy⟩
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
  obtain ⟨c, rfl⟩ := hy
  refine ⟨fun i => c i, Subtype.ext ?_⟩
  simp only [LinearMap.codRestrict_apply, Fintype.linearCombination_apply]
  rw [Finsupp.sum_fintype]
  intro i
  simp

open Pointwise in
omit [IsDomain R] in

lemma length_quot_xtop_eq_of_quot_finite
    {M : Type*} [AddCommGroup M] [Module R M] (x : R)
    (hinj : Function.Injective (fun m : M => x • m))
    (N : Submodule R M) (hfin : Module.length R (M ⧸ N) ≠ ⊤) :
    Module.length R (M ⧸ (x • ⊤ : Submodule R M))
      = Module.length R (N ⧸ (x • ⊤ : Submodule R N)) := by
  -- hypothesis length(M/N) ≠ ⊤ rules out rank-drop submodules)
  have helper_00pg : ∀ (S T : Submodule R M), S ≤ T →
      Module.length R (M ⧸ S)
        = Module.length R (M ⧸ T) + Module.length R (↥T ⧸ (Submodule.comap T.subtype S)) := by
    intro S T h
    set f : (↥T ⧸ (Submodule.comap T.subtype S)) →ₗ[R] (M ⧸ S) :=
      Submodule.mapQ (Submodule.comap T.subtype S) S T.subtype (le_refl _) with hf
    set g : (M ⧸ S) →ₗ[R] (M ⧸ T) := Submodule.mapQ S T LinearMap.id (by simpa using h) with hg
    rw [Module.length_eq_add_of_exact f g ?inj ?surj ?exact]
    · ring
    case inj =>
      rw [hf, injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      rw [Submodule.mapQ_apply] at ha
      rw [Submodule.Quotient.mk_eq_zero] at ha ⊢
      rw [Submodule.mem_comap]
      simpa using ha
    case surj =>
      rw [hg]
      intro a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact ⟨Submodule.Quotient.mk b, by rw [Submodule.mapQ_apply]; rfl⟩
    case exact =>
      rw [hf, hg]
      intro a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      constructor
      · intro ha
        rw [Submodule.mapQ_apply] at ha
        simp only [LinearMap.id_coe, id_eq] at ha
        rw [Submodule.Quotient.mk_eq_zero] at ha
        refine ⟨Submodule.Quotient.mk ⟨b, ha⟩, ?_⟩
        rw [Submodule.mapQ_apply]
        rfl
      · rintro ⟨c, hc⟩
        obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        rw [Submodule.mapQ_apply] at hc
        rw [Submodule.mapQ_apply]
        simp only [LinearMap.id_coe, id_eq]
        rw [Submodule.Quotient.mk_eq_zero]
        rw [Submodule.Quotient.eq] at hc
        have h1 : (T.subtype d) - b ∈ T := h hc
        have hd : (T.subtype d : M) ∈ T := d.property
        have := T.sub_mem hd h1
        simpa using this
  set xT : Submodule R M := x • (⊤ : Submodule R M) with hxT
  set xN : Submodule R M := x • N with hxN
  have hxNleN : xN ≤ N := Submodule.smul_le_self_of_tower x N
  have hxNlexT : xN ≤ xT := by
    rw [hxN, hxT]; gcongr; exact le_top
  have hrange : xT = LinearMap.range (LinearMap.lsmul R M x) := by
    rw [hxT]; ext m; simp [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_range]
  have hinj' : Function.Injective (LinearMap.lsmul R M x) := hinj
  set e : M ≃ₗ[R] ↥xT :=
    (LinearEquiv.ofInjective (LinearMap.lsmul R M x) hinj').trans
      (LinearEquiv.ofEq _ _ hrange.symm) with he
  have hcoe : ∀ m : M, (e m : M) = x • m := by
    intro m; rw [he]; simp [LinearEquiv.ofInjective_apply]
  have hmap : Submodule.map (e : M →ₗ[R] ↥xT) N
      = Submodule.comap xT.subtype xN := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rw [hcoe, hxN]
      exact Submodule.smul_mem_pointwise_smul _ _ _ hn
    · intro hy
      rw [hxN, Submodule.mem_smul_pointwise_iff_exists] at hy
      obtain ⟨n, hn, hxn⟩ := hy
      exact ⟨n, hn, Subtype.ext (by rw [hcoe]; exact hxn)⟩
  have iso3 : Module.length R (M ⧸ N)
      = Module.length R (↥xT ⧸ (Submodule.comap xT.subtype xN)) :=
    (Submodule.Quotient.equiv N (Submodule.comap xT.subtype xN) e hmap).length_eq
  have hcomapN : Submodule.comap N.subtype xN = (x • ⊤ : Submodule R ↥N) := by
    rw [hxN]; ext n'
    simp only [Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top]
    constructor
    · rintro ⟨m, hm, hxm⟩
      exact ⟨⟨m, hm⟩, trivial, Subtype.ext hxm⟩
    · rintro ⟨t, -, rfl⟩
      exact ⟨(t : M), t.property, rfl⟩
  have eq1 := helper_00pg xN N hxNleN
  have eq2 := helper_00pg xN xT hxNlexT
  rw [iso3] at eq1
  rw [eq1] at eq2
  rw [add_comm (Module.length R (↥xT ⧸ Submodule.comap xT.subtype xN))
        (Module.length R (↥N ⧸ Submodule.comap N.subtype xN))] at eq2
  have hfin' : Module.length R (↥xT ⧸ Submodule.comap xT.subtype xN) ≠ ⊤ := by
    rwa [← iso3]
  have key := WithTop.add_right_cancel hfin' eq2
  rw [hcomapN] at key
  rw [hxT]
  exact key.symm

variable {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

omit [IsDomain R] in

lemma exists_smul_mem_of_mem_span_fraction (F : Submodule R V) {v : V}
    (hv : v ∈ Submodule.span K (F : Set V)) :
    ∃ s ∈ nonZeroDivisors R, s • v ∈ F := by
  induction hv using Submodule.span_induction with
  | mem w hw => exact ⟨1, one_mem _, by simpa using hw⟩
  | zero => exact ⟨1, one_mem _, by simp⟩
  | add w₁ w₂ _ _ h₁ h₂ =>
      obtain ⟨s₁, hs₁, h₁⟩ := h₁
      obtain ⟨s₂, hs₂, h₂⟩ := h₂
      refine ⟨s₁ * s₂, mul_mem hs₁ hs₂, ?_⟩
      have e : (s₁ * s₂) • (w₁ + w₂) = s₂ • (s₁ • w₁) + s₁ • (s₂ • w₂) := by
        rw [smul_add, mul_smul, smul_comm s₁ s₂ w₁, mul_smul]
      rw [e]
      exact F.add_mem (F.smul_mem _ h₁) (F.smul_mem _ h₂)
  | smul c w _ h =>
      obtain ⟨s, hs, hsw⟩ := h
      obtain ⟨t, a, ha⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors R) c
      refine ⟨(t : R) * s, mul_mem t.2 hs, ?_⟩
      have e1 : (t : R) • (c • w) = a • w :=
        calc (t : R) • (c • w) = (algebraMap R K (t : R)) • (c • w) :=
              (algebraMap_smul K _ _).symm
          _ = ((algebraMap R K (t : R)) * c) • w := by rw [smul_smul]
          _ = ((t : R) • c) • w := by rw [Algebra.smul_def]
          _ = (algebraMap R K a) • w := by rw [ha]
          _ = a • w := algebraMap_smul K a w
      have e2 : ((t : R) * s) • (c • w) = a • (s • w) := by
        rw [mul_comm, mul_smul, e1, smul_comm]
      rw [e2]
      exact F.smul_mem _ hsw

open Pointwise in
omit [IsDomain R] in

lemma exists_smul_le_of_le_span_fraction (F N : Submodule R V) (hN : N.FG)
    (hNF : N ≤ (Submodule.span K (F : Set V)).restrictScalars R) :
    ∃ s ∈ nonZeroDivisors R, (s • N : Submodule R V) ≤ F := by
  classical
  obtain ⟨t, ht⟩ := hN
  have key : ∀ u : Finset V, (∀ g ∈ u, g ∈ Submodule.span K (F : Set V)) →
      ∃ s ∈ nonZeroDivisors R, ∀ g ∈ u, s • g ∈ F := by
    intro u
    induction u using Finset.induction with
    | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
    | insert a u ha ih =>
        intro hu
        obtain ⟨s, hs, hsu⟩ := ih fun g hg => hu g (Finset.mem_insert_of_mem hg)
        obtain ⟨s', hs', hsa⟩ :=
          exists_smul_mem_of_mem_span_fraction R K F (hu a (Finset.mem_insert_self a u))
        refine ⟨s * s', mul_mem hs hs', fun g hg => ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hg
        · rw [mul_smul]; exact F.smul_mem _ hsa
        · rw [mul_comm, mul_smul]; exact F.smul_mem _ (hsu g hg)
  obtain ⟨s, hs, hst⟩ := key t fun g hg => hNF (by rw [← ht]; exact Submodule.subset_span hg)
  refine ⟨s, hs, ?_⟩
  rw [← ht, Submodule.smul_span, Submodule.span_le]
  rintro y ⟨g, hg, rfl⟩
  exact hst g hg

private lemma range_val_equiv {W : Type*} {p : W → Prop} {d : ℕ} (e : Fin d ≃ {w // p w}) :
    Set.range (fun j => (e j : W)) = {w | p w} := by
  rw [← Function.comp_def Subtype.val e, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  exact Subtype.range_coe_subtype

open Pointwise in

lemma length_quot_xtop_fg_le
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [FiniteDimensional K V]
    (N : Submodule R V) (hN : N.FG) {x : R} (hx : x ≠ 0) :
    Module.length R (N ⧸ (x • ⊤ : Submodule R N))
      ≤ (Module.finrank K V : ℕ∞) * Module.length R (R ⧸ Ideal.span {x}) := by
  classical
  -- `x • ·` is injective on `↥N`, since `V` is torsion-free over `R`.
  have htf : Module.IsTorsionFree R V := Module.IsTorsionFree.trans (S := R) (R := K) (M := V)
  have htfN : Module.IsTorsionFree R (N : Type _) := Submodule.instIsTorsionFree N
  have hinj : Function.Injective (fun n : N => x • n) := smul_right_injective _ hx
  obtain ⟨t, ht⟩ := hN
  -- A maximal `K`-independent subset `b` of the generators, reindexed by `Fin d`.
  obtain ⟨b, hbt, hbspanK, hbli⟩ := exists_linearIndependent K (↑t : Set V)
  have hbfin : Fintype ↥b := (t.finite_toSet.subset hbt).fintype
  set d : ℕ := Fintype.card ↥b with hd
  have hcard : d ≤ Module.finrank K V := hbli.fintype_card_le_finrank
  obtain ⟨e⟩ := Fintype.truncEquivFin (α := ↥b)
  set v : Fin d → V := fun j => ((e.symm j : ↥b) : V) with hv
  have hrangev : Set.range v = b := range_val_equiv e.symm
  set F : Submodule R V := Submodule.span R (Set.range v) with hF
  have hFleN : F ≤ N := by
    rw [hF, Submodule.span_le, hrangev, ← ht]
    exact fun y hy => Submodule.subset_span (hbt hy)
  -- `N` lies in the `K`-span of `F`, so denominators can be cleared.
  have hNF : N ≤ (Submodule.span K (F : Set V)).restrictScalars R := by
    rw [hF, Submodule.span_span_of_tower R K, hrangev, hbspanK, ← ht, Submodule.span_le]
    exact fun y hy => Submodule.subset_span hy
  obtain ⟨s, hs, hsNF⟩ := exists_smul_le_of_le_span_fraction R K F N ⟨t, ht⟩ hNF
  set F' : Submodule R (N : Type _) := Submodule.comap N.subtype F with hF'
  have hsT : (s • ⊤ : Submodule R (N : Type _)) ≤ F' := by
    intro z hz
    rw [Submodule.mem_smul_pointwise_iff_exists] at hz
    obtain ⟨n, -, rfl⟩ := hz
    exact hsNF (Submodule.smul_mem_pointwise_smul _ _ _ n.property)
  -- `↥N/F'` is a quotient of `↥N/s•⊤`, hence of finite length.
  have hfin : Module.length R ((N : Type _) ⧸ F') ≠ ⊤ := by
    set w : Fin t.card → V := fun j => ((t.equivFin.symm j : ↥t) : V) with hw
    have hrangew : Submodule.span R (Set.range w) = N := by
      rw [hw, range_val_equiv t.equivFin.symm, ← ht]
      rfl
    have hbound := length_quot_xtop_span_range_le R w s
    rw [hrangew] at hbound
    have hsfin : Module.length R (R ⧸ Ideal.span {s}) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr (isFiniteLength_quotient_span_singleton R hs)
    have hNs : Module.length R ((N : Type _) ⧸ (s • ⊤ : Submodule R (N : Type _))) ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.mul_ne_top (ENat.natCast_ne_top _) hsfin) hbound
    exact ne_top_of_le_ne_top hNs
      (Module.length_le_of_surjective (Submodule.factor hsT) (Submodule.factor_surjective hsT))
  calc Module.length R ((N : Type _) ⧸ (x • ⊤ : Submodule R (N : Type _)))
      = Module.length R ((F' : Type _) ⧸ (x • ⊤ : Submodule R (F' : Type _))) :=
        length_quot_xtop_eq_of_quot_finite R x hinj F' hfin
    _ = Module.length R ((F : Type _) ⧸ (x • ⊤ : Submodule R (F : Type _))) :=
        (QuotSMulTop.congr x (Submodule.comapSubtypeEquivOfLe hFleN)).length_eq
    _ ≤ (d : ℕ∞) * Module.length R (R ⧸ Ideal.span {x}) := by
        rw [hF]; exact length_quot_xtop_span_range_le R v x
    _ ≤ (Module.finrank K V : ℕ∞) * Module.length R (R ⧸ Ideal.span {x}) := by gcongr

open Pointwise in

lemma length_quotient_smul_le_finrank_mul
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [FiniteDimensional K V]
    (M : Submodule R V) {x : R} (hx : x ≠ 0) :
    Module.length R (M ⧸ (x • ⊤ : Submodule R M))
      ≤ (Module.finrank K V : ℕ∞) * Module.length R (R ⧸ Ideal.span {x}) :=
  length_quot_xtop_le_of_forall_fg R x M _ fun N hN _ => length_quot_xtop_fg_le R K N hN hx

include K instAlgRK instFR instAlgKL instFin instTower in
open Pointwise in

lemma isFiniteLength_quotient_smul
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1)
    (A : Subring L)
    [Algebra R A] [IsScalarTower R A L]
    {x : R} (hx : x ≠ 0) :
    IsFiniteLength R (A ⧸ (Ideal.span {algebraMap R A x})) := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by rw [hdim]; norm_num)
  rw [← Module.length_ne_top_iff]
  -- As an `R`-submodule of `A`, the ideal `span {algebraMap R A x}` equals `x • ⊤`.
  have hideal : Submodule.restrictScalars R (Ideal.span {algebraMap R A x})
      = (x • ⊤ : Submodule R (↥A)) := by
    ext a
    simp only [Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
      Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, trivial, by rw [Algebra.smul_def, mul_comm]⟩
    · rintro ⟨b, -, rfl⟩
      exact ⟨b, by rw [Algebra.smul_def]⟩
  rw [← (Submodule.Quotient.restrictScalarsEquiv R
      (Ideal.span {algebraMap R A x})).length_eq, hideal]
  -- The `R`-linear injection `ι : ↥A ↪ L` identifies `↥A` with an `R`-submodule of `L`.
  set ι : (↥A) →ₗ[R] L := (IsScalarTower.toAlgHom R (↥A) L).toLinearMap with hι
  have hιinj : Function.Injective ι := FaithfulSMul.algebraMap_injective (↥A) L
  have hlen : Module.length R (↥A ⧸ (x • ⊤ : Submodule R (↥A)))
      ≤ (Module.finrank K L : ℕ∞) * Module.length R (R ⧸ Ideal.span {x}) :=
    (QuotSMulTop.congr x (LinearEquiv.ofInjective ι hιinj)).length_eq.trans_le
      (length_quotient_smul_le_finrank_mul R K (LinearMap.range ι) hx)
  refine ne_top_of_le_ne_top ?_ hlen
  exact WithTop.mul_ne_top (ENat.natCast_ne_top _) (Module.length_ne_top_iff.mpr
    (isFiniteLength_quotient_span_singleton R (mem_nonZeroDivisors_of_ne_zero hx)))

end KrullAkizuki

theorem krull_akizuki
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (L : Type*) [Field L] [Algebra K L] [Module.Finite K L]
    [Algebra R L] [IsScalarTower R K L]
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1)
    (A : Subring L) (hA : (algebraMap R L).range ≤ A) :
    IsNoetherianRing A := by
  -- Endow `A` with its canonical `R`-algebra structure (the map `R → L` lands in `A`).
  let : Algebra R A := ((algebraMap R L).codRestrict A (fun r => hA ⟨r, rfl⟩)).toAlgebra
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  -- A ring is Noetherian iff every ideal is finitely generated.
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact Submodule.fg_bot
  -- Step 3: nonzero `x ∈ R` with `(algebraMap R A x) ∈ I`.
  obtain ⟨x, hx0, hxI⟩ := exists_nonzero_mem_of_ne_bot R K L A I hI
  -- The principal ideal `J = xA ⊆ I`.
  set J : Ideal A := Ideal.span {algebraMap R A x}
  have hJI : J ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hxI
  -- Step 4: `A/J` has finite length over `R` (Stacks 00PF).
  have hlen : IsFiniteLength R (A ⧸ J) := isFiniteLength_quotient_smul R K L hdim A hx0
  -- Work with `I` and `J` as `A`-submodules of `A`.
  let I' : Submodule A A := I
  let J' : Submodule A A := J
  have hJI' : J' ≤ I' := hJI
  -- Step 1/2: the image of `I` in `A/J` is an `A`-submodule of a finite-length
  -- `R`-module, hence finitely generated over `A`.
  have hquot : (Submodule.map J'.mkQ I').FG :=
    fg_of_isFiniteLength_subring R hlen _
  -- Glue: `I ⊓ ker(mkQ) = J` is principal (FG), and the image is FG, so `I` is FG.
  have hJ'fg : J'.FG := by
    change (Ideal.span {algebraMap R A x}).FG
    exact Submodule.fg_span (Set.finite_singleton _)
  have hk : (I' ⊓ LinearMap.ker J'.mkQ).FG := by
    rw [Submodule.ker_mkQ, inf_of_le_right hJI']
    exact hJ'fg
  exact Submodule.fg_of_fg_map_of_fg_inf_ker J'.mkQ hquot hk

end

section

namespace Faltings.FunctionField

open Polynomial

def localRingAtZero {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F] {z : F}
    (hz : Transcendental K z) : Subalgebra K F where
  carrier := {x | ∃ f g : K[X], g.coeff 0 ≠ 0 ∧ x = aeval z f / aeval z g}
  mul_mem' := by
    rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
    refine ⟨f₁ * f₂, g₁ * g₂, ?_, ?_⟩
    · simp [hg₁, hg₂]
    · rw [map_mul, map_mul, div_mul_div_comm]
  add_mem' := by
    have ne : ∀ g : K[X], g.coeff 0 ≠ 0 → aeval z g ≠ 0 := fun g hg h =>
      hz ⟨g, fun h0 => hg (by simp [h0]), h⟩
    rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
    refine ⟨f₁ * g₂ + g₁ * f₂, g₁ * g₂, ?_, ?_⟩
    · simp [hg₁, hg₂]
    · rw [div_add_div _ _ (ne g₁ hg₁) (ne g₂ hg₂)]
      simp
  algebraMap_mem' r := ⟨C r, 1, by simp, by simp⟩

end Faltings.FunctionField

end

section

namespace Faltings.FunctionField

open Polynomial IntermediateField

variable {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F}

private lemma aeval_ne_zero (hz : Transcendental K z) {g : K[X]} (hg : g.coeff 0 ≠ 0) :
    aeval z g ≠ 0 := fun h => hz ⟨g, fun h0 => hg (by simp [h0]), h⟩

private lemma aeval_mem_local_zero (hz : Transcendental K z) (f : K[X]) : aeval z f ∈ localRingAtZero hz :=
  ⟨f, 1, by simp, by simp⟩

private noncomputable def evalHom (hz : Transcendental K z) : K[X] →+* localRingAtZero hz :=
  ((aeval z : K[X] →ₐ[K] F).codRestrict (localRingAtZero hz) (aeval_mem_local_zero hz)).toRingHom

private lemma not_mem_span_X_iff {g : K[X]} : g ∉ Ideal.span {(X : K[X])} ↔ g.coeff 0 ≠ 0 := by
  rw [Ideal.mem_span_singleton, X_dvd_iff]

private lemma isPrime_span_X : (Ideal.span {(X : K[X])}).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr irreducible_X.prime

private lemma isLocalization (hz : Transcendental K z) :
    letI := (evalHom hz).toAlgebra
    haveI := isPrime_span_X (K := K)
    IsLocalization.AtPrime (localRingAtZero hz) (Ideal.span {(X : K[X])}) := by
  let := (evalHom hz).toAlgebra
  have := isPrime_span_X (K := K)
  refine ⟨fun ⟨g, hg⟩ => ?_, fun ⟨x, f, g, hg, hx⟩ => ?_, fun {a b} h => ⟨1, ?_⟩⟩
  · have hg' := aeval_ne_zero hz (not_mem_span_X_iff.mp hg)
    exact isUnit_iff_exists_inv.mpr
      ⟨⟨(aeval z g)⁻¹, 1, g, not_mem_span_X_iff.mp hg, by simp⟩, Subtype.ext (mul_inv_cancel₀ hg')⟩
  · exact ⟨⟨f, ⟨g, not_mem_span_X_iff.mpr hg⟩⟩,
      Subtype.ext (by subst hx; exact div_mul_cancel₀ _ (aeval_ne_zero hz hg))⟩
  · simp [transcendental_iff_injective.mp hz (congrArg Subtype.val h)]

private lemma le_adjoin (hz : Transcendental K z) : localRingAtZero hz ≤ K⟮z⟯.toSubalgebra := by
  rintro _ ⟨f, g, -, rfl⟩
  have h : ∀ p : K[X], aeval z p ∈ K⟮z⟯ := fun p =>
    IntermediateField.algebra_adjoin_le_adjoin K {z} (aeval_mem_adjoin_singleton K z)
  exact (K⟮z⟯).div_mem (h f) (h g)

private lemma isFractionRing_adjoin (hz : Transcendental K z) :
    letI := (Subalgebra.inclusion (le_adjoin hz)).toRingHom.toAlgebra
    IsFractionRing (localRingAtZero hz) K⟮z⟯ := by
  let := (Subalgebra.inclusion (le_adjoin hz)).toRingHom.toAlgebra
  have : FaithfulSMul (localRingAtZero hz) K⟮z⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective _)
  refine IsFractionRing.of_field _ _ fun ⟨w, hw⟩ => ?_
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K w).mp hw
  exact ⟨⟨_, aeval_mem_local_zero hz r⟩, ⟨_, aeval_mem_local_zero hz s⟩, Subtype.ext rfl⟩

private lemma mem_localRingAtZero (hz : Transcendental K z) : z ∈ localRingAtZero hz := by
  simpa using aeval_mem_local_zero hz X

private lemma isDiscreteValuationRing (hz : Transcendental K z) :
    IsDiscreteValuationRing (localRingAtZero hz) := by
  let := (evalHom hz).toAlgebra
  have := isPrime_span_X (K := K)
  have := isLocalization hz
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain K[X]
    (by simp [X_ne_zero] : Ideal.span {(X : K[X])} ≠ ⊥) (localRingAtZero hz)

private lemma isMaximal_span (hz : Transcendental K z) :
    (Ideal.span {(⟨z, mem_localRingAtZero hz⟩ : localRingAtZero hz)}).IsMaximal := by
  let := (evalHom hz).toAlgebra
  have := isPrime_span_X (K := K)
  have := isLocalization hz
  have := isDiscreteValuationRing hz
  have h := IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(X : K[X])})
    (localRingAtZero hz)
  rw [Ideal.map_span, Set.image_singleton,
    show algebraMap K[X] (localRingAtZero hz) X = ⟨z, mem_localRingAtZero hz⟩ from
      Subtype.ext (aeval_X z)] at h
  rw [h]
  exact IsLocalRing.maximalIdeal.isMaximal _

theorem isDiscreteValuationRing_localRingAtZero {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) :
    IsDiscreteValuationRing (localRingAtZero hz) ∧
    (∃ h : z ∈ localRingAtZero hz,
      (Ideal.span {(⟨z, h⟩ : localRingAtZero hz)}).IsMaximal) ∧
    ∃ h : localRingAtZero hz ≤ K⟮z⟯.toSubalgebra,
      letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
      IsFractionRing (localRingAtZero hz) K⟮z⟯ :=
  ⟨isDiscreteValuationRing hz, ⟨mem_localRingAtZero hz, isMaximal_span hz⟩,
    le_adjoin hz, isFractionRing_adjoin hz⟩

end Faltings.FunctionField

end

section

namespace Faltings.FunctionField

abbrev semilocalRing {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F] {z : F}
    (hz : Transcendental K z) : Subalgebra (localRingAtZero hz) F :=
  integralClosure (localRingAtZero hz) F

end Faltings.FunctionField

end

section

namespace Faltings.FunctionField

open IntermediateField

private lemma isAlgebraic_localRingAtZero {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) (a : F) : IsAlgebraic (localRingAtZero hz) a := by
  have := FunctionField.finiteDimensional_of_adjoin_transcendental hz
  obtain ⟨-, -, hle, _⟩ := isDiscreteValuationRing_localRingAtZero hz
  letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower (localRingAtZero hz) K⟮z⟯ F := .of_algebraMap_eq fun _ => rfl
  exact (IsFractionRing.isAlgebraic_iff _ K⟮z⟯ F).mpr (Algebra.IsAlgebraic.isAlgebraic a)

theorem exists_mem_semilocalRing_eq_div {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) (a : F) :
    ∃ s ∈ semilocalRing hz, ∃ r ∈ localRingAtZero hz, r ≠ 0 ∧ a = s / r := by
  obtain ⟨y, hy, hint⟩ := (isAlgebraic_localRingAtZero hz a).exists_integral_multiple
  have hy' : (y : F) ≠ 0 := by simpa using hy
  exact ⟨y • a, hint, y, y.2, hy', (mul_div_cancel_left₀ a hy').symm⟩

end Faltings.FunctionField

end

section

namespace Faltings.FunctionField

open IntermediateField

theorem isNoetherianRing_semilocalRing {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) :
    IsDomain (semilocalRing hz) ∧ IsNoetherianRing (semilocalRing hz) := by
  refine ⟨inferInstance, ?_⟩
  have : FiniteDimensional K⟮z⟯ F := FunctionField.finiteDimensional_of_adjoin_transcendental hz
  obtain ⟨_, -, hle, _⟩ := isDiscreteValuationRing_localRingAtZero hz
  letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (localRingAtZero hz) K⟮z⟯ F := .of_algebraMap_eq' rfl
  exact krull_akizuki (localRingAtZero hz) K⟮z⟯ F
    (IsDiscreteValuationRing.ringKrullDim_eq_one _) (semilocalRing hz).toSubring
    (by rintro _ ⟨r, rfl⟩; exact isIntegral_algebraMap)

end Faltings.FunctionField

end

section

namespace Faltings.FunctionField

private lemma ringKrullDim_eq_one_of_not_isField {R : Type*} [CommRing R] [IsDomain R]
    [Ring.DimensionLEOne R] (h : ¬ IsField R) : ringKrullDim R = 1 := by
  refine le_antisymm (Ring.krullDimLE_iff.mp inferInstance) ?_
  by_contra h1
  have : Ring.KrullDimLE 0 R :=
    Ring.krullDimLE_iff.mpr (by exact_mod_cast Order.le_of_lt_succ (not_le.mp h1))
  exact h Ring.KrullDimLE.isField_of_isDomain

theorem ringKrullDim_semilocalRing {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) :
    ringKrullDim (semilocalRing hz) = 1 := by
  have := (isDiscreteValuationRing_localRingAtZero hz).1
  have : Ring.DimensionLEOne (semilocalRing hz) :=
    Ring.DimensionLEOne.of_isIntegral (R := localRingAtZero hz) _
  have hinj : Function.Injective (algebraMap (localRingAtZero hz) (semilocalRing hz)) :=
    fun _ _ h => Subtype.ext congr($h.1)
  exact ringKrullDim_eq_one_of_not_isField fun h =>
    IsDiscreteValuationRing.not_isField _ (isField_of_isIntegral_of_isField hinj h)

end Faltings.FunctionField

end

section

namespace Faltings.FunctionField

theorem isFractionRing_semilocalRing {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) :
    IsFractionRing (semilocalRing hz) F ∧ IsIntegrallyClosed (semilocalRing hz) := by
  have : IsFractionRing (semilocalRing hz) F := .of_field _ _ fun a => by
    obtain ⟨s, hs, r, hr, -, rfl⟩ := exists_mem_semilocalRing_eq_div hz a
    exact ⟨⟨s, hs⟩, ⟨r, (semilocalRing hz).algebraMap_mem ⟨r, hr⟩⟩, rfl⟩
  exact ⟨this, (isIntegrallyClosed_iff_isIntegrallyClosedIn F).mpr inferInstance⟩

end Faltings.FunctionField

end

section

namespace Faltings.FunctionField

theorem exists_mem_of_isMaximal_semilocalRing {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) (M : Ideal (semilocalRing hz)) [M.IsMaximal] :
    ∃ h : z ∈ semilocalRing hz, (⟨z, h⟩ : semilocalRing hz) ∈ M := by
  obtain ⟨_, ⟨hzR, hmax⟩, -⟩ := isDiscreteValuationRing_localRingAtZero hz
  refine ⟨(algebraMap (localRingAtZero hz) (semilocalRing hz) ⟨z, hzR⟩).2, ?_⟩
  show algebraMap (localRingAtZero hz) (semilocalRing hz) ⟨z, hzR⟩ ∈ M
  -- `M ∩ R_z` is maximal since `S_z` is integral over `R_z`, so it is the maximal ideal `z R_z`
  rw [← Ideal.mem_comap,
    IsLocalRing.eq_maximalIdeal (show (M.comap (algebraMap (localRingAtZero hz)
      (semilocalRing hz))).IsMaximal from Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M),
    ← IsLocalRing.eq_maximalIdeal hmax]
  exact Ideal.subset_span rfl

end Faltings.FunctionField

end

section

namespace Faltings.FunctionField

theorem dimensionLEOne_semilocalRing {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) :
    Ring.DimensionLEOne (semilocalRing hz) :=
  have := (isDiscreteValuationRing_localRingAtZero hz).1
  Ring.DimensionLEOne.of_isIntegral (R := localRingAtZero hz) _

end Faltings.FunctionField

end

section

namespace Faltings.FunctionField

private lemma finite_maximalSpectrum_of_mem_all {R : Type*} [CommRing R] [IsNoetherianRing R]
    [Ring.DimensionLEOne R] {x : R} (hx : x ≠ 0) (hmem : ∀ M : Ideal R, M.IsMaximal → x ∈ M) :
    Finite (MaximalSpectrum R) := by
  have : Finite (Ideal.span {x}).minimalPrimes :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing R _).to_subtype
  refine Finite.of_injective (fun M => (⟨M.asIdeal, ?_⟩ : (Ideal.span {x}).minimalPrimes))
    fun M N h => MaximalSpectrum.ext congr($h.1)
  have hxM := (Ideal.span_singleton_le_iff_mem _).2 (hmem _ M.isMaximal)
  refine ⟨⟨M.isMaximal.isPrime, hxM⟩, fun P ⟨hP, hxP⟩ hPM => ?_⟩
  have hP0 : P ≠ ⊥ := fun hb => hx (by simpa [hb] using hxP (Ideal.mem_span_singleton_self x))
  exact ((hP.isMaximal hP0).eq_of_le M.isMaximal.ne_top hPM).ge

theorem finite_maximalSpectrum_semilocalRing {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) :
    Finite (MaximalSpectrum (semilocalRing hz)) := by
  have := (isNoetherianRing_semilocalRing hz).2
  have := dimensionLEOne_semilocalRing hz
  obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal (semilocalRing hz)
  obtain ⟨hzS, -⟩ := exists_mem_of_isMaximal_semilocalRing hz M₀
  exact finite_maximalSpectrum_of_mem_all (x := ⟨z, hzS⟩) (fun h => (transcendental_ne_zero_for_poles hz) congr($h.1))
    fun M _ => (exists_mem_of_isMaximal_semilocalRing hz M).2

end Faltings.FunctionField

end

section

namespace Faltings.FunctionField

private lemma isDedekindDomain_semilocalRing {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) : IsDedekindDomain (semilocalRing hz) := by
  have := (isNoetherianRing_semilocalRing hz).2
  have := (isFractionRing_semilocalRing hz).2
  have : Ring.KrullDimLE 1 (semilocalRing hz) :=
    Ring.krullDimLE_iff.mpr (ringKrullDim_semilocalRing hz).le
  have : Ring.DimensionLEOne (semilocalRing hz) :=
    ⟨fun hp hpr => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp this _ hp hpr⟩
  exact { }

private lemma ne_bot_of_isMaximal_semilocalRing {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) (𝔫 : Ideal (semilocalRing hz)) [𝔫.IsMaximal] :
    𝔫 ≠ ⊥ := by
  obtain ⟨_, hzn⟩ := exists_mem_of_isMaximal_semilocalRing hz 𝔫
  rintro rfl
  exact (transcendental_ne_zero_for_poles hz) congr($((Ideal.mem_bot).mp hzn).1)

theorem isDiscreteValuationRing_localization_semilocalRing {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) (𝔫 : Ideal (semilocalRing hz)) [𝔫.IsMaximal]
    (Sₙ : Type*) [CommRing Sₙ] [IsDomain Sₙ] [Algebra (semilocalRing hz) Sₙ]
    [IsLocalization.AtPrime Sₙ 𝔫] [Algebra Sₙ F] [IsScalarTower (semilocalRing hz) Sₙ F] :
    IsDiscreteValuationRing Sₙ ∧ IsFractionRing Sₙ F :=
  have := isDedekindDomain_semilocalRing hz
  have := (isFractionRing_semilocalRing hz).1
  ⟨IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _
      (ne_bot_of_isMaximal_semilocalRing hz 𝔫) Sₙ,
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization 𝔫.primeCompl Sₙ F⟩

end Faltings.FunctionField

end

namespace Faltings

section

@[ext]
structure Place (K F : Type*) [CommSemiring K] [Field F] [Algebra K F]
    extends Subalgebra K F, ValuationSubring F where
  
  ne_top : toSubalgebra ≠ ⊤

end

end Faltings

namespace Faltings

section

abbrev Place.maximalIdeal {K F : Type*} [CommSemiring K] [Field F] [Algebra K F]
    (v : Place K F) : NonUnitalSubring F :=
  v.toValuationSubring.nonunits

end

end Faltings

section

namespace Faltings

theorem Place.algebraicClosure_le {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    (v : Place K F) : (algebraicClosure K F).toSubalgebra ≤ v.toSubalgebra := by
  intro z hz
  obtain ⟨p, hp, hpz⟩ := (mem_algebraicClosure_iff.mp hz).isIntegral
  let f : K →+* v.toValuationSubring :=
    (algebraMap K F).codRestrict v.toValuationSubring.toSubring v.toSubalgebra.algebraMap_mem
  obtain ⟨y, rfl⟩ := (inferInstance : IsIntegrallyClosedIn v.toValuationSubring F).isIntegral_iff.mp
    ⟨p.map f, hp.map f, by rwa [Polynomial.eval₂_map]⟩
  exact y.2

end Faltings

end

section

attribute [-instance] NormedAlgebra.toAlgebra

namespace Faltings.FunctionField

open Polynomial

private lemma mem_nonunits_iff_inv_not_mem {F : Type*} [Field F] (A : ValuationSubring F)
    {x : F} (hx : x ≠ 0) : x ∈ A.nonunits ↔ x⁻¹ ∉ A := by
  rw [ValuationSubring.mem_nonunits_iff, ← A.valuation_le_one_iff, not_le,
    Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]

private lemma mem_of_mem_nonunits {F : Type*} [Field F] (A : ValuationSubring F) {x : F}
    (hx : x ∈ A.nonunits) : x ∈ A := by
  rw [ValuationSubring.mem_nonunits_iff] at hx
  exact (A.valuation_le_one_iff x).mp hx.le

private lemma mul_mem_nonunits {F : Type*} [Field F] (A : ValuationSubring F) {x y : F}
    (hx : x ∈ A) (hy : y ∈ A.nonunits) : x * y ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((A.valuation_le_one_iff x).mpr hx)) hy

private lemma inv_mem_of_not_mem_nonunits {F : Type*} [Field F] (A : ValuationSubring F)
    {x : F} (hx : x ∈ A) (hxn : x ∉ A.nonunits) : x⁻¹ ∈ A := by
  have hx0 : x ≠ 0 := fun h => hxn (h ▸ zero_mem A.nonunits)
  by_contra h
  exact hxn ((mem_nonunits_iff_inv_not_mem A hx0).mpr h)

private lemma div_mem_of_not_mem_nonunits {F : Type*} [Field F] (A : ValuationSubring F)
    {a b : F} (ha : a ∈ A) (hb : b ∈ A) (hbn : b ∉ A.nonunits) : a / b ∈ A := by
  rw [div_eq_mul_inv]
  exact mul_mem ha (inv_mem_of_not_mem_nonunits A hb hbn)

private lemma div_mem_nonunits {F : Type*} [Field F] (A : ValuationSubring F)
    {a b : F} (ha : a ∈ A.nonunits) (hb : b ∈ A) (hbn : b ∉ A.nonunits) : a / b ∈ A.nonunits := by
  rw [div_eq_mul_inv, mul_comm]
  exact mul_mem_nonunits A (inv_mem_of_not_mem_nonunits A hb hbn) ha

section

variable {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z)

private noncomputable def locSub (𝔫 : Ideal (semilocalRing hz)) [𝔫.IsPrime] :
    Subalgebra (semilocalRing hz) F :=
  haveI := (isFractionRing_semilocalRing hz).1
  Localization.subalgebra.ofField F 𝔫.primeCompl 𝔫.primeCompl_le_nonZeroDivisors

private lemma mem_locSub (𝔫 : Ideal (semilocalRing hz)) [𝔫.IsPrime] (x : F) :
    x ∈ locSub hz 𝔫 ↔ ∃ a b : semilocalRing hz, b ∉ 𝔫 ∧ x = (a : F) / (b : F) := by
  show (∃ (a s : semilocalRing hz) (_ : s ∈ 𝔫.primeCompl), x = _ * _⁻¹) ↔ _
  simp only [Ideal.mem_primeCompl_iff, div_eq_mul_inv, exists_prop]
  rfl

private lemma mem_or_inv_mem_locSub (𝔫 : Ideal (semilocalRing hz)) [𝔫.IsMaximal] (x : F) :
    x ∈ locSub hz 𝔫 ∨ x⁻¹ ∈ locSub hz 𝔫 := by
  haveI := (isFractionRing_semilocalRing hz).1
  haveI : IsLocalization.AtPrime (locSub hz 𝔫) 𝔫 := by
    unfold locSub; infer_instance
  have := isDiscreteValuationRing_localization_semilocalRing hz 𝔫 (locSub hz 𝔫)
  haveI := this.1
  haveI := this.2
  rcases (ValuationRing.iff_isInteger_or_isInteger (locSub hz 𝔫) F).mp inferInstance x with
    ⟨⟨y, hy⟩, h⟩ | ⟨⟨y, hy⟩, h⟩
  · left; rw [← h]; exact hy
  · right; rw [← h]; exact hy

private lemma inv_not_mem_locSub (𝔫 : Ideal (semilocalRing hz)) [𝔫.IsPrime]
    {s : semilocalRing hz} (hs : s ∈ 𝔫) (hs0 : (s : F) ≠ 0) : (s : F)⁻¹ ∉ locSub hz 𝔫 := by
  rw [mem_locSub]
  rintro ⟨a, b, hb, h⟩
  have hb0 : (b : F) ≠ 0 := fun h0 => hb (by
    rw [show b = 0 from Subtype.ext h0]; exact 𝔫.zero_mem)
  apply hb
  rw [show b = a * s from Subtype.ext (by
    rw [eq_div_iff hb0] at h
    simp only [MulMemClass.coe_mul]
    field_simp at h ⊢
    linear_combination h)]
  exact 𝔫.mul_mem_left a hs

private noncomputable def placeOf (𝔫 : MaximalSpectrum (semilocalRing hz)) : Place K F :=
  haveI := 𝔫.isMaximal
  { (locSub hz 𝔫.asIdeal).toSubring with
    algebraMap_mem' := fun k => (locSub hz 𝔫.asIdeal).algebraMap_mem
      ⟨_, (semilocalRing hz).algebraMap_mem ⟨_, (localRingAtZero hz).algebraMap_mem k⟩⟩
    mem_or_inv_mem' := mem_or_inv_mem_locSub hz 𝔫.asIdeal
    ne_top := fun h => by
      obtain ⟨hzS, hzn⟩ := exists_mem_of_isMaximal_semilocalRing hz 𝔫.asIdeal
      refine inv_not_mem_locSub hz 𝔫.asIdeal hzn (transcendental_ne_zero_for_poles hz) ?_
      have : z⁻¹ ∈ (⊤ : Subalgebra K F) := Algebra.mem_top
      rw [← h] at this
      exact this }

private lemma mem_placeOf_iff (𝔫 : MaximalSpectrum (semilocalRing hz)) (x : F) :
    x ∈ (placeOf hz 𝔫).toValuationSubring ↔ x ∈ locSub hz 𝔫.asIdeal :=
  Iff.rfl

private lemma mem_maximalIdeal_placeOf_iff (𝔫 : MaximalSpectrum (semilocalRing hz))
    (s : semilocalRing hz) : (s : F) ∈ (placeOf hz 𝔫).maximalIdeal ↔ s ∈ 𝔫.asIdeal := by
  haveI := 𝔫.isMaximal
  by_cases hs0 : (s : F) = 0
  · rw [show s = 0 from Subtype.ext hs0]
    simp only [ZeroMemClass.coe_zero, zero_mem, Submodule.zero_mem]
  rw [Place.maximalIdeal, mem_nonunits_iff_inv_not_mem _ hs0, mem_placeOf_iff]
  refine ⟨fun h => ?_, fun h => inv_not_mem_locSub hz 𝔫.asIdeal h hs0⟩
  by_contra hs
  exact h ((mem_locSub hz _ _).mpr ⟨1, s, hs, by simp⟩)

private lemma z_mem_maximalIdeal_placeOf (𝔫 : MaximalSpectrum (semilocalRing hz)) :
    z ∈ (placeOf hz 𝔫).maximalIdeal := by
  haveI := 𝔫.isMaximal
  obtain ⟨hzS, hzn⟩ := exists_mem_of_isMaximal_semilocalRing hz 𝔫.asIdeal
  exact (mem_maximalIdeal_placeOf_iff hz 𝔫 ⟨z, hzS⟩).mpr hzn

private lemma placeOf_injective : Function.Injective (placeOf hz) := by
  intro 𝔫 𝔫' h
  ext s
  rw [← mem_maximalIdeal_placeOf_iff, h, mem_maximalIdeal_placeOf_iff]

private lemma aeval_mem (v : Place K F) (hzv : z ∈ v.toValuationSubring) (p : K[X]) :
    aeval z p ∈ v.toValuationSubring := by
  rw [← Polynomial.aeval_subalgebra_coe p v.toSubalgebra ⟨z, hzv⟩]
  exact (aeval (⟨z, hzv⟩ : v.toSubalgebra) p).2

private lemma aeval_not_mem_nonunits (v : Place K F) (hv : z ∈ v.maximalIdeal) {g : K[X]}
    (hg : g.coeff 0 ≠ 0) : aeval z g ∉ v.toValuationSubring.nonunits := by
  obtain ⟨h, hh⟩ := X_dvd_sub_C (p := g)
  have heq : aeval z g = algebraMap K F (g.coeff 0) + z * aeval z h := by
    rw [sub_eq_iff_eq_add] at hh
    rw [hh]
    simp [add_comm]
  have hc : algebraMap K F (g.coeff 0) ∉ v.toValuationSubring.nonunits := fun hn => by
    rw [mem_nonunits_iff_inv_not_mem _ (by simpa using hg)] at hn
    exact hn (by rw [← map_inv₀]; exact v.algebraMap_mem _)
  have hm : z * aeval z h ∈ v.toValuationSubring.nonunits := by
    rw [mul_comm]
    exact mul_mem_nonunits _ (aeval_mem v (mem_of_mem_nonunits _ hv) h) hv
  rw [ValuationSubring.mem_nonunits_iff] at hc hm ⊢
  rw [heq, Valuation.map_add_eq_of_lt_left _ (hm.trans_le (not_lt.mp hc))]
  exact hc

private lemma mem_of_mem_localRingAtZero (v : Place K F) (hv : z ∈ v.maximalIdeal) {x : F}
    (hx : x ∈ localRingAtZero hz) : x ∈ v.toValuationSubring := by
  obtain ⟨f, g, hg, rfl⟩ := hx
  exact div_mem_of_not_mem_nonunits _ (aeval_mem v (mem_of_mem_nonunits _ hv) f)
    (aeval_mem v (mem_of_mem_nonunits _ hv) g) (aeval_not_mem_nonunits v hv hg)

private lemma mem_of_mem_semilocalRing (v : Place K F) (hv : z ∈ v.maximalIdeal) {x : F}
    (hx : x ∈ semilocalRing hz) : x ∈ v.toValuationSubring := by
  letI : Algebra (localRingAtZero hz) v.toValuationSubring :=
    ((algebraMap (localRingAtZero hz) F).codRestrict _
      (fun y => mem_of_mem_localRingAtZero hz v hv y.2)).toAlgebra
  haveI : IsScalarTower (localRingAtZero hz) v.toValuationSubring F :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsIntegrallyClosedIn v.toValuationSubring F := inferInstance
  obtain ⟨y, hy⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := v.toValuationSubring)).mp
    (IsIntegral.tower_top (A := v.toValuationSubring) hx)
  exact hy ▸ y.2

private noncomputable def idealOf (v : Place K F) (hv : z ∈ v.maximalIdeal) :
    Ideal (semilocalRing hz) :=
  (IsLocalRing.maximalIdeal v.toValuationSubring).comap
    ((algebraMap (semilocalRing hz) F).codRestrict _
      (fun y => mem_of_mem_semilocalRing hz v hv y.2))

private lemma mem_idealOf (v : Place K F) (hv : z ∈ v.maximalIdeal) (s : semilocalRing hz) :
    s ∈ idealOf hz v hv ↔ (s : F) ∈ v.maximalIdeal := by
  rw [idealOf, Ideal.mem_comap, Place.maximalIdeal,
    ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩

private lemma idealOf_isMaximal (v : Place K F) (hv : z ∈ v.maximalIdeal) :
    (idealOf hz v hv).IsMaximal := by
  have hzS : z ∈ semilocalRing hz := (semilocalRing hz).algebraMap_mem
    ⟨z, (isDiscreteValuationRing_localRingAtZero hz).2.1.1⟩
  haveI := dimensionLEOne_semilocalRing hz
  refine Ideal.IsPrime.isMaximal (by unfold idealOf; infer_instance) fun h => (transcendental_ne_zero_for_poles hz) ?_
  have h1 := (mem_idealOf hz v hv ⟨z, hzS⟩).mpr hv
  rw [h, Ideal.mem_bot] at h1
  exact congr($h1.1)

private lemma placeOf_idealOf (v : Place K F) (hv : z ∈ v.maximalIdeal) :
    placeOf hz ⟨idealOf hz v hv, idealOf_isMaximal hz v hv⟩ = v := by
  set 𝔫 : MaximalSpectrum (semilocalRing hz) := ⟨idealOf hz v hv, idealOf_isMaximal hz v hv⟩
  haveI := 𝔫.isMaximal
  have hS (s : semilocalRing hz) := mem_of_mem_semilocalRing hz v hv s.2
  have hu (b : semilocalRing hz) (hb : b ∉ 𝔫.asIdeal) : (b : F) ∉ v.toValuationSubring.nonunits :=
    mt (mem_idealOf hz v hv b).mpr hb
  have hle : (placeOf hz 𝔫).toValuationSubring ≤ v.toValuationSubring := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_locSub hz _ x).mp hx
    exact div_mem_of_not_mem_nonunits _ (hS a) (hS b) (hu b hb)
  have hnu : (placeOf hz 𝔫).toValuationSubring.nonunits ≤ v.toValuationSubring.nonunits := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_locSub hz _ _).mp (mem_of_mem_nonunits _ hx)
    by_cases hx0 : (a : F) / b = 0
    · exact hx0 ▸ zero_mem _
    refine div_mem_nonunits _ ((mem_idealOf hz v hv a).mp (not_not.mp fun ha => ?_))
      (hS b) (hu b hb)
    exact (mem_nonunits_iff_inv_not_mem _ hx0).mp hx
      ((mem_locSub hz _ _).mpr ⟨b, a, ha, inv_div _ _⟩)
  exact Place.ext congr(($(le_antisymm hle (ValuationSubring.nonunits_le_nonunits.mp hnu)) :
    Set F))

end

theorem exists_equiv_maximalSpectrum_semilocalRing {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    {z : F} (hz : Transcendental K z) :
    ∃ e : MaximalSpectrum (semilocalRing hz) ≃ {v : Place K F // z ∈ v.maximalIdeal},
      ∀ (𝔫 : MaximalSpectrum (semilocalRing hz)) (x : F),
        x ∈ (e 𝔫).1.toSubalgebra ↔
          ∃ a b : semilocalRing hz, b ∉ 𝔫.asIdeal ∧ x = (a : F) / (b : F) := by
  refine ⟨Equiv.ofBijective (fun 𝔫 => ⟨placeOf hz 𝔫, z_mem_maximalIdeal_placeOf hz 𝔫⟩)
    ⟨fun _ _ h => placeOf_injective hz (congrArg Subtype.val h),
      fun ⟨v, hv⟩ => ⟨_, Subtype.ext (placeOf_idealOf hz v hv)⟩⟩,
    fun 𝔫 x => ?_⟩
  haveI := 𝔫.isMaximal
  exact mem_locSub hz 𝔫.asIdeal x

end Faltings.FunctionField

end

section

namespace Faltings

open FunctionField

private lemma Place.inv_mem_maximalIdeal_of_notMem {K F : Type*} [CommSemiring K] [Field F]
    [Algebra K F] {v : Place K F} {x : F} (hv : x ∉ v.toSubalgebra) :
    x⁻¹ ∈ v.maximalIdeal :=
  (v.toValuationSubring.mem_nonunits_iff_or.trans
    (or_iff_right (inv_ne_zero <| by rintro rfl; exact hv (zero_mem _)))).mpr
    (by rwa [inv_inv])

theorem Place.finite_setOf_notMem {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F] (x : F) :
    {v : Place K F | x ∉ v.toSubalgebra}.Finite := by
  by_cases hx : IsAlgebraic K x
  · -- constants lie in every place, so `x` has no pole
    exact Set.finite_empty.subset fun v hv =>
      hv (v.algebraicClosure_le (mem_algebraicClosure_iff.mpr hx))
  · -- otherwise the poles of `x` are among the zeros of the transcendental `x⁻¹`
    have hz : Transcendental K x⁻¹ := fun h => hx (by simpa using h.inv)
    obtain ⟨e, -⟩ := exists_equiv_maximalSpectrum_semilocalRing hz
    have := finite_maximalSpectrum_semilocalRing hz
    exact (Set.finite_range fun 𝔫 => (e 𝔫).1).subset fun v hv =>
      ⟨e.symm ⟨v, Place.inv_mem_maximalIdeal_of_notMem hv⟩, by simp⟩

end Faltings

end

namespace Faltings.LeanEval

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def placeEquiv : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F ≃ Faltings.Place K F where
  toFun v := { v.toSubalgebra, v.toValuationSubring with ne_top := v.ne_top }
  invFun w :=
    { toValuationSubalgebra := { w.toSubalgebra, w.toValuationSubring with }
      ne_top := w.ne_top }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem mem_placeEquiv {v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F} {x : F} :
    x ∈ (placeEquiv v).toSubalgebra ↔ x ∈ v :=
  Iff.rfl

end Faltings.LeanEval

open LeanEval.AlgebraicGeometry.Faltings in
theorem solution (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]
    [BundledFunctionField K F] (x : F) : {v : Place K F | x ∉ v}.Finite :=
  (_root_.Faltings.Place.finite_setOf_notMem x).preimage
    _root_.Faltings.LeanEval.placeEquiv.injective.injOn
