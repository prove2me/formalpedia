-- Prove2me | solution 1 for SymQStab.Half.Certificate.Duality_CSReduction
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:55:31.837026+00:00
-- url     : https://prove2.me/submissions/727cdcfe-1828-4561-a1e8-ad590f04beed


/-
Copyright 2026 Google LLC.
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Adapted the released assembly to use the registered certificate lemmas.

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
import Theorems.hex_5a.hex_f9.Thm_SymQStab_Half_Certificate_Check2_Theorem51
import Theorems.hex_63.hex_1f.Thm_SymQStab_Half_Certificate_Kernel_Check0
import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Definitions.hex_6e.hex_59.Def_YuHalf_Kernel_Defs
import Definitions.hex_09.hex_49.Def_YuHalf_Cert_YTableP3
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Definitions.hex_77.hex_43.Def_YuHalf_Cert_JetSound
import Definitions.hex_a6.hex_d3.Def_YuHalf_Cert_Check0Eval
import Definitions.hex_b7.hex_fd.Def_YuHalf_Cert_Check1Eval
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval
import Definitions.hex_4b.hex_46.Def_YuHalf_Cert_Check3Eval
import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
import Definitions.hex_96.hex_f7.Def_QStab_Stage2_Induction
import Definitions.hex_76.hex_c3.Def_QStab_Stage1_Hull
import Definitions.hex_be.hex_ab.Def_YuHalf_Interface_Kernel_Check0
import Definitions.hex_47.hex_f4.Def_YuHalf_Interface_Profile_IsoProfile
import Definitions.hex_46.hex_2d.Def_YuHalf_Interface_Profile_Check1
import Definitions.hex_98.hex_01.Def_YuHalf_Interface_Check2_Reg123_Ball
import Definitions.hex_8a.hex_58.Def_YuHalf_Interface_Check2_Regions123
import Definitions.hex_1d.hex_3d.Def_YuHalf_Interface_Check2_Reg4_Common
import Definitions.hex_3f.hex_e7.Def_YuHalf_Interface_Duality_CSReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert.KernelEval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Check2
open YuHalf.Duality
universe u

namespace YuHalf.Kernel
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check0Eval
private theorem G_kern_nonneg : (∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1), 0 ≤ G_kern p) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.1
private theorem allBands_length : (allBands.length = 19) := SymQStab.Half.Certificate.Kernel_Check0.1
private theorem band_valid : (∀ (i : Fin 19), (allBands.get (i.cast (by rfl))).Valid) := SymQStab.Half.Certificate.Kernel_Check0.2.1
end YuHalf.Kernel

namespace YuHalf.Check2
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
private theorem theorem51_band : (∀ (i : Fin 19) {p0 p1 d : ℝ}
    (hd0 : 0 < d)
    (hdLo : (allBands.get (i.cast (by rfl))).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (i.cast (by rfl))).dHiR)
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1), let b := allBands.get (i.cast (by rfl))
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d) := SymQStab.Half.Certificate.Check2_Theorem51
end YuHalf.Check2

namespace YuHalf.Duality

open YuHalf.Cert.KernelEval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Check2


variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-! ## Normalized Kernel Functionals `y_gm` and `z_gm` on `(ι → Bool) → ℝ` -/










omit [Fintype ι] [DecidableEq ι] in
theorem isBoolean_fDual {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) :
    QStab.IsBoolean (fDual f) := by
  intro x
  unfold fDual
  rcases hf (fun j => !x j) with h | h <;> rw [h] <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem monotone_fDual {f : (ι → Bool) → ℝ} (hm : Monotone f) :
    Monotone (fDual f) := by
  intro x y hxy
  unfold fDual
  apply neg_le_neg
  apply hm
  intro j
  have hj := hxy j
  cases hx : x j <;> cases hy : y j <;> simp_all

omit [Fintype ι] [DecidableEq ι] in
private theorem fDual_fDual (f : (ι → Bool) → ℝ) : fDual (fDual f) = f := by
  funext x
  unfold fDual
  simp

omit [Fintype ι] [DecidableEq ι] in
private theorem reflectMask_allTrue (x : ι → Bool) :
    QStab.reflectMask (fun _ => true) x = (fun j => !x j) := by
  funext j
  simp [QStab.reflectMask]

private theorem T_fDual (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    QStab.T ρ (fDual f) x = -QStab.T ρ f (fun j => !x j) := by
  have hf : fDual f = fun y => (-1 : ℝ) * f (QStab.reflectMask (fun _ => true) y) := by
    funext y
    unfold fDual
    rw [reflectMask_allTrue]
    ring
  rw [hf, QStab.T_smul, QStab.T_comp_reflectMask, reflectMask_allTrue]
  ring

theorem E_fDual (f : (ι → Bool) → ℝ) : QStab.E (fDual f) = -QStab.E f := by
  have hf : fDual f = fun x => (-1 : ℝ) * f (fun j => !x j) := by
    funext x; unfold fDual; ring
  rw [hf, QStab.E_smul, QStab.E_comp_not]
  ring

theorem y_gm_fDual (d : ℝ) (f : (ι → Bool) → ℝ) : y_gm d (fDual f) = z_gm d f := by
  unfold y_gm z_gm
  have hfg : (fun x => G_kern ((1 + QStab.T (1 - 2 * d) (fDual f) x) / 2)) =
      fun x => G_kern ((1 - QStab.T (1 - 2 * d) f (fun j => !x j)) / 2) := by
    funext x
    rw [T_fDual]
    exact congrArg G_kern (by ring)
  rw [hfg, QStab.E_comp_not (fun z => G_kern ((1 - QStab.T (1 - 2 * d) f z) / 2))]

theorem z_gm_fDual (d : ℝ) (f : (ι → Bool) → ℝ) : z_gm d (fDual f) = y_gm d f := by
  rw [← y_gm_fDual, fDual_fDual]

private theorem T_prob_mem {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (x : ι → Bool) :
    0 ≤ (1 + QStab.T (1 - 2 * d) f x) / 2 ∧ (1 + QStab.T (1 - 2 * d) f x) / 2 ≤ 1 := by
  have hρ : |1 - 2 * d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hT := abs_le.mp (QStab.abs_T_le_one hρ (QStab.Compression.isBounded_of_isBoolean hf) x)
  exact ⟨by linarith, by linarith⟩

theorem y_gm_nonneg {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) : 0 ≤ y_gm d f := by
  unfold y_gm
  have hs : 0 < s_real d := s_real_pos hd0 (by linarith)
  refine div_nonneg ?_ hs.le
  rw [← QStab.E_const (ι := ι) 0]
  exact QStab.E_mono fun x =>
    G_kern_nonneg (T_prob_mem hd0 hd1 hf x).1 (T_prob_mem hd0 hd1 hf x).2

theorem z_gm_nonneg {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) : 0 ≤ z_gm d f := by
  rw [← y_gm_fDual]
  exact y_gm_nonneg hd0 hd1 (isBoolean_fDual hf)

/-- Exact identity relating `(y_gm + z_gm) / 2` to `QStab.E (Spec.D ∘ T_{1-2d} f)` (Lemma 3.1(3)). -/
theorem yz_avg_eq_D {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) :
    QStab.E (fun x => QStab.Spec.D (QStab.T (1 - 2 * d) f x)) - QStab.Spec.D (1 - 2 * d) =
      (s_real d / 2) * ((y_gm d f + z_gm d f) / 2 - 1) := by
  have hs : 0 < s_real d := s_real_pos hd0 (by linarith)
  have hD_eq : ∀ t : ℝ, QStab.Spec.D t = YuHalf.Spec.D t := fun _ => rfl
  have hpt : (fun x => QStab.Spec.D (QStab.T (1 - 2 * d) f x)) =
      fun x => (1 : ℝ) +
        (1 / 4 : ℝ) * G_kern ((1 + QStab.T (1 - 2 * d) f x) / 2) +
        (1 / 4 : ℝ) * G_kern ((1 - QStab.T (1 - 2 * d) f x) / 2) := by
    funext x
    rw [hD_eq]
    set u := QStab.T (1 - 2 * d) f x
    set p := (1 + u) / 2
    obtain ⟨hp0, hp1⟩ := T_prob_mem hd0 hd1 hf x
    have hu : u = 2 * p - 1 := by dsimp [p]; ring
    have h1mp : 1 - p = (1 - u) / 2 := by dsimp [p]; ring
    have hDu : YuHalf.Spec.D u = 1 + b_kern p / 2 := by
      rw [hu]; exact D_spec_eq_b_kern hp0 hp1
    have hsym := G_kern_add_symm p
    rw [h1mp] at hsym
    rw [hDu]
    linarith
  have hD_rho : QStab.Spec.D (1 - 2 * d) = 1 + s_real d / 2 := by
    rw [hD_eq]
    have harg : 1 - 2 * d = 2 * (1 - d) - 1 := by ring
    rw [harg, D_spec_eq_b_kern (by linarith) (by linarith), b_kern_symm]
    rfl
  rw [hpt, QStab.E_add, QStab.E_add, QStab.E_const, QStab.E_smul, QStab.E_smul, hD_rho]
  unfold y_gm z_gm
  field_simp [hs.ne']
  ring

/-- AM–GM lower bound `((y + z)/2) ≥ √(y z)` for `y, z ≥ 0`. -/
theorem sqrt_yz_le_avg {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt (y * z) ≤ (y + z) / 2 := by
  have hsq : 0 ≤ (Real.sqrt y - Real.sqrt z) ^ 2 := sq_nonneg _
  rw [Real.sqrt_mul hy]
  have hy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have hz2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz
  linarith

/-! ## Lemma 6.1: Section Aggregation, Two-Line CS Pairing, and `s`-Endpoint Reduction -/










private theorem twoPt_linear_lower (iB : Fin 19) {d p0 p1 t : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast allBands_length.symm)).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast allBands_length.symm)).dHiR)
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    let b := allBands.get (iB.cast allBands_length.symm)
    let s := s_real d
    cs_c1 b.alR b.muR b.lamR t s * (G_kern p1 / s) +
      cs_c2 b.alR b.muR b.lamR t s * (G_kern p0 / s) +
      cs_c0 b.muR b.lamR t * (p1 - p0) ≤
      (G_kern (p0 + d * (p1 - p0)) + G_kern (p1 - d * (p1 - p0))) / (2 * s) := by
  set b := allBands.get (iB.cast allBands_length.symm)
  set s := s_real d
  have hb : b.Valid := band_valid iB
  have hmu : 0 < b.muR := hb.mu_pos
  have hlam : 0 < b.lamR := lt_trans hb.mu_pos hb.mu_lt_lam
  have hs : 0 < s := s_real_pos hd0 (by linarith)
  have hcL : (0 : ℝ) < 4 * cL_real := by unfold cL_real; norm_num
  obtain ⟨hD0, hineq⟩ := theorem51_band iB hd0 hdLo hdHi hp0 hp01 hp1
  set Dv := D_twoPt p0 p1 d
  set Sv := Spair_twoPt b.alR p0 p1
  set wv := sh_twoPt p0 p1
  have hGp0 : 0 ≤ G_kern p0 := G_kern_nonneg hp0 (hp01.trans hp1)
  have hGp1 : 0 ≤ G_kern p1 := G_kern_nonneg (hp0.trans hp01) hp1
  have hSv0 : 0 ≤ Sv := by
    dsimp only [Sv]
    unfold Spair_twoPt
    have : 0 ≤ b.alR := by linarith [hb.al_gt_half]
    have : 0 ≤ 1 - b.alR := by linarith [hb.al_lt_one]
    positivity
  set u := Real.sqrt (1 - t ^ 2)
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hu2 : t ^ 2 + u ^ 2 = 1 := by
    dsimp [u]; rw [Real.sq_sqrt ht2]; ring
  set rml := Real.sqrt (b.muR / b.lamR)
  have hrml2 : rml ^ 2 = b.muR / b.lamR := Real.sq_sqrt (div_nonneg hmu.le hlam.le)
  set M := 2 * b.lamR * s * rml * wv
  have hM2 : M ^ 2 = 4 * b.lamR * (b.muR * s ^ 2 * wv ^ 2) := by
    dsimp [M]
    calc (2 * b.lamR * s * rml * wv) ^ 2
        = 4 * b.lamR ^ 2 * s ^ 2 * rml ^ 2 * wv ^ 2 := by ring
      _ = 4 * b.lamR ^ 2 * s ^ 2 * (b.muR / b.lamR) * wv ^ 2 := by rw [hrml2]
      _ = 4 * b.lamR * (b.muR * s ^ 2 * wv ^ 2) := by field_simp [hlam.ne']
  have hcs_sq : (t * Sv + u * M) ^ 2 ≤ (Sv + 2 * b.lamR * Dv) ^ 2 := by
    have h1 : (t * Sv + u * M) ^ 2 + (u * Sv - t * M) ^ 2 =
        (t ^ 2 + u ^ 2) * (Sv ^ 2 + M ^ 2) := by ring
    have h2 : 4 * b.lamR * (b.muR * s ^ 2 * wv ^ 2) ≤
        4 * b.lamR * (Dv * (Sv + b.lamR * Dv)) :=
      mul_le_mul_of_nonneg_left hineq (by positivity)
    have h3 : 0 ≤ (u * Sv - t * M) ^ 2 := sq_nonneg _
    rw [hu2, one_mul, hM2] at h1
    nlinarith
  have hRHS_nn : 0 ≤ Sv + 2 * b.lamR * Dv := by positivity
  have hcs : t * Sv + u * M ≤ Sv + 2 * b.lamR * Dv := by nlinarith
  have hpos2ls : 0 < 2 * b.lamR * s := by positivity
  refine le_of_mul_le_mul_right ?_ hpos2ls
  have hident :
      ((G_kern (p0 + d * (p1 - p0)) + G_kern (p1 - d * (p1 - p0))) / (2 * s)) * (2 * b.lamR * s) -
      (cs_c1 b.alR b.muR b.lamR t s * (G_kern p1 / s) +
        cs_c2 b.alR b.muR b.lamR t s * (G_kern p0 / s) +
        cs_c0 b.muR b.lamR t * (p1 - p0)) * (2 * b.lamR * s) =
      (Sv + 2 * b.lamR * Dv) - (t * Sv + u * M) := by
    dsimp [Dv, Sv, wv, M, rml, u]
    unfold D_twoPt Spair_twoPt sh_twoPt fSh_real cs_c1 cs_c2 cs_c0
    field_simp [hs.ne', hlam.ne', hcL.ne']
    ring
  linarith

private theorem y_gm_linear_lower (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast allBands_length.symm)).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast allBands_length.symm)).dHiR)
    {g : (ι → Bool) → ℝ} (hg : QStab.IsBoolean g) (hm : Monotone g) (coord : ι)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    let b := allBands.get (iB.cast allBands_length.symm)
    let s := s_real d
    cs_c1 b.alR b.muR b.lamR t s * y_gm d (QStab.Sec9.secPlus coord g) +
      cs_c2 b.alR b.muR b.lamR t s * y_gm d (QStab.Sec9.secMinus coord g) +
      cs_c0 b.muR b.lamR t * QStab.fc g {coord} ≤ y_gm d g := by
  set b := allBands.get (iB.cast allBands_length.symm)
  set s := s_real d
  set ρ := 1 - 2 * d
  set p0 : (ι → Bool) → ℝ := fun z => (1 + QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2
  set p1 : (ι → Bool) → ℝ := fun z => (1 + QStab.T ρ (QStab.Sec9.secPlus coord g) z) / 2
  have hs : 0 < s := s_real_pos hd0 (by linarith)
  have hpt : ∀ z : ι → Bool,
      cs_c1 b.alR b.muR b.lamR t s * (G_kern (p1 z) / s) +
        cs_c2 b.alR b.muR b.lamR t s * (G_kern (p0 z) / s) +
        cs_c0 b.muR b.lamR t * (p1 z - p0 z) ≤
      (G_kern (p0 z + d * (p1 z - p0 z)) + G_kern (p1 z - d * (p1 z - p0 z))) / (2 * s) := by
    intro z
    have hp0_mem := T_prob_mem hd0 hd1 (QStab.Sec9.isBoolean_secMinus coord hg) z
    have hp1_mem := T_prob_mem hd0 hd1 (QStab.Sec9.isBoolean_secPlus coord hg) z
    have hT_le : QStab.T ρ (QStab.Sec9.secMinus coord g) z ≤
        QStab.T ρ (QStab.Sec9.secPlus coord g) z := by
      unfold QStab.T
      refine Finset.sum_le_sum fun w _ => ?_
      refine mul_le_mul_of_nonneg_left (QStab.Sec9.secMinus_le_secPlus coord hm w) ?_
      exact Finset.prod_nonneg fun j _ =>
        QStab.Compression.kfac_nonneg (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith) _ _
    have hp01 : p0 z ≤ p1 z := by dsimp [p0, p1]; linarith
    exact twoPt_linear_lower iB hd0 hd1 hdLo hdHi hp0_mem.1 hp01 hp1_mem.2 ht
  have hE := QStab.E_mono hpt
  have hTS : ∀ z, QStab.T ρ (QStab.secS coord g) z =
      (QStab.T ρ (QStab.Sec9.secPlus coord g) z +
        QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2 := by
    intro z
    have hS : QStab.secS coord g =
        fun w => (1 / 2 : ℝ) * (QStab.Sec9.secPlus coord g w + QStab.Sec9.secMinus coord g w) := by
      funext w; unfold QStab.secS QStab.Sec9.secPlus QStab.Sec9.secMinus; ring
    rw [hS, QStab.T_smul, QStab.T_add]; ring
  have hTD : ∀ z, QStab.T ρ (QStab.secD coord g) z =
      (QStab.T ρ (QStab.Sec9.secPlus coord g) z -
        QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2 := by
    intro z
    have hD : QStab.secD coord g =
        fun w => (1 / 2 : ℝ) * (QStab.Sec9.secPlus coord g w +
          (-1 : ℝ) * QStab.Sec9.secMinus coord g w) := by
      funext w; unfold QStab.secD QStab.Sec9.secPlus QStab.Sec9.secMinus; ring
    rw [hD, QStab.T_smul, QStab.T_add, QStab.T_smul]; ring
  have hrhs_eq : QStab.E (fun z =>
      (G_kern (p0 z + d * (p1 z - p0 z)) + G_kern (p1 z - d * (p1 z - p0 z))) / (2 * s)) =
      y_gm d g := by
    unfold y_gm
    have hdecomp := QStab.Compression.E_comp_T_eq (fun u => G_kern ((1 + u) / 2)) ρ coord g
    have hfn : (fun z =>
        (G_kern (p0 z + d * (p1 z - p0 z)) + G_kern (p1 z - d * (p1 z - p0 z))) / (2 * s)) =
        fun z => (1 / s) * ((G_kern ((1 + (QStab.T ρ (QStab.secS coord g) z +
          ρ * QStab.T ρ (QStab.secD coord g) z)) / 2) +
          G_kern ((1 + (QStab.T ρ (QStab.secS coord g) z -
          ρ * QStab.T ρ (QStab.secD coord g) z)) / 2)) / 2) := by
      funext z
      rw [hTS z, hTD z]
      have harg1 : (1 + ((QStab.T ρ (QStab.Sec9.secPlus coord g) z +
            QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2 +
          ρ * ((QStab.T ρ (QStab.Sec9.secPlus coord g) z -
            QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2))) / 2 =
          p1 z - d * (p1 z - p0 z) := by dsimp [p0, p1, ρ]; ring
      have harg2 : (1 + ((QStab.T ρ (QStab.Sec9.secPlus coord g) z +
            QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2 -
          ρ * ((QStab.T ρ (QStab.Sec9.secPlus coord g) z -
            QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2))) / 2 =
          p0 z + d * (p1 z - p0 z) := by dsimp [p0, p1, ρ]; ring
      rw [harg1, harg2]
      ring
    rw [hfn, QStab.E_smul, ← hdecomp]
    dsimp [ρ, s]
    ring
  have hlhs_eq : QStab.E (fun z =>
      cs_c1 b.alR b.muR b.lamR t s * (G_kern (p1 z) / s) +
        cs_c2 b.alR b.muR b.lamR t s * (G_kern (p0 z) / s) +
        cs_c0 b.muR b.lamR t * (p1 z - p0 z)) =
      cs_c1 b.alR b.muR b.lamR t s * y_gm d (QStab.Sec9.secPlus coord g) +
        cs_c2 b.alR b.muR b.lamR t s * y_gm d (QStab.Sec9.secMinus coord g) +
        cs_c0 b.muR b.lamR t * QStab.fc g {coord} := by
    have hdiff : QStab.E (fun z => p1 z - p0 z) = QStab.fc g {coord} := by
      have he : (fun z => p1 z - p0 z) =
          fun z => (1 / 2 : ℝ) * QStab.T ρ (QStab.Sec9.secPlus coord g) z +
            (-1 / 2 : ℝ) * QStab.T ρ (QStab.Sec9.secMinus coord g) z := by
        funext z; dsimp [p0, p1]; ring
      obtain ⟨hEm, hEp⟩ := QStab.Sec9.E_secMinus_and_secPlus coord g
      rw [he, QStab.E_add, QStab.E_smul, QStab.E_smul, QStab.E_T, QStab.E_T, hEp, hEm]
      ring
    have he2 : (fun z =>
        cs_c1 b.alR b.muR b.lamR t s * (G_kern (p1 z) / s) +
          cs_c2 b.alR b.muR b.lamR t s * (G_kern (p0 z) / s) +
          cs_c0 b.muR b.lamR t * (p1 z - p0 z)) =
        fun z => (cs_c1 b.alR b.muR b.lamR t s / s) * G_kern (p1 z) +
          (cs_c2 b.alR b.muR b.lamR t s / s) * G_kern (p0 z) +
          cs_c0 b.muR b.lamR t * (p1 z - p0 z) := by
      funext z; ring
    rw [he2, QStab.E_add, QStab.E_add, QStab.E_smul, QStab.E_smul, QStab.E_smul, hdiff]
    unfold y_gm
    dsimp [p0, p1, ρ, s]
    ring
  rwa [hlhs_eq, hrhs_eq] at hE

omit [Fintype ι] in
private theorem secPlus_fDual (coord : ι) (f : (ι → Bool) → ℝ) :
    QStab.Sec9.secPlus coord (fDual f) = fDual (QStab.Sec9.secMinus coord f) := by
  funext z
  unfold QStab.Sec9.secPlus QStab.Sec9.secMinus fDual
  congr 2
  funext j
  by_cases hj : j = coord
  · subst hj; simp
  · simp [hj]

omit [Fintype ι] in
private theorem secMinus_fDual (coord : ι) (f : (ι → Bool) → ℝ) :
    QStab.Sec9.secMinus coord (fDual f) = fDual (QStab.Sec9.secPlus coord f) := by
  funext z
  unfold QStab.Sec9.secPlus QStab.Sec9.secMinus fDual
  congr 2
  funext j
  by_cases hj : j = coord
  · subst hj; simp
  · simp [hj]

private theorem fc_fDual_singleton (coord : ι) (f : (ι → Bool) → ℝ) :
    QStab.fc (fDual f) {coord} = QStab.fc f {coord} := by
  obtain ⟨hEm1, hEp1⟩ := QStab.Sec9.E_secMinus_and_secPlus coord (fDual f)
  obtain ⟨hEm2, hEp2⟩ := QStab.Sec9.E_secMinus_and_secPlus coord f
  rw [secPlus_fDual, E_fDual] at hEp1
  rw [secMinus_fDual, E_fDual] at hEm1
  linarith

private theorem fc_singleton_nonneg {f : (ι → Bool) → ℝ} (hm : Monotone f) (coord : ι) :
    0 ≤ QStab.fc f {coord} := by
  obtain ⟨hEm, hEp⟩ := QStab.Sec9.E_secMinus_and_secPlus coord f
  have hle : QStab.E (QStab.Sec9.secMinus coord f) ≤ QStab.E (QStab.Sec9.secPlus coord f) :=
    QStab.E_mono (QStab.Sec9.secMinus_le_secPlus coord hm)
  linarith

/-- Direct fixed-`s` two-line Cauchy–Schwarz pairing (`s = s_real d`, eq. (22) of Lemma 6.1(3)). -/
theorem cs_gm_pairing_at_s (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast allBands_length.symm)).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast allBands_length.symm)).dHiR)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ} (huP0 : 0 ≤ uPlus) (huM0 : 0 ≤ uMinus)
    (huP : uPlus ≤ Real.sqrt (y_gm d (QStab.Sec9.secPlus coord f) * z_gm d (QStab.Sec9.secPlus coord f)))
    (huM : uMinus ≤ Real.sqrt (y_gm d (QStab.Sec9.secMinus coord f) * z_gm d (QStab.Sec9.secMinus coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < cs_c1 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR t1 (s_real d))
    (hc1_2 : 0 < cs_c1 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR t2 (s_real d))
    (hc2_1 : 0 < cs_c2 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR t1 (s_real d))
    (hc2_2 : 0 < cs_c2 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR t2 (s_real d)) :
    let b := allBands.get (iB.cast allBands_length.symm)
    let x := QStab.fc f {coord}
    let s := s_real d
    cs_A b t1 t2 s * uPlus + cs_B b t1 t2 s * uMinus + cs_C0 b t1 t2 * x ≤
      Real.sqrt (y_gm d f * z_gm d f) := by
  let _ := huP0
  let _ := huM0
  set b := allBands.get (iB.cast allBands_length.symm)
  set x := QStab.fc f {coord}
  set s := s_real d
  have hline1 := y_gm_linear_lower iB hd0 hd1 hdLo hdHi hf hmono coord ht1
  have hline2 := y_gm_linear_lower iB hd0 hd1 hdLo hdHi (isBoolean_fDual hf) (monotone_fDual hmono)
    coord ht2
  dsimp only at hline1 hline2
  rw [secPlus_fDual, y_gm_fDual, secMinus_fDual, y_gm_fDual, fc_fDual_singleton, y_gm_fDual] at hline2
  set aP := y_gm d (QStab.Sec9.secPlus coord f)
  set aM := y_gm d (QStab.Sec9.secMinus coord f)
  set bP := z_gm d (QStab.Sec9.secPlus coord f)
  set bM := z_gm d (QStab.Sec9.secMinus coord f)
  have haP : 0 ≤ aP := y_gm_nonneg hd0 hd1 (QStab.Sec9.isBoolean_secPlus coord hf)
  have haM : 0 ≤ aM := y_gm_nonneg hd0 hd1 (QStab.Sec9.isBoolean_secMinus coord hf)
  have hbP : 0 ≤ bP := z_gm_nonneg hd0 hd1 (QStab.Sec9.isBoolean_secPlus coord hf)
  have hbM : 0 ≤ bM := z_gm_nonneg hd0 hd1 (QStab.Sec9.isBoolean_secMinus coord hf)
  have hx0 : 0 ≤ x := fc_singleton_nonneg hmono coord
  have hc0_1 : 0 ≤ cs_c0 b.muR b.lamR t1 := by unfold cs_c0; positivity
  have hc0_2 : 0 ≤ cs_c0 b.muR b.lamR t2 := by unfold cs_c0; positivity
  set X1 := Real.sqrt (cs_c1 b.alR b.muR b.lamR t1 s * aP)
  set X2 := Real.sqrt (cs_c2 b.alR b.muR b.lamR t1 s * aM)
  set X3 := Real.sqrt (cs_c0 b.muR b.lamR t1 * x)
  set Y1 := Real.sqrt (cs_c2 b.alR b.muR b.lamR t2 s * bP)
  set Y2 := Real.sqrt (cs_c1 b.alR b.muR b.lamR t2 s * bM)
  set Y3 := Real.sqrt (cs_c0 b.muR b.lamR t2 * x)
  have hX1sq : X1 ^ 2 = cs_c1 b.alR b.muR b.lamR t1 s * aP := Real.sq_sqrt (by positivity)
  have hX2sq : X2 ^ 2 = cs_c2 b.alR b.muR b.lamR t1 s * aM := Real.sq_sqrt (by positivity)
  have hX3sq : X3 ^ 2 = cs_c0 b.muR b.lamR t1 * x := Real.sq_sqrt (by positivity)
  have hY1sq : Y1 ^ 2 = cs_c2 b.alR b.muR b.lamR t2 s * bP := Real.sq_sqrt (by positivity)
  have hY2sq : Y2 ^ 2 = cs_c1 b.alR b.muR b.lamR t2 s * bM := Real.sq_sqrt (by positivity)
  have hY3sq : Y3 ^ 2 = cs_c0 b.muR b.lamR t2 * x := Real.sq_sqrt (by positivity)
  have hcs3 : (X1 * Y1 + X2 * Y2 + X3 * Y3) ^ 2 ≤
      (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) * (Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2) := by
    nlinarith [sq_nonneg (X1 * Y2 - X2 * Y1), sq_nonneg (X1 * Y3 - X3 * Y1),
      sq_nonneg (X2 * Y3 - X3 * Y2)]
  have hsumX : X1 ^ 2 + X2 ^ 2 + X3 ^ 2 ≤ y_gm d f := by
    rw [hX1sq, hX2sq, hX3sq]; exact hline1
  have hsumY : Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2 ≤ z_gm d f := by
    rw [hY1sq, hY2sq, hY3sq]; linarith
  have hprod_le : (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) * (Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2) ≤
      y_gm d f * z_gm d f :=
    mul_le_mul hsumX hsumY (by positivity) (y_gm_nonneg hd0 hd1 hf)
  have ht1_eq : X1 * Y1 = cs_A b t1 t2 s * Real.sqrt (aP * bP) := by
    dsimp [X1, Y1, cs_A]
    rw [Real.sqrt_mul hc1_1.le, Real.sqrt_mul hc2_2.le, Real.sqrt_mul hc1_1.le, Real.sqrt_mul haP]
    ring
  have ht2_eq : X2 * Y2 = cs_B b t1 t2 s * Real.sqrt (aM * bM) := by
    dsimp [X2, Y2, cs_B]
    rw [Real.sqrt_mul hc2_1.le, Real.sqrt_mul hc1_2.le, Real.sqrt_mul hc2_1.le, Real.sqrt_mul haM]
    ring
  have ht3_eq : X3 * Y3 = cs_C0 b t1 t2 * x := by
    dsimp [X3, Y3, cs_C0]
    rw [Real.sqrt_mul hc0_1, Real.sqrt_mul hc0_2, Real.sqrt_mul hc0_1]
    have hx_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    calc (Real.sqrt (cs_c0 b.muR b.lamR t1) * Real.sqrt x) *
          (Real.sqrt (cs_c0 b.muR b.lamR t2) * Real.sqrt x)
        = (Real.sqrt (cs_c0 b.muR b.lamR t1) * Real.sqrt (cs_c0 b.muR b.lamR t2)) *
          (Real.sqrt x * Real.sqrt x) := by ring
      _ = (Real.sqrt (cs_c0 b.muR b.lamR t1) * Real.sqrt (cs_c0 b.muR b.lamR t2)) * x := by
          rw [hx_sq]
  have hstep1 : cs_A b t1 t2 s * uPlus + cs_B b t1 t2 s * uMinus + cs_C0 b t1 t2 * x ≤
      X1 * Y1 + X2 * Y2 + X3 * Y3 := by
    rw [ht1_eq, ht2_eq, ht3_eq]
    have hA0 : 0 ≤ cs_A b t1 t2 s := Real.sqrt_nonneg _
    have hB0 : 0 ≤ cs_B b t1 t2 s := Real.sqrt_nonneg _
    linarith [mul_le_mul_of_nonneg_left huP hA0, mul_le_mul_of_nonneg_left huM hB0]
  have hstep2 : X1 * Y1 + X2 * Y2 + X3 * Y3 ≤ Real.sqrt (y_gm d f * z_gm d f) := by
    rw [Real.le_sqrt (by positivity)
      (mul_nonneg (y_gm_nonneg hd0 hd1 hf) (z_gm_nonneg hd0 hd1 hf))]
    exact hcs3.trans hprod_le
  exact hstep1.trans hstep2

private theorem sqrt_prod_concave_comb {a0 a1 b0 b1 θ : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * Real.sqrt (a0 * b0) + θ * Real.sqrt (a1 * b1) ≤
      Real.sqrt (((1 - θ) * a0 + θ * a1) * ((1 - θ) * b0 + θ * b1)) := by
  have h1mθ : 0 ≤ 1 - θ := by linarith
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have hid : ((1 - θ) * a0 + θ * a1) * ((1 - θ) * b0 + θ * b1) -
      ((1 - θ) * Real.sqrt (a0 * b0) + θ * Real.sqrt (a1 * b1)) ^ 2 =
      (1 - θ) * θ * (Real.sqrt (a0 * b1) - Real.sqrt (a1 * b0)) ^ 2 := by
    have hs1 : Real.sqrt (a0 * b0) ^ 2 = a0 * b0 := Real.sq_sqrt (mul_nonneg ha0 hb0)
    have hs2 : Real.sqrt (a1 * b1) ^ 2 = a1 * b1 := Real.sq_sqrt (mul_nonneg ha1 hb1)
    have hs3 : Real.sqrt (a0 * b1) ^ 2 = a0 * b1 := Real.sq_sqrt (mul_nonneg ha0 hb1)
    have hs4 : Real.sqrt (a1 * b0) ^ 2 = a1 * b0 := Real.sq_sqrt (mul_nonneg ha1 hb0)
    have hp : Real.sqrt (a0 * b1) * Real.sqrt (a1 * b0) =
        Real.sqrt (a0 * b0) * Real.sqrt (a1 * b1) := by
      rw [Real.sqrt_mul ha0, Real.sqrt_mul ha1, Real.sqrt_mul ha0, Real.sqrt_mul ha1]
      ring
    have hmul : 2 * Real.sqrt (a0 * b1) * Real.sqrt (a1 * b0) =
        2 * Real.sqrt (a0 * b0) * Real.sqrt (a1 * b1) := by
      rw [mul_assoc, hp, ← mul_assoc]
    rw [sub_sq, add_sq, mul_pow, mul_pow, hs1, hs2, hs3, hs4, hmul]
    ring
  have hnn : 0 ≤ (1 - θ) * θ * (Real.sqrt (a0 * b1) - Real.sqrt (a1 * b0)) ^ 2 := by positivity
  linarith

/-- **Lemma 6.1 (Expectation Aggregation + Two-Line Cauchy–Schwarz + `s`-Concavity Endpoint Reduction).**
For any monotone Boolean `f : (ι → Bool) → ℝ`, coordinate `i : ι` with `x = fc f {i} ≥ 0`, band `iB : Fin 19`
containing `d ∈ (0, 1/20]`, and parameters `t₁, t₂ ∈ [0, 1)` satisfying the endpoint positivity gates
`c₁(t_j, s_hi) > 0` and `c₂(t_j, s_lo) > 0`, if `√(y(f₊) z(f₊)) ≥ u₊ ≥ 0` and `√(y(f₋) z(f₋)) ≥ u₋ ≥ 0`, then
`√(y(f) z(f)) ≥ min_{s ∈ {s_lo, s_hi}} (A(s) u₊ + B(s) u₋ + C₀ x)`. -/
theorem cs_gm_pairing_bound (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast allBands_length.symm)).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast allBands_length.symm)).dHiR)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ} (huP0 : 0 ≤ uPlus) (huM0 : 0 ≤ uMinus)
    (huP : uPlus ≤ Real.sqrt (y_gm d (QStab.Sec9.secPlus coord f) * z_gm d (QStab.Sec9.secPlus coord f)))
    (huM : uMinus ≤ Real.sqrt (y_gm d (QStab.Sec9.secMinus coord f) * z_gm d (QStab.Sec9.secMinus coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < cs_c1 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR
                       t1 (s_real (allBands.get (iB.cast allBands_length.symm)).dHiR))
    (hc1_2 : 0 < cs_c1 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR
                       t2 (s_real (allBands.get (iB.cast allBands_length.symm)).dHiR))
    (hc2_1 : 0 < cs_c2 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR
                       t1 (s_real (allBands.get (iB.cast allBands_length.symm)).dLoR))
    (hc2_2 : 0 < cs_c2 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR
                       t2 (s_real (allBands.get (iB.cast allBands_length.symm)).dLoR)) :
    let b := allBands.get (iB.cast allBands_length.symm)
    let x := QStab.fc f {coord}
    let sLo := s_real b.dLoR
    let sHi := s_real b.dHiR
    min (cs_A b t1 t2 sLo * uPlus + cs_B b t1 t2 sLo * uMinus + cs_C0 b t1 t2 * x)
        (cs_A b t1 t2 sHi * uPlus + cs_B b t1 t2 sHi * uMinus + cs_C0 b t1 t2 * x) ≤
      Real.sqrt (y_gm d f * z_gm d f) := by
  set b := allBands.get (iB.cast allBands_length.symm)
  set x := QStab.fc f {coord}
  set sLo := s_real b.dLoR
  set sHi := s_real b.dHiR
  set s := s_real d
  have hb : b.Valid := band_valid iB
  have hdLo_mem : b.dLoR ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨hb.dLo_nonneg, by linarith [hb.dLo_lt_dHi, hb.dHi_le_max]⟩
  have hd_mem : d ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hd0.le, by linarith⟩
  have hdHi_mem : b.dHiR ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hb.dLo_nonneg, hb.dLo_lt_dHi], by linarith [hb.dHi_le_max]⟩
  have hsLo_lt_sHi : sLo < sHi := s_real_strictMonoOn hdLo_mem hdHi_mem hb.dLo_lt_dHi
  have hsLo_le_s : sLo ≤ s := s_real_strictMonoOn.monotoneOn hdLo_mem hd_mem hdLo
  have hs_le_sHi : s ≤ sHi := s_real_strictMonoOn.monotoneOn hd_mem hdHi_mem hdHi
  have hcL : (0 : ℝ) < 4 * cL_real := by unfold cL_real; norm_num
  have hc1_anti : ∀ t u v : ℝ, u ≤ v →
      cs_c1 b.alR b.muR b.lamR t v ≤ cs_c1 b.alR b.muR b.lamR t u := by
    intro t u v huv
    unfold cs_c1
    have hc0_nn : 0 ≤ cs_c0 b.muR b.lamR t := by unfold cs_c0; positivity
    have hmul : (u / (4 * cL_real)) * cs_c0 b.muR b.lamR t ≤
        (v / (4 * cL_real)) * cs_c0 b.muR b.lamR t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right huv hcL.le) hc0_nn
    linarith
  have hc2_mono : ∀ t u v : ℝ, u ≤ v →
      cs_c2 b.alR b.muR b.lamR t u ≤ cs_c2 b.alR b.muR b.lamR t v := by
    intro t u v huv
    unfold cs_c2
    have hc0_nn : 0 ≤ cs_c0 b.muR b.lamR t := by unfold cs_c0; positivity
    have hmul : (u / (4 * cL_real)) * cs_c0 b.muR b.lamR t ≤
        (v / (4 * cL_real)) * cs_c0 b.muR b.lamR t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right huv hcL.le) hc0_nn
    linarith
  have hc1_1_s : 0 < cs_c1 b.alR b.muR b.lamR t1 s := lt_of_lt_of_le hc1_1 (hc1_anti t1 s sHi hs_le_sHi)
  have hc1_2_s : 0 < cs_c1 b.alR b.muR b.lamR t2 s := lt_of_lt_of_le hc1_2 (hc1_anti t2 s sHi hs_le_sHi)
  have hc2_1_s : 0 < cs_c2 b.alR b.muR b.lamR t1 s := lt_of_lt_of_le hc2_1 (hc2_mono t1 sLo s hsLo_le_s)
  have hc2_2_s : 0 < cs_c2 b.alR b.muR b.lamR t2 s := lt_of_lt_of_le hc2_2 (hc2_mono t2 sLo s hsLo_le_s)
  have hc1_1_lo : 0 ≤ cs_c1 b.alR b.muR b.lamR t1 sLo :=
    (lt_of_lt_of_le hc1_1 (hc1_anti t1 sLo sHi hsLo_lt_sHi.le)).le
  have hc1_2_lo : 0 ≤ cs_c1 b.alR b.muR b.lamR t2 sLo :=
    (lt_of_lt_of_le hc1_2 (hc1_anti t2 sLo sHi hsLo_lt_sHi.le)).le
  have hc2_1_hi : 0 ≤ cs_c2 b.alR b.muR b.lamR t1 sHi :=
    (lt_of_lt_of_le hc2_1 (hc2_mono t1 sLo sHi hsLo_lt_sHi.le)).le
  have hc2_2_hi : 0 ≤ cs_c2 b.alR b.muR b.lamR t2 sHi :=
    (lt_of_lt_of_le hc2_2 (hc2_mono t2 sLo sHi hsLo_lt_sHi.le)).le
  have hAtS := cs_gm_pairing_at_s iB hd0 hd1 hdLo hdHi hf hmono coord
    huP0 huM0 huP huM ht1 ht2 hc1_1_s hc1_2_s hc2_1_s hc2_2_s
  dsimp only at hAtS
  set θ := (s - sLo) / (sHi - sLo)
  have hden_pos : 0 < sHi - sLo := sub_pos.mpr hsLo_lt_sHi
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hsLo_le_s) hden_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hs_comb : s = (1 - θ) * sLo + θ * sHi := by
    dsimp [θ]; field_simp [hden_pos.ne']; ring
  have hc1_aff : ∀ t : ℝ, cs_c1 b.alR b.muR b.lamR t s =
      (1 - θ) * cs_c1 b.alR b.muR b.lamR t sLo + θ * cs_c1 b.alR b.muR b.lamR t sHi := by
    intro t; rw [hs_comb]; unfold cs_c1; ring
  have hc2_aff : ∀ t : ℝ, cs_c2 b.alR b.muR b.lamR t s =
      (1 - θ) * cs_c2 b.alR b.muR b.lamR t sLo + θ * cs_c2 b.alR b.muR b.lamR t sHi := by
    intro t; rw [hs_comb]; unfold cs_c2; ring
  have hA_conc : (1 - θ) * cs_A b t1 t2 sLo + θ * cs_A b t1 t2 sHi ≤ cs_A b t1 t2 s := by
    unfold cs_A
    rw [hc1_aff t1, hc2_aff t2]
    exact sqrt_prod_concave_comb hc1_1_lo hc1_1.le hc2_2.le hc2_2_hi hθ0 hθ1
  have hB_conc : (1 - θ) * cs_B b t1 t2 sLo + θ * cs_B b t1 t2 sHi ≤ cs_B b t1 t2 s := by
    unfold cs_B
    rw [hc2_aff t1, hc1_aff t2]
    exact sqrt_prod_concave_comb hc2_1.le hc2_1_hi hc1_2_lo hc1_2.le hθ0 hθ1
  set FLo := cs_A b t1 t2 sLo * uPlus + cs_B b t1 t2 sLo * uMinus + cs_C0 b t1 t2 * x
  set FHi := cs_A b t1 t2 sHi * uPlus + cs_B b t1 t2 sHi * uMinus + cs_C0 b t1 t2 * x
  set Fs  := cs_A b t1 t2 s   * uPlus + cs_B b t1 t2 s   * uMinus + cs_C0 b t1 t2 * x
  have hcomb : (1 - θ) * FLo + θ * FHi ≤ Fs := by
    have h1 := mul_le_mul_of_nonneg_right hA_conc huP0
    have h2 := mul_le_mul_of_nonneg_right hB_conc huM0
    dsimp [FLo, FHi, Fs]
    linarith
  have hmin_le : min FLo FHi ≤ (1 - θ) * FLo + θ * FHi := by
    have h1mθ : 0 ≤ 1 - θ := by linarith
    have hm1 := mul_le_mul_of_nonneg_left (min_le_left FLo FHi) h1mθ
    have hm2 := mul_le_mul_of_nonneg_left (min_le_right FLo FHi) hθ0
    linarith
  exact (hmin_le.trans hcomb).trans hAtS

end YuHalf.Duality


theorem solution :
    (∀ {ι : Type u}, ∀ {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), QStab.IsBoolean (fDual f)) ∧
    (∀ {ι : Type u}, ∀ {f : (ι → Bool) → ℝ} (hm : Monotone f), Monotone (fDual f)) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (f : (ι → Bool) → ℝ), QStab.E (fDual f) = -QStab.E f) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (d : ℝ) (f : (ι → Bool) → ℝ), y_gm d (fDual f) = z_gm d f) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (d : ℝ) (f : (ι → Bool) → ℝ), z_gm d (fDual f) = y_gm d f) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), 0 ≤ y_gm d f) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), 0 ≤ z_gm d f) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), QStab.E (fun x => QStab.Spec.D (QStab.T (1 - 2 * d) f x)) - QStab.Spec.D (1 - 2 * d) =
      (s_real d / 2) * ((y_gm d f + z_gm d f) / 2 - 1)) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast (by rfl))).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast (by rfl))).dHiR)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ} (huP0 : 0 ≤ uPlus) (huM0 : 0 ≤ uMinus)
    (huP : uPlus ≤ Real.sqrt (y_gm d (QStab.Sec9.secPlus coord f) * z_gm d (QStab.Sec9.secPlus coord f)))
    (huM : uMinus ≤ Real.sqrt (y_gm d (QStab.Sec9.secMinus coord f) * z_gm d (QStab.Sec9.secMinus coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t1 (s_real d))
    (hc1_2 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t2 (s_real d))
    (hc2_1 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t1 (s_real d))
    (hc2_2 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t2 (s_real d)), let b := allBands.get (iB.cast (by rfl))
    let x := QStab.fc f {coord}
    let s := s_real d
    cs_A b t1 t2 s * uPlus + cs_B b t1 t2 s * uMinus + cs_C0 b t1 t2 * x ≤
      Real.sqrt (y_gm d f * z_gm d f)) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast (by rfl))).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast (by rfl))).dHiR)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ} (huP0 : 0 ≤ uPlus) (huM0 : 0 ≤ uMinus)
    (huP : uPlus ≤ Real.sqrt (y_gm d (QStab.Sec9.secPlus coord f) * z_gm d (QStab.Sec9.secPlus coord f)))
    (huM : uMinus ≤ Real.sqrt (y_gm d (QStab.Sec9.secMinus coord f) * z_gm d (QStab.Sec9.secMinus coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t1 (s_real (allBands.get (iB.cast (by rfl))).dHiR))
    (hc1_2 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t2 (s_real (allBands.get (iB.cast (by rfl))).dHiR))
    (hc2_1 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t1 (s_real (allBands.get (iB.cast (by rfl))).dLoR))
    (hc2_2 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t2 (s_real (allBands.get (iB.cast (by rfl))).dLoR)), let b := allBands.get (iB.cast (by rfl))
    let x := QStab.fc f {coord}
    let sLo := s_real b.dLoR
    let sHi := s_real b.dHiR
    min (cs_A b t1 t2 sLo * uPlus + cs_B b t1 t2 sLo * uMinus + cs_C0 b t1 t2 * x)
        (cs_A b t1 t2 sHi * uPlus + cs_B b t1 t2 sHi * uMinus + cs_C0 b t1 t2 * x) ≤
      Real.sqrt (y_gm d f * z_gm d f)) := ⟨@YuHalf.Duality.isBoolean_fDual, @YuHalf.Duality.monotone_fDual, @YuHalf.Duality.E_fDual, @YuHalf.Duality.y_gm_fDual, @YuHalf.Duality.z_gm_fDual, @YuHalf.Duality.y_gm_nonneg, @YuHalf.Duality.z_gm_nonneg, @YuHalf.Duality.yz_avg_eq_D, @YuHalf.Duality.cs_gm_pairing_at_s, @YuHalf.Duality.cs_gm_pairing_bound⟩
