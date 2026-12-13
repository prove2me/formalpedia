-- Prove2me | solution 1 for SymQStab.Half.Certificate.Check2_Reg4_4a_fallback
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:05:04.583228+00:00
-- url     : https://prove2.me/submissions/0bd840e4-81f0-48d8-97b3-8d7bf80b6a19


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
import Theorems.hex_6b.hex_99.Thm_SymQStab_Half_Certificate_Check2_Reg123_Analytic
import Theorems.hex_ab.hex_1e.Thm_SymQStab_Half_Certificate_Check2_Reg123_Ball
import Theorems.hex_77.hex_eb.Thm_SymQStab_Half_Certificate_Check2_Reg123_Reg3aSmooth
import Theorems.hex_7c.hex_07.Thm_SymQStab_Half_Certificate_Check2_Reg4_Common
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
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
open YuHalf.Check2


namespace YuHalf.Check2
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
private theorem B.absMax_ok : (∀ {a : B} (h : a.absMax.ok = true), a.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.add_ok : (∀ {a b : B} (h : (B.add a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.1
private theorem B.div_ok : (∀ {a b : B} (h : (B.div a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.hull_ok : (∀ {a b : B} (h : (B.hull a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.lowerBall_ok : (∀ {a : B} (h : a.lowerBall.ok = true), a.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.mul_ok : (∀ {a b : B} (h : (B.mul a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.pos_ok : (∀ {a : B} (h : B.pos a = true), a.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.1
private theorem B.sub_ok : (∀ {a b : B} (h : (B.sub a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact.midPt : (∀ {a b : B} (ha : BExact a) (hb : BExact b), BExact (B.midPt a b)) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact.midPt_bounds : (∀ {a b : B} (hle : a.mid ≤ b.mid), a.mid ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.mid) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bmem_GJet_d2 : (∀ {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1), Bmem (GJet pB).2.2 (deriv (deriv G_kern) p)) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bmem_fourL : (Bmem fourL (4 * cL_real)) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.1
private theorem Bmem_lbOf : (∀ (a : B), Bmem a a.lbOf) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.1
private theorem Bmem_mid : (∀ (a : B), Bmem a a.mid) := SymQStab.Half.Certificate.Check2_Reg4_Common.1
private theorem Bmem_ubOf : (∀ (a : B), Bmem a a.ubOf) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.1
private theorem D_twoPt_div_d_anti_one : (∀ {p0 p1 d dh : ℝ}
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 < d) (hddh : d ≤ dh) (hdh1 : dh ≤ 1), D_twoPt p0 p1 dh / dh ≤ D_twoPt p0 p1 d / d) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem D_twoPt_nonneg : (∀ {p0 p1 d : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1), 0 ≤ D_twoPt p0 p1 d) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.2.2.2.2.1
private theorem ExactPt.lbOf_eq_mid : (∀ {a : B} (h : ExactPt a), a.lbOf = a.mid) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ExactPt.midPt_bounds : (∀ {a b : B} {u : ℝ} (ha : ExactPt a) (hb : ExactPt b)
    (hlo : a.lbOf ≤ u) (hhi : u ≤ b.ubOf), a.lbOf ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.ubOf) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ExactPt.ubOf_eq_mid : (∀ {a : B} (h : ExactPt a), a.ubOf = a.mid) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem G_deriv1_eq_deriv : (∀ {p : ℝ} (hp0 : 0 < p), G_deriv1 p = deriv G_kern p) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.1
private theorem abs_sub_le_of_exists_hasDerivAt_Icc : (∀ {f : ℝ → ℝ} {lo hi x y M : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) (hM : 0 ≤ M)
    (hderiv : ∀ t, lo ≤ t → t ≤ hi → ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ M), |f y - f x| ≤ M * |y - x|) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem hasDerivAt_G_d1 : (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv G_kern) (deriv (deriv G_kern) p) p) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem hasDerivAt_G_d2 : (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv^[2] G_kern) (deriv^[3] G_kern p) p) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem hasDerivAt_G_d3 : (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv^[3] G_kern) (deriv^[4] G_kern p) p) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem hasDerivAt_G_kern : (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt G_kern (deriv G_kern p) p) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem symm_chord_rem_bound : (∀ {H H₁ H₂ H₃ : ℝ → ℝ} {a b m h M : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hlo : a ≤ m - h) (hhi : m + h ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x)
    (hH₃ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₂ (H₃ x) x ∧ |H₃ x| ≤ M), |h * (H₁ (m + h) + H₁ (m - h)) - (H (m + h) - H (m - h))| ≤ (2 / 3) * M * h ^ 3) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem symm_diff_eq_deriv2 : (∀ {H H₁ H₂ : ℝ → ℝ} {a b m z dh : ℝ}
    (hz : 0 < z) (hdh0 : 0 < dh) (hdh1 : dh < 1 / 2)
    (hlo : a ≤ m - z / 2) (hhi : m + z / 2 ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x), ∃ ξ, a ≤ ξ ∧ ξ ≤ b ∧
      (H (m - (1 / 2 - dh) * z) + H (m + (1 / 2 - dh) * z) - H (m - z / 2) - H (m + z / 2)) /
        (2 * dh * z ^ 2) = (1 - dh) * (-H₂ ξ / 2)) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem symm_diff_z_deriv_bound : (∀ {H H₁ H₂ H₃ H₄ : ℝ → ℝ} {a b m z dh M : ℝ}
    (hz : 0 < z) (hdh0 : 0 < dh) (hdh1 : dh < 1 / 2) (hM : 0 ≤ M)
    (hlo : a ≤ m - z / 2) (hhi : m + z / 2 ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x)
    (hH₃ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₂ (H₃ x) x)
    (hH₄ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₃ (H₄ x) x ∧ |H₄ x| ≤ M), let c := 1 / 2 - dh
    let Fz := fun w =>
      (H (m - c * w) + H (m + c * w) - H (m - w / 2) - H (m + w / 2)) / (2 * dh * w ^ 2)
    ∃ dFz : ℝ, HasDerivAt Fz dFz z ∧ |dFz| ≤ (z / 24) * M) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end YuHalf.Check2

namespace YuHalf.Kernel
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check0Eval
private theorem Bmem_GDerivPt : (∀ {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p < 1), Bmem (GDerivPt pB) (G_deriv1 p)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bmem_GDerivSafe : (∀ {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi < 1) (hp : pLo ≤ p ∧ p ≤ pHi), Bmem (GDerivSafe pLoB pHiB) (G_deriv1 p)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bmem_GValEncl : (∀ {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi ≤ 1) (hp : pLo ≤ p ∧ p ≤ pHi), Bmem (GValEncl pLoB pHiB) (G_kern p)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem G_deriv1_strictAntiOn : (StrictAntiOn G_deriv1 (Set.Ico 0 1)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.1
private theorem G_kern_nonneg : (∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1), 0 ≤ G_kern p) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.1
private theorem fSh_real_strictMonoOn : (StrictMonoOn fSh_real (Set.Icc 0 1)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.1
end YuHalf.Kernel

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

private theorem sum_pos_of_midPt_pos {za zb : B} (hza : ExactPt za) (hzb : ExactPt zb)
    (hpos : 0 < (B.midPt za zb).mid) :
    0 < za.lbOf + zb.ubOf := by
  rw [hza.lbOf_eq_mid, hzb.ubOf_eq_mid]
  unfold B.midPt B.mid at hpos
  unfold B.mid
  dsimp only [] at hpos
  have hsh : Nat.shiftRight (Nat.add za.M zb.M) 1 = (za.M + zb.M) / 2 := by
    simp only [Nat.add_eq]
    exact Nat.shiftRight_eq_div_pow _ 1
  rw [hsh] at hpos
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have h1 : (2 : ℝ) ^ 192 < (((za.M + zb.M) / 2 : ℕ) : ℝ) := by
    have := mul_pos hpos hS
    have eq : ((((za.M + zb.M) / 2 : ℕ) : ℝ) - 2 ^ 192) / 2 ^ 96 * 2 ^ 96 =
        (((za.M + zb.M) / 2 : ℕ) : ℝ) - 2 ^ 192 := by field_simp
    linarith
  have hle_div : (((za.M + zb.M) / 2 : ℕ) : ℝ) ≤ ((za.M : ℝ) + zb.M) / 2 := by
    have hnat : ((za.M + zb.M) / 2) * 2 ≤ za.M + zb.M := Nat.div_mul_le_self _ 2
    have hreal : (((za.M + zb.M) / 2 : ℕ) : ℝ) * 2 ≤ (za.M : ℝ) + zb.M := by exact_mod_cast hnat
    linarith
  have hsum : 2 * (2 : ℝ) ^ 192 < (za.M : ℝ) + zb.M := by linarith
  have eq_add : ((za.M : ℝ) - 2 ^ 192) / 2 ^ 96 + ((zb.M : ℝ) - 2 ^ 192) / 2 ^ 96 =
      ((za.M : ℝ) + zb.M - 2 * 2 ^ 192) / 2 ^ 96 := by ring
  rw [eq_add]
  exact div_pos (by linarith) hS

private theorem exists_absMax_bound {a : B} (hok : a.ok = true) :
    ∃ M : ℝ, Bmem a.absMax M ∧ (∀ x, Bmem a x → 0 ≤ M ∧ |x| ≤ M) :=
  ⟨a.absMax.mid, Bmem_mid a.absMax, fun _ hx =>
    ⟨(B.absMax_spec (hx hok)).2.2.1, (B.absMax_spec (hx hok)).2.2.2⟩⟩

private theorem exists_lbOf {a : B} (hok : a.ok = true) :
    ∃ lo : ℝ, Bmem a.lowerBall lo ∧ (∀ x, Bmem a x → lo ≤ x) :=
  ⟨a.lbOf, Bmem_lowerBall_lbOf a, fun x hx => (Bin_iff_Icc a x).mp (hx hok) |>.1⟩

private theorem exists_triple {α β γ : Type*} (p : α × β × γ) :
    ∃ a b c, p = (a, b, c) := by
  rcases p with ⟨a, b, c⟩
  exact ⟨a, b, c, rfl⟩

private def m20Corner (twS p1Hi : B) : B :=
  let (a, b, c) := psiJet twS
  let w0d := B.div (B.add (B.add (B.mul B.three a) (B.mul (B.mul B.five twS) b))
    (B.mul (B.sq twS) c)) B.four
  B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))

private theorem m20Corner_eq (twS p1Hi pj0 pj1 pj2 : B) (hPj : psiJet twS = (pj0, pj1, pj2)) :
    m20Corner twS p1Hi =
      (let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
         (B.mul (B.sq twS) pj2)) B.four
       B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))) := by
  unfold m20Corner
  rw [hPj]

theorem checkReg4aLeaf_fallback {b : BandSpec} (hb : b.Valid)
    {ma mb za zb dlB dhB : B} {tag : Nat} {m z d : ℝ}
    (hd0 : 0 < d) (hz0 : 0 < z)
    (hExM : ExactPt ma ∧ ExactPt mb)
    (hExZ : ExactPt za ∧ ExactPt zb)
    (hD : LeafDBounds dlB dhB d)
    (hEval : checkReg4aLeaf b.al.toB b.mu.toB ma mb za zb dlB dhB tag = true)
    (hTag0 : (tag == 0) = false)
    (hBox : Box3 ma mb za zb dlB dhB m z d) :
    TwoPtIneq b.alR b.muR b.lamR (m - z / 2) (m + z / 2) d := by
  set alB := b.al.toB
  set muB := b.mu.toB
  have hal_mem : Bmem alB b.alR := Bmem_RatPair_toB b.al
  have hmu_mem : Bmem muB b.muR := Bmem_RatPair_toB b.mu
  have hal0 : 0 < b.alR := by linarith [hb.al_gt_half]
  have hal1 : 0 < 1 - b.alR := by linarith [hb.al_lt_one]
  have hmu0 : 0 < b.muR := hb.mu_pos
  have hlam0 : 0 < b.lamR := lt_trans hb.mu_pos hb.mu_lt_lam
  have hcL_pos : 0 < cL_real := by unfold cL_real; norm_num
  have h4cL_pos : 0 < 4 * cL_real := by positivity
  have hs_pos : 0 < s_real d := s_real_pos hd0 (by linarith [hD.d_le_dh, hD.dh_le])

  set maR := ma.lbOf
  set mbR := mb.ubOf
  set zaR := za.lbOf
  set zbR := zb.ubOf
  set dhR := dhB.ubOf
  have hm_box : maR ≤ m ∧ m ≤ mbR := hBox.1
  have hz_box : zaR ≤ z ∧ z ≤ zbR := hBox.2.1
  have hma_mem : Bmem ma maR := Bmem_lbOf ma
  have hmb_mem : Bmem mb mbR := Bmem_ubOf mb
  have hza_mem : Bmem za zaR := Bmem_lbOf za
  have hzb_mem : Bmem zb zbR := Bmem_ubOf zb
  have hdh_mem : Bmem dhB dhR := Bmem_ubOf dhB

  let mm := B.midPt ma mb
  let zm := B.midPt za zb
  set mmR := mm.mid
  set zmR := zm.mid
  have hmm_mem : Bmem mm mmR := Bmem_mid mm
  have hzm_mem : Bmem zm zmR := Bmem_mid zm
  have hmm_bds : maR ≤ mmR ∧ mmR ≤ mbR := hExM.1.midPt_bounds hExM.2 hm_box.1 hm_box.2
  have hzm_bds : zaR ≤ zmR ∧ zmR ≤ zbR := hExZ.1.midPt_bounds hExZ.2 hz_box.1 hz_box.2

  let hm := B.max (B.sub mb mm) (B.sub mm ma)
  let hz := B.max (B.sub zb zm) (B.sub zm za)
  set hmR := max (mbR - mmR) (mmR - maR)
  set hzR := max (zbR - zmR) (zmR - zaR)
  have hhm_mem : Bmem hm hmR :=
    Bmem_max (Bmem_sub hmb_mem hmm_mem) (Bmem_sub hmm_mem hma_mem)
  have hhz_mem : Bmem hz hzR :=
    Bmem_max (Bmem_sub hzb_mem hzm_mem) (Bmem_sub hzm_mem hza_mem)
  have hm_dist : |m - mmR| ≤ hmR := by
    rw [abs_le]
    exact ⟨by linarith [hm_box.1, le_max_right (mbR - mmR) (mmR - maR)],
           by linarith [hm_box.2, le_max_left (mbR - mmR) (mmR - maR)]⟩
  have hz_dist : |z - zmR| ≤ hzR := by
    rw [abs_le]
    exact ⟨by linarith [hz_box.1, le_max_right (zbR - zmR) (zmR - zaR)],
           by linarith [hz_box.2, le_max_left (zbR - zmR) (zmR - zaR)]⟩

  let p0Lo := B.sub ma (B.div zb B.two)
  let p0Hi := B.sub mb (B.div za B.two)
  let p1Lo := B.add ma (B.div za B.two)
  let p1Hi := B.add mb (B.div zb B.two)
  let wIv  := B.hull p0Lo p1Hi
  set p0LoR := maR - zbR / 2 with hp0LoR_def
  set p0HiR := mbR - zaR / 2 with hp0HiR_def
  set p1LoR := maR + zaR / 2 with hp1LoR_def
  set p1HiR := mbR + zbR / 2 with hp1HiR_def
  have hp0Lo_mem : Bmem p0Lo p0LoR := Bmem_sub hma_mem (Bmem_div hzb_mem Bmem_two)
  have hp0Hi_mem : Bmem p0Hi p0HiR := Bmem_sub hmb_mem (Bmem_div hza_mem Bmem_two)
  have hp1Lo_mem : Bmem p1Lo p1LoR := Bmem_add hma_mem (Bmem_div hza_mem Bmem_two)
  have hp1Hi_mem : Bmem p1Hi p1HiR := Bmem_add hmb_mem (Bmem_div hzb_mem Bmem_two)

  unfold checkReg4aLeaf at hEval
  change (if band (B.pos p0Lo) (band (B.lt p1Hi B.one) (band (B.pos zm) (B.pos dhB))) then _ else false) = true at hEval
  cases hGuard : band (B.pos p0Lo) (band (B.lt p1Hi B.one) (band (B.pos zm) (B.pos dhB))) with
  | false => rw [if_neg (by rw [hGuard]; decide)] at hEval; cases hEval
  | true =>
  rw [if_pos hGuard] at hEval
  obtain ⟨hp0Lo_posB, hG1⟩ := band_eq_true_iff.mp hGuard
  obtain ⟨hp1Hi_ltB, hG2⟩ := band_eq_true_iff.mp hG1
  obtain ⟨hzm_posB, hdh_posB⟩ := band_eq_true_iff.mp hG2

  have hp0Lo_pos : 0 < p0LoR := B.pos_sound hp0Lo_posB hp0Lo_mem
  have hp1Hi_lt  : p1HiR < 1 := B.lt_sound hp1Hi_ltB hp1Hi_mem Bmem_one
  have hzm_pos   : 0 < zmR   := B.pos_sound hzm_posB hzm_mem
  have hdh_pos   : 0 < dhR   := hD.dh_pos
  have hdh_half  : dhR < 1 / 2 := by linarith [hD.dh_le]
  have hzb_pos   : 0 < zbR   := lt_of_lt_of_le hz0 hz_box.2
  have hsum_z_pos : 0 < zaR + zbR := sum_pos_of_midPt_pos hExZ.1 hExZ.2 hzm_pos

  have hp0_order : p0LoR ≤ p0HiR ∧ p0HiR < p1HiR :=
    ⟨by linarith [hm_box.1, hm_box.2, hz_box.1, hz_box.2], by linarith⟩
  have hp1_order : p0LoR < p1LoR ∧ p1LoR ≤ p1HiR :=
    ⟨by linarith, by linarith [hm_box.1, hm_box.2, hz_box.1, hz_box.2]⟩
  have hw_mem : ∀ w, p0LoR ≤ w → w ≤ p1HiR → Bmem wIv w := fun w hw1 hw2 =>
    Bmem_hull hp0Lo_mem hp1Hi_mem ⟨(min_le_left _ _).trans hw1, hw2.trans (le_max_right _ _)⟩

  set p0 := m - z / 2 with hp0_def
  set p1 := m + z / 2 with hp1_def
  have hp0_in : p0LoR ≤ p0 ∧ p0 ≤ p0HiR := ⟨by linarith, by linarith⟩
  have hp1_in : p1LoR ≤ p1 ∧ p1 ≤ p1HiR := ⟨by linarith, by linarith⟩
  have hp01_lt : p0 < p1 := by linarith
  have hD_nn : 0 ≤ D_twoPt p0 p1 d :=
    D_twoPt_nonneg (by linarith) hp01_lt.le (by linarith) hd0.le (by linarith [hD.d_le_dh, hD.dh_le])

  rw [if_neg (by rw [hTag0]; decide)] at hEval
  cases hTag1 : (tag == 1) with
  | false => rw [if_neg (by rw [hTag1]; decide)] at hEval; cases hEval
  | true =>
  rw [if_pos hTag1] at hEval
  -- `tag == 1`: 0th-order fallback
  obtain ⟨kode, hkode_mem, hkode_nn, hkode_le⟩ := hD.mem_KOde
  let m20 :=
    if B.le p1Hi (B.ofRat 1 16) then
      let twS := B.hull (B.sqrt p0Lo) (B.sqrt p1Hi)
      let (pj0, pj1, pj2) := psiJet twS
      let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
        (B.mul (B.sq twS) pj2)) B.four
      B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))
    else
      B.div (B.neg (GJet wIv).2.2).lowerBall B.two
  let sh0 := B.sub B.one (B.div (GDerivPt p1Hi).lowerBall fourL)
  let gWLo := (GValEncl p0Lo p1Hi).lowerBall
  let lb0 := B.div (B.mul (B.div (KOdeArb dlB) B.four) (B.mul m20 gWLo)) (B.sq sh0)
  change band (B.pos m20) (band (B.pos sh0) (band (B.pos gWLo) (B.lt muB lb0))) = true at hEval
  obtain ⟨hm20_posB, hE1⟩ := band_eq_true_iff.mp hEval
  obtain ⟨hsh0_posB, hE2⟩ := band_eq_true_iff.mp hE1
  obtain ⟨hgW_posB, hmu_ltB⟩ := band_eq_true_iff.mp hE2
  clear hEval

  -- 1. `m20` encloses a positive uniform lower bound on `-G''(w) / 2` over `w ∈ [p0LoR, p1HiR]`
  have hm20_sound : ∃ m20R : ℝ, Bmem m20 m20R ∧ 0 < m20R ∧
      ∀ w, p0LoR ≤ w → w ≤ p1HiR → m20R ≤ -deriv (deriv G_kern) w / 2 := by
    have hm20_eq : m20 =
        if B.le p1Hi (B.ofRat 1 16) then
          let twS := B.hull (B.sqrt p0Lo) (B.sqrt p1Hi)
          let (pj0, pj1, pj2) := psiJet twS
          let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
            (B.mul (B.sq twS) pj2)) B.four
          B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))
        else
          B.div (B.neg (GJet wIv).2.2).lowerBall B.two := rfl
    cases h16 : B.le p1Hi (B.ofRat 1 16) with
    | true =>
      rw [hm20_eq, if_pos h16] at hm20_posB ⊢
      have hp1Hi_le16 : p1HiR ≤ 1 / 16 :=
        B.le_sound h16 hp1Hi_mem (by simpa using Bmem_ofRat 1 16)
      let twS := B.hull (B.sqrt p0Lo) (B.sqrt p1Hi)
      change B.pos (m20Corner twS p1Hi) = true at hm20_posB
      change ∃ m20R : ℝ, Bmem (m20Corner twS p1Hi) m20R ∧ 0 < m20R ∧
        ∀ w, p0LoR ≤ w → w ≤ p1HiR → m20R ≤ -deriv (deriv G_kern) w / 2
      obtain ⟨pj0, pj1, pj2, hPj⟩ := exists_triple (psiJet twS)
      rw [m20Corner_eq twS p1Hi pj0 pj1 pj2 hPj] at hm20_posB ⊢
      let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
        (B.mul (B.sq twS) pj2)) B.four
      have hm20Ok : (B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))).ok = true := B.pos_ok hm20_posB
      have hw0dOk : w0d.ok = true := B.lowerBall_ok (B.div_ok hm20Ok).1
      obtain ⟨w0dLo, hw0dLo_mem, hw0dLo_le⟩ := exists_lbOf hw0dOk
      let m20R := w0dLo / (2 * Real.sqrt p1HiR)
      have hm20_mem : Bmem (B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))) m20R :=
        Bmem_div hw0dLo_mem (Bmem_mul Bmem_two (Bmem_sqrt hp1Hi_mem))
      have hm20_pos : 0 < m20R := B.pos_sound hm20_posB hm20_mem
      have hsqHi_pos : 0 < Real.sqrt p1HiR := Real.sqrt_pos.mpr (by linarith)
      have hw0d_pos : 0 < w0dLo := by
        have := mul_pos hm20_pos (show 0 < 2 * Real.sqrt p1HiR by positivity)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      refine ⟨m20R, hm20_mem, hm20_pos, fun w hw1 hw2 => ?_⟩
      set t := Real.sqrt w
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
      have ht_lo : Real.sqrt p0LoR ≤ t := Real.sqrt_le_sqrt hw1
      have ht_hi : t ≤ Real.sqrt p1HiR := Real.sqrt_le_sqrt hw2
      have ht_max : t ≤ 3 / 4 := by
        have : Real.sqrt p1HiR ≤ 1 / 4 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      have htwS_mem : Bmem twS t :=
        Bmem_hull (Bmem_sqrt hp0Lo_mem) (Bmem_sqrt hp1Hi_mem)
          ⟨(min_le_left _ _).trans ht_lo, ht_hi.trans (le_max_right _ _)⟩
      have hpj := psiJet_sound htwS_mem ht_pos.le ht_max
      rw [hPj] at hpj
      obtain ⟨hpj0, hpj1, hpj2⟩ := hpj
      have hw0d_mem : Bmem w0d (w0_kern t) := by
        unfold w0_kern
        exact Bmem_div (Bmem_add (Bmem_add (Bmem_mul Bmem_three hpj0)
          (Bmem_mul (Bmem_mul Bmem_five htwS_mem) hpj1))
          (Bmem_mul (Bmem_sq htwS_mem) hpj2)) Bmem_four
      have hw0_lb : w0dLo ≤ w0_kern t := hw0dLo_le _ hw0d_mem
      have htsq : t ^ 2 = w := Real.sq_sqrt (by linarith)
      have hcorner := (G_deriv_corner_zero ht_pos ht_max).2.1
      rw [htsq] at hcorner
      have hneg_eq : -deriv (deriv G_kern) w / 2 = w0_kern t / (2 * t) := by
        rw [hcorner]; ring
      rw [hneg_eq]
      dsimp only [m20R]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul hw0_lb (by linarith) (by positivity) (hw0d_pos.le.trans hw0_lb)
    | false =>
      have h16' : ¬ (B.le p1Hi (B.ofRat 1 16) = true) := by rw [h16]; decide
      rw [hm20_eq, if_neg h16'] at hm20_posB ⊢
      let negGpp := B.neg (GJet wIv).2.2
      have hm20Ok : (B.div negGpp.lowerBall B.two).ok = true := B.pos_ok hm20_posB
      have hnegOk : negGpp.ok = true := B.lowerBall_ok (B.div_ok hm20Ok).1
      obtain ⟨negLo, hnegLo_mem, hnegLo_le⟩ := exists_lbOf hnegOk
      let m20R := negLo / 2
      have hm20_mem : Bmem (B.div negGpp.lowerBall B.two) m20R :=
        Bmem_div hnegLo_mem Bmem_two
      have hm20_pos : 0 < m20R := B.pos_sound hm20_posB hm20_mem
      refine ⟨m20R, hm20_mem, hm20_pos, fun w hw1 hw2 => ?_⟩
      have hmem_w : Bmem negGpp (-deriv (deriv G_kern) w) :=
        Bmem_neg (Bmem_GJet_d2 (hw_mem w hw1 hw2) (by linarith) (by linarith))
      have hlb := hnegLo_le _ hmem_w
      dsimp only [m20R]; linarith

  obtain ⟨m20R, hm20_mem, hm20_pos, hm20_bnd⟩ := hm20_sound

  -- 2. Apply `symm_diff_eq_deriv2` at `(m, z, d)` to bound `D_twoPt p0 p1 d` from below
  have hD_lb : d * (1 - d) * z ^ 2 * m20R ≤ D_twoPt p0 p1 d := by
    obtain ⟨ξ, hξ1, hξ2, heq⟩ := symm_diff_eq_deriv2 hz0 hd0 (by linarith [hD.d_le_dh, hD.dh_le])
      hp0_in.1 hp1_in.2
      (fun x hx1 hx2 => hasDerivAt_G_kern (by linarith) (by linarith))
      (fun x hx1 hx2 => hasDerivAt_G_d1 (by linarith) (by linarith))
    have ha1 : m - (1 / 2 - d) * z = p0 + d * (p1 - p0) := by unfold p0 p1; ring
    have ha2 : m + (1 / 2 - d) * z = p1 - d * (p1 - p0) := by unfold p0 p1; ring
    rw [ha1, ha2] at heq
    have hD_eq : D_twoPt p0 p1 d = d * (1 - d) * z ^ 2 * (-deriv (deriv G_kern) ξ / 2) := by
      have hdz_ne : (2 * d * z ^ 2 : ℝ) ≠ 0 := by positivity
      rw [div_eq_iff hdz_ne] at heq
      unfold D_twoPt
      change (G_kern (p0 + d * (p1 - p0)) + G_kern (p1 - d * (p1 - p0)) -
        G_kern (m - z / 2) - G_kern (m + z / 2)) / 2 = _
      linarith
    rw [hD_eq]
    exact mul_le_mul_of_nonneg_left (hm20_bnd ξ hξ1 hξ2)
      (mul_nonneg (mul_nonneg hd0.le (by linarith [hD.d_le_dh, hD.dh_le])) (sq_nonneg z))

  -- 3. `sh0` bounds `sh_twoPt p0 p1 / z` from above
  have hgpHi_ok : (GDerivPt p1Hi).ok = true :=
    B.lowerBall_ok (B.div_ok (B.sub_ok (B.pos_ok hsh0_posB)).2).1
  obtain ⟨gpHiLo, hgpHiLo_mem, hgpHiLo_le⟩ := exists_lbOf hgpHi_ok
  set sh0R := 1 - gpHiLo / (4 * cL_real) with hsh0R_def
  have hsh0_mem : Bmem sh0 sh0R :=
    Bmem_sub Bmem_one (Bmem_div hgpHiLo_mem Bmem_fourL)
  have hsh0_pos : 0 < sh0R := B.pos_sound hsh0_posB hsh0_mem
  have hsh_div_le : 0 ≤ sh_twoPt p0 p1 / z ∧ sh_twoPt p0 p1 / z ≤ sh0R := by
    have hfSh_mono := fSh_real_strictMonoOn (a := p0) (b := p1)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hp01_lt
    have hsh_nn : 0 ≤ sh_twoPt p0 p1 / z := div_nonneg (by unfold sh_twoPt; linarith) hz0.le
    refine ⟨hsh_nn, ?_⟩
    have hG_cont : ContinuousOn G_kern (Set.Icc p0 p1) := fun x hx =>
      (hasDerivAt_G_kern (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G_kern (deriv G_kern) hp01_lt hG_cont
      (fun x hx => hasDerivAt_G_kern (by linarith [hx.1]) (by linarith [hx.2]))
    have hlen : p1 - p0 = z := by unfold p0 p1; ring
    rw [hlen] at hslope
    have hsh_eq : sh_twoPt p0 p1 / z = 1 - deriv G_kern ξ / (4 * cL_real) := by
      have hdiff : G_kern p1 - G_kern p0 = deriv G_kern ξ * z := by
        rw [hslope, div_mul_cancel₀ _ hz0.ne']
      have hnum : sh_twoPt p0 p1 = z - (G_kern p1 - G_kern p0) / (4 * cL_real) := by
        have : sh_twoPt p0 p1 = (p1 - p0) - (G_kern p1 - G_kern p0) / (4 * cL_real) := by
          unfold sh_twoPt fSh_real; ring
        rwa [hlen] at this
      rw [hnum, hdiff, div_eq_iff hz0.ne']
      ring
    have hgpHi_mem := Bmem_GDerivPt hp1Hi_mem (by linarith) hp1Hi_lt
    have hgpHi_lb : gpHiLo ≤ G_deriv1 p1HiR := hgpHiLo_le _ hgpHi_mem
    have hanti : G_deriv1 p1HiR ≤ deriv G_kern ξ := by
      rw [← G_deriv1_eq_deriv (by linarith [hξ.1])]
      exact G_deriv1_strictAntiOn.antitoneOn
        ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ ⟨by linarith, hp1Hi_lt⟩ (by linarith [hξ.2])
    rw [hsh_eq, hsh0R_def]
    have := div_le_div_of_nonneg_right (hgpHi_lb.trans hanti) h4cL_pos.le
    linarith

  -- 4. `gWLo` bounds `Spair_twoPt b.alR p0 p1` from below
  have hgW_ok : (GValEncl p0Lo p1Hi).ok = true := B.lowerBall_ok (B.pos_ok hgW_posB)
  obtain ⟨gWR, hgW_mem, hgW_le⟩ := exists_lbOf hgW_ok
  have hgW_pos : 0 < gWR := B.pos_sound hgW_posB hgW_mem
  have hSp_lb : gWR ≤ Spair_twoPt b.alR p0 p1 := by
    have hg0_mem := Bmem_GValEncl hp0Lo_mem hp1Hi_mem (by linarith) (by linarith)
      ⟨hp0_in.1, hp0_in.2.trans hp0_order.2.le⟩
    have hg1_mem := Bmem_GValEncl hp0Lo_mem hp1Hi_mem (by linarith) (by linarith)
      ⟨hp1_order.1.le.trans hp1_in.1, hp1_in.2⟩
    have hg0_lb : gWR ≤ G_kern p0 := hgW_le _ hg0_mem
    have hg1_lb : gWR ≤ G_kern p1 := hgW_le _ hg1_mem
    unfold Spair_twoPt
    calc gWR = b.alR * gWR + (1 - b.alR) * gWR := by ring
      _ ≤ b.alR * G_kern p1 + (1 - b.alR) * G_kern p0 :=
        add_le_add (mul_le_mul_of_nonneg_left hg1_lb hal0.le)
          (mul_le_mul_of_nonneg_left hg0_lb hal1.le)

  -- 5. Combine with `B.lt muB lb0 = true`
  have hlb0_mem : Bmem lb0 (((kode / 4) * (m20R * gWR)) / sh0R ^ 2) :=
    Bmem_div (Bmem_mul (Bmem_div hkode_mem Bmem_four) (Bmem_mul hm20_mem hgW_mem))
      (Bmem_sq hsh0_mem)
  have hmu_lt : b.muR < ((kode / 4) * (m20R * gWR)) / sh0R ^ 2 :=
    B.lt_sound hmu_ltB hmu_mem hlb0_mem
  refine ⟨hD_nn, ?_⟩
  have hsh_sq : (sh_twoPt p0 p1 / z) ^ 2 ≤ sh0R ^ 2 :=
    pow_le_pow_left₀ hsh_div_le.1 hsh_div_le.2 2
  have h1 : b.muR * (sh_twoPt p0 p1 / z) ^ 2 ≤ (kode / 4) * (m20R * gWR) := by
    have hlt' := (lt_div_iff₀ (sq_pos_of_pos hsh0_pos)).mp hmu_lt
    exact (mul_le_mul_of_nonneg_left hsh_sq hmu0.le).trans hlt'.le
  have hsz_pos : 0 < (s_real d) ^ 2 * z ^ 2 := by positivity
  have h2 : b.muR * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 ≤
      ((kode / 4) * (m20R * gWR)) * ((s_real d) ^ 2 * z ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right h1 hsz_pos.le
    have hlhs : b.muR * (sh_twoPt p0 p1 / z) ^ 2 * ((s_real d) ^ 2 * z ^ 2) =
        b.muR * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 := by field_simp [hz0.ne']
    rwa [hlhs] at hmul
  have h3 : ((kode / 4) * (m20R * gWR)) * ((s_real d) ^ 2 * z ^ 2) ≤
      D_twoPt p0 p1 d * Spair_twoPt b.alR p0 p1 := by
    have hk_s : (kode / 4) * (s_real d) ^ 2 ≤ d * (1 - d) := by
      have := mul_le_mul_of_nonneg_right hkode_le (sq_nonneg (s_real d))
      have eq : 4 * d * (1 - d) / (s_real d) ^ 2 * (s_real d) ^ 2 = 4 * d * (1 - d) := by
        field_simp [hs_pos.ne']
      linarith
    have hmk : ((kode / 4) * (m20R * gWR)) * ((s_real d) ^ 2 * z ^ 2) =
        (((kode / 4) * (s_real d) ^ 2) * z ^ 2 * m20R) * gWR := by ring
    rw [hmk]
    have h4 : ((kode / 4) * (s_real d) ^ 2) * z ^ 2 * m20R ≤ D_twoPt p0 p1 d := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_s (sq_nonneg z)) hm20_pos.le
      exact this.trans hD_lb
    exact mul_le_mul h4 hSp_lb hgW_pos.le hD_nn
  have hextra : 0 ≤ D_twoPt p0 p1 d * (b.lamR * D_twoPt p0 p1 d) := by positivity
  linarith [show D_twoPt p0 p1 d * (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d) =
    D_twoPt p0 p1 d * Spair_twoPt b.alR p0 p1 + D_twoPt p0 p1 d * (b.lamR * D_twoPt p0 p1 d) by ring]

end YuHalf.Check2

theorem solution {b : BandSpec} (hb : b.Valid)
    {ma mb za zb dlB dhB : B} {tag : Nat} {m z d : ℝ}
    (hd0 : 0 < d) (hz0 : 0 < z)
    (hExM : ExactPt ma ∧ ExactPt mb)
    (hExZ : ExactPt za ∧ ExactPt zb)
    (hD : LeafDBounds dlB dhB d)
    (hEval : checkReg4aLeaf b.al.toB b.mu.toB ma mb za zb dlB dhB tag = true)
    (hTag0 : (tag == 0) = false)
    (hBox : Box3 ma mb za zb dlB dhB m z d) :
    TwoPtIneq b.alR b.muR b.lamR (m - z / 2) (m + z / 2) d := YuHalf.Check2.checkReg4aLeaf_fallback hb hd0 hz0 hExM hExZ hD hEval hTag0 hBox
