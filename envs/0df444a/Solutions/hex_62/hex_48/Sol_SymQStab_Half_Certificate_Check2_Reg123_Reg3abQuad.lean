-- Prove2me | solution 1 for SymQStab.Half.Certificate.Check2_Reg123_Reg3abQuad
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:00:50.583879+00:00
-- url     : https://prove2.me/submissions/bb180c6c-aaeb-4b6f-8bdb-90373f408440


/-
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
private theorem B.ok_add : (∀ (a b : B), (B.add a b).ok = band a.ok b.ok) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.ok_div : (∀ {a b : B} (h : (B.div a b).ok = true), a.ok = true ∧ b.ok = true ∧ B.invV b = true) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.ok_lowerBall : (∀ (a : B), a.lowerBall.ok = a.ok) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.ok_lt : (∀ {a b : B} (h : B.lt a b = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.ok_min : (∀ (a b : B), (B.min a b).ok = band a.ok b.ok) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.ok_mul : (∀ {a b : B} (h : (B.mul a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.ok_nonneg : (∀ {a : B} (h : B.nonneg a = true), a.ok = true) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.ok_pos : (∀ {a : B} (h : B.pos a = true), a.ok = true) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.ok_sqrt : (∀ {a : B} (h : (B.sqrt a).ok = true), a.ok = true ∧ B.sqrtV a = true) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.ok_sqrtNonneg : (∀ {a : B} (h : (B.sqrtNonneg a).ok = true), a.ok = true ∧ B.sqrtNonnegV a = true) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.ok_sub : (∀ (a b : B), (B.sub a b).ok = band a.ok b.ok) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.ok_upperBall : (∀ (a : B), a.upperBall.ok = a.ok) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact.bmem_mid : (∀ {a : B} (h : BExact a), Bmem a a.mid) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact.ubOf_eq : (∀ {a : B} (h : BExact a), a.ubOf = a.mid) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact.upperBall : (∀ {a : B} (hok : a.ok = true), BExact a.upperBall) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact_1024 : (BExact (B.ofInt 1024)) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact_delta1 : (BExact delta1) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact_pMid : (BExact pMid) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact_zero : (BExact B.zero) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BandSpec_dEndpoints : (∀ {b : BandSpec} (hb : b.Valid), BExact b.dLo.toB.lowerBall ∧
    BExact b.dHi.toB.upperBall ∧
    b.dLo.toB.lowerBall.mid ≤ b.dLoR ∧
    b.dHiR ≤ b.dHi.toB.upperBall.mid ∧
    b.dHi.toB.upperBall.mid < 1 / 16 ∧
    (0 ≤ b.dLo.toB.lowerBall.mid ∨ b.dLo.toB.lowerBall.M = B.cO - 1)) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bmem_ubOf : (∀ (a : B), Bmem a a.ubOf) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.1
private theorem C2Cover_sound_exact : (∀ {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {a0 b0 a1 b1 a2 b2 : B}
    (hCov : C2Cover leafFn a0 b0 a1 b1 a2 b2)
    (hEx : BExact a0 ∧ BExact b0 ∧ BExact a1 ∧ BExact b1 ∧ BExact a2 ∧ BExact b2)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag u0 u1 u2,
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      ExactSubBox a0 b0 a1 b1 a2 b2 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2), ∀ u0 u1 u2,
      (a0.mid ≤ u0 ∧ u0 ≤ b0.mid) →
      (a1.mid ≤ u1 ∧ u1 ≤ b1.mid) →
      (a2.mid ≤ u2 ∧ u2 ≤ b2.mid) →
      P u0 u1 u2) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem D_twoPt_four_term_eq : (∀ {p0 p1 d : ℝ}, let v := 1 - p1
    let z := p1 - p0
    D_twoPt p0 p1 d =
      2 * (Real.sqrt (v + d * z) - Real.sqrt v) -
      2 * (Real.sqrt p1 - Real.sqrt (p1 - d * z)) -
      (G_kern (v + d * z) - G_kern v) / 2 +
      (G_kern (p0 + d * z) - G_kern p0) / 2) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem D_twoPt_nonneg : (∀ {p0 p1 d : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1), 0 ≤ D_twoPt p0 p1 d) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.2.2.2.2.1
private theorem G_deriv1_eq_deriv : (∀ {p : ℝ} (hp0 : 0 < p), G_deriv1 p = deriv G_kern p) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.1
private theorem G_deriv1_le_fourL : (∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1), G_deriv1 p ≤ 4 * cL_real) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.1
private theorem G_kern_hasDerivAt : (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt G_kern (deriv G_kern p) p) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.1
private theorem cL_real_pos : (0 < cL_real) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.1
private theorem dOverS2Arb_subbox_bound : (∀ {b : BandSpec} (hb : b.Valid) {dlS : B} {d : ℝ}
    (hdlEx : BExact dlS) (hdlLo : b.dLo.toB.lowerBall.mid ≤ dlS.mid)
    (hdlD : dlS.mid ≤ d) (hd0 : 0 < d) (hd1 : d ≤ 1 / 16), ∃ ds2_val : ℝ, Bmem (dOverS2Arb dlS) ds2_val ∧ 1 / 4 ≤ ds2_val ∧ ds2_val ≤ dOverS2_real d) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem fastCD0_props : (0 < fastCD0.w0Lo.lbOf ∧
    0 < fastCD0.phi1Hi.ubOf ∧
    0 < fastCD0.psiHi.ubOf ∧
    0 < fastCD0.cgHi.ubOf ∧
    0 < 4 * cL_real - (1 / 16) * fastCD0.psiHi.ubOf ∧
    fastCD0.cgHi.ubOf * (1 / 8) < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), fastCD0.w0Lo.lbOf ≤ w0_kern t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), w0_kern t ≤ fastCD0.w0Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), phi1_kern t ≤ fastCD0.phi1Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), psi_kern t ≤ fastCD0.psiHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), cg_kern t ≤ fastCD0.cgHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), fastCD0.cqLo.lbOf ≤ cq_kern t)) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem four_cL_real_pos : (0 < 4 * cL_real) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.1
private theorem mid_1024 : ((B.ofInt 1024).mid = 1024) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem mid_delta1 : (delta1.mid = 1 / 256) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem mid_pMid : (pMid.mid = 1 / 2) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem mid_zero : (B.zero.mid = 0) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem mvt_hasDerivAt_Ioo : (∀ {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hder : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x), ∃ c ∈ Set.Ioo a b, f b - f a = f' c * (b - a)) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.2.2.1
private theorem sh_twoPt_nonneg : (∀ {p0 p1 : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1), 0 ≤ sh_twoPt p0 p1) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.2.2.2.2.2.1
end YuHalf.Check2

namespace YuHalf.Kernel
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check0Eval
private theorem Bmem_GDerivPt : (∀ {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p < 1), Bmem (GDerivPt pB) (G_deriv1 p)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bmem_GValEncl : (∀ {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi ≤ 1) (hp : pLo ≤ p ∧ p ≤ pHi), Bmem (GValEncl pLoB pHiB) (G_kern p)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem G_deriv1_strictAntiOn : (StrictAntiOn G_deriv1 (Set.Ico 0 1)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.1
private theorem G_kern_continuousOn : (ContinuousOn G_kern (Set.Icc 0 1)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.1
private theorem G_kern_nonneg : (∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1), 0 ≤ G_kern p) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.1
private theorem fSh_real_strictMonoOn : (StrictMonoOn fSh_real (Set.Icc 0 1)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.1
private theorem ok_of_add_left : (∀ {a b : B} (h : (B.add a b).ok = true), a.ok = true) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok_of_add_right : (∀ {a b : B} (h : (B.add a b).ok = true), b.ok = true) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
end YuHalf.Kernel

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

/-! ## Local Ball Helpers -/

private theorem ok_of_add_left {a b : B} (h : (B.add a b).ok = true) : a.ok = true := by
  rw [B.ok_add, band_eq_true_iff] at h; exact h.1

private theorem ok_of_add_right {a b : B} (h : (B.add a b).ok = true) : b.ok = true := by
  rw [B.ok_add, band_eq_true_iff] at h; exact h.2

private theorem ok_of_sub_left {a b : B} (h : (B.sub a b).ok = true) : a.ok = true := by
  rw [B.ok_sub, band_eq_true_iff] at h; exact h.1

private theorem ok_of_sub_right {a b : B} (h : (B.sub a b).ok = true) : b.ok = true := by
  rw [B.ok_sub, band_eq_true_iff] at h; exact h.2

private theorem lt_one_of_GDerivPt_ok {pB : B} {p : ℝ} (hp : Bmem pB p)
    (hok : (GDerivPt pB).ok = true) : p < 1 := by
  unfold GDerivPt at hok
  by_cases heq : B.exactEq pB B.zero = true
  · have hp0 : p = 0 := B.exactEq_sound heq hp Bmem_zero
    linarith only [hp0]
  · rw [if_neg heq] at hok
    by_cases hle : B.le pB (B.ofRat 1 16) = true
    · have hp16 : p ≤ 1 / 16 := B.le_sound hle hp (by simpa using Bmem_ofRat 1 16)
      linarith only [hp16]
    · rw [if_neg hle] at hok
      unfold GJet GTaylor2 Jet2.mul Jet2.scale Jet2.addConst Jet2.add Jet2.sqrt Jet2.var at hok
      dsimp only at hok
      have h1 := (B.ok_mul (ok_of_add_left hok)).1
      have h2 := ok_of_add_right (ok_of_add_right (B.ok_mul h1).2)
      obtain ⟨hsub_ok, hsqrtV⟩ := B.ok_sqrt h2
      have hpos : 0 < 1 - p := pos_of_sqrtV hsqrtV ((Bmem_sub Bmem_one hp) hsub_ok)
      linarith only [hpos]

/-! ## Shared Quadratic Assembly Lemma (Used for Both `x = √d` in 3a and `x = √v` in 3b) -/

private theorem quad_twoPt_combine
    {al mu lam p0 p1 d ds2_val aD bD aT bT aSh bSh x xHi D_sc T_sc y : ℝ}
    (hd0 : 0 < d) (hd2 : d ≤ 1 / 2)
    (hmu : 0 < mu) (_hds2_pos : 0 < ds2_val) (hds2_le : ds2_val ≤ dOverS2_real d)
    (hx_hi : x ≤ xHi)
    (hbD_nn : 0 ≤ bD) (hD_hi_pos : 0 < aD - bD * xHi)
    (hbT_nn : 0 ≤ bT) (hT_hi_nn : 0 ≤ aT - bT * xHi)
    (_hbSh_nn : 0 ≤ bSh) (_hSh_hi_pos : 0 < aSh - bSh * xHi)
    (hD_lin : aD - bD * x ≤ D_sc)
    (hT_lin : aT - bT * x ≤ T_sc)
    (hsh_nn : 0 ≤ sh_twoPt p0 p1)
    (hsh_lin : sh_twoPt p0 p1 ≤ aSh - bSh * x)
    (hscale : d * (D_sc * T_sc) ≤ D_twoPt p0 p1 d * (Spair_twoPt al p0 p1 + lam * D_twoPt p0 p1 d))
    (hy_pos : 0 < y)
    (hy_le : y ≤ (ds2_val * (aD * aT) - mu * aSh ^ 2) +
                 (-(ds2_val * (aD * bT + bD * aT)) + (2 * mu) * (aSh * bSh)) * x +
                 (ds2_val * (bD * bT) - mu * bSh ^ 2) * x ^ 2) :
    mu * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 ≤
      D_twoPt p0 p1 d * (Spair_twoPt al p0 p1 + lam * D_twoPt p0 p1 d) := by
  have hs_pos : 0 < s_real d := s_real_pos hd0 hd2
  have hs2_pos : 0 < (s_real d) ^ 2 := pow_pos hs_pos 2
  have hds2_eq : dOverS2_real d = d / (s_real d) ^ 2 := dOverS2_real_eq hd0 hd2
  have hds2_le' : ds2_val ≤ d / (s_real d) ^ 2 := hds2_eq ▸ hds2_le
  have hD_x_pos : 0 < aD - bD * x := by
    have hbx : bD * x ≤ bD * xHi := mul_le_mul_of_nonneg_left hx_hi hbD_nn
    linarith only [hD_hi_pos, hbx]
  have hT_x_nn : 0 ≤ aT - bT * x := by
    have hbx : bT * x ≤ bT * xHi := mul_le_mul_of_nonneg_left hx_hi hbT_nn
    linarith only [hT_hi_nn, hbx]
  have hprod_le : (aD - bD * x) * (aT - bT * x) ≤ D_sc * T_sc :=
    mul_le_mul hD_lin hT_lin hT_x_nn (hD_x_pos.le.trans hD_lin)
  have hds2_prod : ds2_val * ((aD - bD * x) * (aT - bT * x)) ≤
      (d / (s_real d) ^ 2) * (D_sc * T_sc) :=
    mul_le_mul hds2_le' hprod_le (mul_nonneg hD_x_pos.le hT_x_nn)
      (div_nonneg hd0.le hs2_pos.le)
  have hsh2_le : (sh_twoPt p0 p1) ^ 2 ≤ (aSh - bSh * x) ^ 2 :=
    pow_le_pow_left₀ hsh_nn hsh_lin 2
  have hmu_sh2 : mu * (sh_twoPt p0 p1) ^ 2 ≤ mu * (aSh - bSh * x) ^ 2 :=
    mul_le_mul_of_nonneg_left hsh2_le hmu.le
  have hpoly_id :
      (ds2_val * (aD * aT) - mu * aSh ^ 2) +
      (-(ds2_val * (aD * bT + bD * aT)) + (2 * mu) * (aSh * bSh)) * x +
      (ds2_val * (bD * bT) - mu * bSh ^ 2) * x ^ 2 =
      ds2_val * ((aD - bD * x) * (aT - bT * x)) - mu * (aSh - bSh * x) ^ 2 := by ring
  rw [hpoly_id] at hy_le
  have hlt : mu * (sh_twoPt p0 p1) ^ 2 ≤ (d / (s_real d) ^ 2) * (D_sc * T_sc) := by
    linarith only [hy_pos, hy_le, hds2_prod, hmu_sh2]
  have hmul_s2 := mul_le_mul_of_nonneg_right hlt hs2_pos.le
  have hlhs : mu * (sh_twoPt p0 p1) ^ 2 * (s_real d) ^ 2 =
      mu * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 := by ring
  have hrhs : (d / (s_real d) ^ 2) * (D_sc * T_sc) * (s_real d) ^ 2 = d * (D_sc * T_sc) := by
    have hs2_ne := hs2_pos.ne'
    field_simp [hs2_ne]
  rw [hlhs, hrhs] at hmul_s2
  exact hmul_s2.trans hscale

/-! ## Shared Analytic Helpers for Remainder Terms of `D_twoPt`, `Spair_twoPt`, and `sh_twoPt` -/

/-- Bounds Terms 2, 3, 4 of `D_twoPt_four_term_eq` before scaling by `√d` or `d / √v`. -/
private theorem reg3ab_D_rem_terms_lower
    {p0 p1 d dh p0b p1Lo zHi cSqrtHi gpLo : ℝ}
    (hp0_nn : 0 ≤ p0) (hp0_hi : p0 ≤ p0b) (hp01 : p0 < p1) (hp1_lo : p1Lo ≤ p1) (hp1_le1 : p1 ≤ 1)
    (hd0 : 0 < d) (hd_dh : d ≤ dh)
    (hz_hi : p1 - p0 ≤ zHi)
    (hp1d_pos : 0 < p1Lo - dh * zHi)
    (hp0d_lt1 : p0b + dh * zHi < 1)
    (hcSqrt : 4 / (Real.sqrt p1Lo + Real.sqrt (p1Lo - dh * zHi)) ≤ cSqrtHi)
    (hgpLo : gpLo ≤ G_deriv1 (p0b + dh * zHi)) :
    -(((zHi / 2) * ((4 * cL_real + cSqrtHi) - gpLo)) * d) ≤
      -(2 * (Real.sqrt p1 - Real.sqrt (p1 - d * (p1 - p0)))) -
      (G_kern ((1 - p1) + d * (p1 - p0)) - G_kern (1 - p1)) / 2 +
      (G_kern (p0 + d * (p1 - p0)) - G_kern p0) / 2 := by
  set v := 1 - p1
  set z := p1 - p0
  have hz_pos : 0 < z := sub_pos.mpr hp01
  have hdz_pos : 0 < d * z := mul_pos hd0 hz_pos
  have hdz_le : d * z ≤ dh * zHi :=
    mul_le_mul hd_dh hz_hi hz_pos.le (hd0.le.trans hd_dh)
  have hp1_sub_ge : p1Lo - dh * zHi ≤ p1 - d * z := by linarith only [hp1_lo, hdz_le]
  have hp1_sub_pos : 0 < p1 - d * z := lt_of_lt_of_le hp1d_pos hp1_sub_ge
  have hp1Lo_pos : 0 < p1Lo := by
    have hdhz_nn : 0 ≤ dh * zHi := hdz_pos.le.trans hdz_le
    linarith only [hp1d_pos, hdhz_nn]
  have hp1_pos : 0 < p1 := lt_of_lt_of_le hp1Lo_pos hp1_lo
  -- 1. Bound `2 * (√p1 - √(p1 - d * z))`
  have hden_lo_pos : 0 < Real.sqrt p1Lo + Real.sqrt (p1Lo - dh * zHi) :=
    add_pos (Real.sqrt_pos.mpr hp1Lo_pos) (Real.sqrt_pos.mpr hp1d_pos)
  have hden_le : Real.sqrt p1Lo + Real.sqrt (p1Lo - dh * zHi) ≤
      Real.sqrt p1 + Real.sqrt (p1 - d * z) :=
    add_le_add (Real.sqrt_le_sqrt hp1_lo) (Real.sqrt_le_sqrt hp1_sub_ge)
  have hden_pos : 0 < Real.sqrt p1 + Real.sqrt (p1 - d * z) := lt_of_lt_of_le hden_lo_pos hden_le
  have h4div_le : 4 / (Real.sqrt p1 + Real.sqrt (p1 - d * z)) ≤ cSqrtHi :=
    (div_le_div_of_nonneg_left (by norm_num) hden_lo_pos hden_le).trans hcSqrt
  have hcSqrt_pos : 0 < cSqrtHi :=
    lt_of_lt_of_le (div_pos (by norm_num) hden_lo_pos) hcSqrt
  have hsqrt_diff : 2 * (Real.sqrt p1 - Real.sqrt (p1 - d * z)) =
      ((z / 2) * (4 / (Real.sqrt p1 + Real.sqrt (p1 - d * z)))) * d := by
    have hconj : (Real.sqrt p1 - Real.sqrt (p1 - d * z)) *
        (Real.sqrt p1 + Real.sqrt (p1 - d * z)) = d * z := by
      have s1 := Real.sq_sqrt hp1_pos.le
      have s2 := Real.sq_sqrt hp1_sub_pos.le
      nlinarith only [s1, s2]
    have hne := hden_pos.ne'
    calc 2 * (Real.sqrt p1 - Real.sqrt (p1 - d * z))
        = (2 * ((Real.sqrt p1 - Real.sqrt (p1 - d * z)) *
            (Real.sqrt p1 + Real.sqrt (p1 - d * z)))) /
          (Real.sqrt p1 + Real.sqrt (p1 - d * z)) := by
            rw [mul_div_assoc, mul_div_cancel_right₀ _ hne]
      _ = (2 * (d * z)) / (Real.sqrt p1 + Real.sqrt (p1 - d * z)) := by rw [hconj]
      _ = ((z / 2) * (4 / (Real.sqrt p1 + Real.sqrt (p1 - d * z)))) * d := by ring
  have hterm2 : 2 * (Real.sqrt p1 - Real.sqrt (p1 - d * z)) ≤ ((z / 2) * cSqrtHi) * d := by
    rw [hsqrt_diff]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4div_le (div_nonneg hz_pos.le two_pos.le)) hd0.le
  -- 2. Bound `(G_kern (v + d * z) - G_kern v) / 2 ≤ ((z / 2) * (4 * cL_real)) * d`
  have hv_nn : 0 ≤ v := by change 0 ≤ 1 - p1; linarith only [hp1_le1]
  have hvdz_lt1 : v + d * z < 1 := by change (1 - p1) + d * z < 1; linarith only [hp1_sub_pos]
  have hterm3 : (G_kern (v + d * z) - G_kern v) / 2 ≤ ((z / 2) * (4 * cL_real)) * d := by
    have hlt_v : v < v + d * z := by linarith only [hdz_pos]
    have hsub_v : Set.Icc v (v + d * z) ⊆ Set.Icc 0 1 := fun u hu =>
      ⟨hv_nn.trans hu.1, hu.2.trans hvdz_lt1.le⟩
    obtain ⟨ξ, hξ, hmvt⟩ := mvt_hasDerivAt_Ioo hlt_v (G_kern_continuousOn.mono hsub_v)
      (fun u hu => G_kern_hasDerivAt (lt_of_le_of_lt hv_nn hu.1) (lt_of_lt_of_le hu.2 hvdz_lt1.le))
    have hξ_pos : 0 < ξ := lt_of_le_of_lt hv_nn hξ.1
    have hξ_lt1 : ξ < 1 := lt_of_lt_of_le hξ.2 hvdz_lt1.le
    have hder_le : deriv G_kern ξ ≤ 4 * cL_real := by
      rw [← G_deriv1_eq_deriv hξ_pos]; exact G_deriv1_le_fourL hξ_pos.le hξ_lt1
    have hdiff_eq : (v + d * z) - v = d * z := by ring
    rw [hdiff_eq] at hmvt
    have hle : G_kern (v + d * z) - G_kern v ≤ (4 * cL_real) * (d * z) := by
      rw [hmvt]; exact mul_le_mul_of_nonneg_right hder_le hdz_pos.le
    linarith only [hle]
  -- 3. Bound `((z / 2) * gpLo) * d ≤ (G_kern (p0 + d * z) - G_kern p0) / 2`
  have hp0dz_le : p0 + d * z ≤ p0b + dh * zHi := add_le_add hp0_hi hdz_le
  have hp0dz_lt1 : p0 + d * z < 1 := lt_of_le_of_lt hp0dz_le hp0d_lt1
  have hterm4 : ((z / 2) * gpLo) * d ≤ (G_kern (p0 + d * z) - G_kern p0) / 2 := by
    have hlt_p0 : p0 < p0 + d * z := by linarith only [hdz_pos]
    have hsub_p0 : Set.Icc p0 (p0 + d * z) ⊆ Set.Icc 0 1 := fun u hu =>
      ⟨hp0_nn.trans hu.1, hu.2.trans hp0dz_lt1.le⟩
    obtain ⟨ξ, hξ, hmvt⟩ := mvt_hasDerivAt_Ioo hlt_p0 (G_kern_continuousOn.mono hsub_p0)
      (fun u hu => G_kern_hasDerivAt (lt_of_le_of_lt hp0_nn hu.1) (lt_of_lt_of_le hu.2 hp0dz_lt1.le))
    have hξ_pos : 0 < ξ := lt_of_le_of_lt hp0_nn hξ.1
    have hξ_le_hi : ξ ≤ p0b + dh * zHi := hξ.2.le.trans hp0dz_le
    have hgp_le_ξ : gpLo ≤ deriv G_kern ξ := by
      rw [← G_deriv1_eq_deriv hξ_pos]
      exact hgpLo.trans (G_deriv1_strictAntiOn.antitoneOn
        ⟨hξ_pos.le, lt_of_le_of_lt hξ_le_hi hp0d_lt1⟩
        ⟨hξ_pos.le.trans hξ_le_hi, hp0d_lt1⟩ hξ_le_hi)
    have hdiff_eq : (p0 + d * z) - p0 = d * z := by ring
    rw [hdiff_eq] at hmvt
    have hge : gpLo * (d * z) ≤ G_kern (p0 + d * z) - G_kern p0 := by
      rw [hmvt]; exact mul_le_mul_of_nonneg_right hgp_le_ξ hdz_pos.le
    linarith only [hge]
  -- 4. Monotonicity in `z ≤ zHi` since `4 * cL_real + cSqrtHi - gpLo > 0`
  have hgp_le_4L : gpLo ≤ 4 * cL_real :=
    hgpLo.trans (G_deriv1_le_fourL (by linarith only [hp0_nn, hp0_hi, hdz_pos, hdz_le]) hp0d_lt1)
  have hcoef_pos : 0 < (4 * cL_real + cSqrtHi) - gpLo := by linarith only [hcSqrt_pos, hgp_le_4L]
  have hz_step : ((z / 2) * ((4 * cL_real + cSqrtHi) - gpLo)) * d ≤
      ((zHi / 2) * ((4 * cL_real + cSqrtHi) - gpLo)) * d :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz_hi two_pos.le) hcoef_pos.le) hd0.le
  linarith only [hterm2, hterm3, hterm4, hz_step]

/-- Corner expansion lower bound `4 * √v * (1 - cg_hi * √v) ≤ G_kern (1 - v)` on `v ∈ [0, 1/256]`. -/
private theorem G_kern_one_sub_v_lower {v cg_hi : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 256)
    (hcg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), cg_kern t ≤ cg_hi) :
    let sv := Real.sqrt v
    4 * sv * (1 - cg_hi * sv) ≤ G_kern (1 - v) := by
  intro sv
  have hsv_nn : 0 ≤ sv := Real.sqrt_nonneg v
  have hsv_sq : sv ^ 2 = v := Real.sq_sqrt hv0
  have hsv_16 : sv ≤ 1 / 16 := by
    have hle : Real.sqrt v ≤ Real.sqrt ((1 / 16 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith only [hv1])
    rwa [Real.sqrt_sq (by norm_num)] at hle
  rw [← hsv_sq, G_kern_corner_one hsv_nn (hsv_16.trans (by norm_num))]
  have hgt_eq : gtilde_kern sv = 4 * (1 - cg_kern sv * sv) := by
    unfold gtilde_kern cg_kern; ring
  rw [hgt_eq]
  have hcg_sv : cg_kern sv ≤ cg_hi := hcg sv ⟨hsv_nn, hsv_16⟩
  have hmul : cg_kern sv * sv ≤ cg_hi * sv := mul_le_mul_of_nonneg_right hcg_sv hsv_nn
  nlinarith only [hsv_nn, hmul]

/-- Corner expansion upper bound on `fSh_real (1 - v)` for `v ∈ [0, 1/256]`. -/
private theorem fSh_one_sub_v_upper {v cg_hi : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 256)
    (hcg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), cg_kern t ≤ cg_hi) :
    let sv := Real.sqrt v
    fSh_real (1 - v) ≤ 1 - (sv / cL_real) * (1 - cg_hi * sv) := by
  intro sv
  have hg_lo := G_kern_one_sub_v_lower hv0 hv1 hcg
  unfold fSh_real
  have hdiv_ge : (4 * sv * (1 - cg_hi * sv)) / (4 * cL_real) ≤ G_kern (1 - v) / (4 * cL_real) :=
    div_le_div_of_nonneg_right hg_lo four_cL_real_pos.le
  have hsimp : (4 * sv * (1 - cg_hi * sv)) / (4 * cL_real) = (sv / cL_real) * (1 - cg_hi * sv) := by
    have hcL_ne := cL_real_pos.ne'; field_simp [hcL_ne]
  rw [hsimp] at hdiv_ge
  linarith only [hv0, hdiv_ge]

/-! ## Region 3a Pure-`ℝ` Linear Bounds in `√d` -/

private theorem reg3a_D_div_sd_lower
    {p0 t d dhEff p0b ta tb p1Lo zLo zHi cSqrtHi gpLo : ℝ}
    (hp0_nn : 0 ≤ p0) (hp0_hi : p0 ≤ p0b) (hp0b_half : p0b ≤ 1 / 2)
    (hta_nn : 0 ≤ ta) (ht_lo : ta ≤ t) (ht_hi : t ≤ tb)
    (hd0 : 0 < d) (hd_dh : d ≤ dhEff) (htd_256 : t * d ≤ 1 / 256)
    (hp1_lo : p1Lo ≤ 1 - t * d)
    (hz_lo : zLo ≤ (1 - t * d) - p0) (hz_hi : (1 - t * d) - p0 ≤ zHi)
    (htaz_pos : 0 < ta + zLo)
    (hp1d_pos : 0 < p1Lo - dhEff * zHi)
    (hp0d_lt1 : p0b + dhEff * zHi < 1)
    (hcSqrt : 4 / (Real.sqrt p1Lo + Real.sqrt (p1Lo - dhEff * zHi)) ≤ cSqrtHi)
    (hgpLo : gpLo ≤ G_deriv1 (p0b + dhEff * zHi)) :
    let z0Lo := 1 - p0b
    let aD := (2 * z0Lo) / (Real.sqrt (tb + z0Lo) + Real.sqrt tb)
    let bD := (zHi / 2) * ((4 * cL_real + cSqrtHi) - gpLo) +
              (tb * Real.sqrt dhEff) / Real.sqrt (ta + zLo)
    aD - bD * Real.sqrt d ≤ D_twoPt p0 (1 - t * d) d / Real.sqrt d := by
  intro z0Lo aD bD
  set v := t * d
  set p1 := 1 - v
  set z := p1 - p0
  set z0 := 1 - p0
  have hv_nn : 0 ≤ v := mul_nonneg (hta_nn.trans ht_lo) hd0.le
  have hp1_le1 : p1 ≤ 1 := by dsimp [p1]; linarith only [hv_nn]
  have hp01 : p0 < p1 := by dsimp [p1, v]; linarith only [hp0_hi, hp0b_half, htd_256]
  have hz0Lo_pos : 0 < z0Lo := by dsimp [z0Lo]; linarith only [hp0b_half]
  have hz0_ge : z0Lo ≤ z0 := by dsimp [z0, z0Lo]; linarith only [hp0_hi]
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  -- Term 1 divided by `√d`: `2 * (√(v + d * z) - √v) / √d = 2 * (√(t + z) - √t)`
  have hz_pos : 0 < z := sub_pos.mpr hp01
  have ht_nn : 0 ≤ t := hta_nn.trans ht_lo
  have htb_nn : 0 ≤ tb := ht_nn.trans ht_hi
  have hvdz_eq : (1 - p1) + d * z = d * (t + z) := by dsimp [p1, v]; ring
  have hv_eq : 1 - p1 = d * t := by dsimp [p1, v]; ring
  have ht1_eq : 2 * (Real.sqrt ((1 - p1) + d * z) - Real.sqrt (1 - p1)) / Real.sqrt d =
      2 * (Real.sqrt (t + z) - Real.sqrt t) := by
    rw [hvdz_eq, hv_eq, Real.sqrt_mul hd0.le, Real.sqrt_mul hd0.le]
    have hsd_ne := hsd_pos.ne'
    field_simp [hsd_ne]
  -- Lower-bound `2 * (√(t + z0) - √t) ≥ aD`
  have haD_le : aD ≤ 2 * (Real.sqrt (t + z0) - Real.sqrt t) := by
    have h1 : Real.sqrt (t + z0Lo) ≤ Real.sqrt (t + z0) :=
      Real.sqrt_le_sqrt (by linarith only [hz0_ge])
    have hden_t_pos : 0 < Real.sqrt (t + z0Lo) + Real.sqrt t :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith only [ht_nn, hz0Lo_pos]))
        (Real.sqrt_nonneg t)
    have hconj : 2 * (Real.sqrt (t + z0Lo) - Real.sqrt t) =
        (2 * z0Lo) / (Real.sqrt (t + z0Lo) + Real.sqrt t) := by
      rw [eq_div_iff hden_t_pos.ne']
      have s1 := Real.sq_sqrt (by linarith only [ht_nn, hz0Lo_pos] : 0 ≤ t + z0Lo)
      have s2 := Real.sq_sqrt ht_nn
      nlinarith only [s1, s2]
    have hden_le : Real.sqrt (t + z0Lo) + Real.sqrt t ≤
        Real.sqrt (tb + z0Lo) + Real.sqrt tb :=
      add_le_add (Real.sqrt_le_sqrt (by linarith only [ht_hi])) (Real.sqrt_le_sqrt ht_hi)
    have hdiv : aD ≤ (2 * z0Lo) / (Real.sqrt (t + z0Lo) + Real.sqrt t) :=
      div_le_div_of_nonneg_left (by linarith only [hz0Lo_pos]) hden_t_pos hden_le
    linarith only [h1, hconj, hdiv]
  -- Upper-bound `2 * (√(t + z0) - √(t + z)) ≤ ((tb * √dhEff) / √(ta + zLo)) * √d`
  have hsub_t_le : 2 * (Real.sqrt (t + z0) - Real.sqrt (t + z)) ≤
      ((tb * Real.sqrt dhEff) / Real.sqrt (ta + zLo)) * Real.sqrt d := by
    have hstaz_pos : 0 < Real.sqrt (ta + zLo) := Real.sqrt_pos.mpr htaz_pos
    have htz_ge : ta + zLo ≤ t + z := add_le_add ht_lo hz_lo
    have htz0_ge : t + z ≤ t + z0 := by dsimp [z, z0, p1]; linarith only [hv_nn]
    have hden_ge : 2 * Real.sqrt (ta + zLo) ≤ Real.sqrt (t + z0) + Real.sqrt (t + z) := by
      have s1 := Real.sqrt_le_sqrt (htz_ge.trans htz0_ge)
      have s2 := Real.sqrt_le_sqrt htz_ge
      linarith only [s1, s2]
    have hden_pos : 0 < Real.sqrt (t + z0) + Real.sqrt (t + z) :=
      lt_of_lt_of_le (mul_pos two_pos hstaz_pos) hden_ge
    have hconj : 2 * (Real.sqrt (t + z0) - Real.sqrt (t + z)) =
        (2 * (t * d)) / (Real.sqrt (t + z0) + Real.sqrt (t + z)) := by
      rw [eq_div_iff hden_pos.ne']
      have s1 := Real.sq_sqrt (htaz_pos.le.trans (htz_ge.trans htz0_ge))
      have s2 := Real.sq_sqrt (htaz_pos.le.trans htz_ge)
      have hdiff : (t + z0) - (t + z) = t * d := by dsimp [z0, z, p1, v]; ring
      nlinarith only [s1, s2, hdiff]
    have hstep1 : (2 * (t * d)) / (Real.sqrt (t + z0) + Real.sqrt (t + z)) ≤
        (2 * (t * d)) / (2 * Real.sqrt (ta + zLo)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos two_pos hstaz_pos) hden_ge
    have hsd_sq : d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd0.le).symm
    have hts_le : t * Real.sqrt d ≤ tb * Real.sqrt dhEff :=
      mul_le_mul ht_hi (Real.sqrt_le_sqrt hd_dh) hsd_pos.le htb_nn
    have hstep2 : (2 * (t * d)) / (2 * Real.sqrt (ta + zLo)) ≤
        ((tb * Real.sqrt dhEff) / Real.sqrt (ta + zLo)) * Real.sqrt d := by
      have h1 : (2 * (t * d)) / (2 * Real.sqrt (ta + zLo)) =
          ((t * Real.sqrt d) / Real.sqrt (ta + zLo)) * Real.sqrt d := by
        conv_lhs => rw [hsd_sq]
        have hs_ne := hstaz_pos.ne'
        field_simp [hs_ne]
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hts_le hstaz_pos.le) hsd_pos.le
    rw [hconj]; exact hstep1.trans hstep2
  -- Remainder terms 2, 3, 4 divided by `√d`
  have hrem := reg3ab_D_rem_terms_lower hp0_nn hp0_hi hp01 hp1_lo hp1_le1 hd0 hd_dh hz_hi
    hp1d_pos hp0d_lt1 hcSqrt hgpLo
  have hrem_div := div_le_div_of_nonneg_right hrem hsd_pos.le
  have hd_div_sd : -(((zHi / 2) * ((4 * cL_real + cSqrtHi) - gpLo)) * d) / Real.sqrt d =
      -((zHi / 2) * ((4 * cL_real + cSqrtHi) - gpLo)) * Real.sqrt d := by
    rw [div_eq_iff hsd_pos.ne']
    calc -(((zHi / 2) * ((4 * cL_real + cSqrtHi) - gpLo)) * d)
        = -(((zHi / 2) * ((4 * cL_real + cSqrtHi) - gpLo)) * (Real.sqrt d ^ 2)) := by
            rw [Real.sq_sqrt hd0.le]
      _ = -((zHi / 2) * ((4 * cL_real + cSqrtHi) - gpLo)) * Real.sqrt d * Real.sqrt d := by ring
  rw [hd_div_sd] at hrem_div
  -- Assemble via `D_twoPt_four_term_eq`
  have h4 := D_twoPt_four_term_eq (p0 := p0) (p1 := p1) (d := d)
  dsimp only at h4
  have hD_div : D_twoPt p0 p1 d / Real.sqrt d =
      2 * (Real.sqrt ((1 - p1) + d * z) - Real.sqrt (1 - p1)) / Real.sqrt d +
      (-(2 * (Real.sqrt p1 - Real.sqrt (p1 - d * z))) -
        (G_kern ((1 - p1) + d * z) - G_kern (1 - p1)) / 2 +
        (G_kern (p0 + d * z) - G_kern p0) / 2) / Real.sqrt d := by
    rw [h4]; ring
  rw [hD_div, ht1_eq]
  dsimp only [bD]
  linarith only [haD_le, hsub_t_le, hrem_div]

private theorem reg3a_Spair_div_sd_lower
    {al p0 t d ta g0OverSd cg_hi : ℝ}
    (hal0 : 0 < al) (hal1 : al < 1)
    (hta_nn : 0 ≤ ta) (ht_lo : ta ≤ t)
    (hd0 : 0 < d) (htd_256 : t * d ≤ 1 / 256)
    (hg0 : g0OverSd ≤ G_kern p0 / Real.sqrt d)
    (hcg_8 : cg_hi * (1 / 8) < 1)
    (hcg : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 16), cg_kern u ≤ cg_hi) :
    (4 * al * Real.sqrt ta + (1 - al) * g0OverSd) - (4 * al * (cg_hi * ta)) * Real.sqrt d ≤
      Spair_twoPt al p0 (1 - t * d) / Real.sqrt d := by
  have ht_nn : 0 ≤ t := hta_nn.trans ht_lo
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hg1 := G_kern_one_sub_v_lower (mul_nonneg ht_nn hd0.le) htd_256 hcg
  dsimp only at hg1
  have hsv_eq : Real.sqrt (t * d) = Real.sqrt t * Real.sqrt d := Real.sqrt_mul ht_nn d
  have hg1_div : 4 * Real.sqrt t - 4 * cg_hi * t * Real.sqrt d ≤
      G_kern (1 - t * d) / Real.sqrt d := by
    rw [le_div_iff₀ hsd_pos]
    have hlhs : (4 * Real.sqrt t - 4 * cg_hi * t * Real.sqrt d) * Real.sqrt d =
        4 * (Real.sqrt t * Real.sqrt d) * (1 - cg_hi * (Real.sqrt t * Real.sqrt d)) := by
      calc (4 * Real.sqrt t - 4 * cg_hi * t * Real.sqrt d) * Real.sqrt d
          = (4 * Real.sqrt t - 4 * cg_hi * (Real.sqrt t ^ 2) * Real.sqrt d) * Real.sqrt d := by
              rw [Real.sq_sqrt ht_nn]
        _ = 4 * (Real.sqrt t * Real.sqrt d) * (1 - cg_hi * (Real.sqrt t * Real.sqrt d)) := by ring
    rw [hlhs, ← hsv_eq]; exact hg1
  -- Concave-increasing step on `[ta, t]`: `(√t - √ta) * (1 - cg_hi * √d * (√t + √ta)) ≥ 0`
  have hta_step : 4 * Real.sqrt ta - 4 * cg_hi * ta * Real.sqrt d ≤
      4 * Real.sqrt t - 4 * cg_hi * t * Real.sqrt d := by
    have hst_ge : Real.sqrt ta ≤ Real.sqrt t := Real.sqrt_le_sqrt ht_lo
    have hsv_16 : Real.sqrt t * Real.sqrt d ≤ 1 / 16 := by
      rw [← hsv_eq]
      have hle : Real.sqrt (t * d) ≤ Real.sqrt ((1 / 16 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith only [htd_256])
      rwa [Real.sqrt_sq (by norm_num)] at hle
    have hcg_nn_or : cg_hi * Real.sqrt d * (Real.sqrt t + Real.sqrt ta) ≤ 1 := by
      rcases le_or_gt cg_hi 0 with hcg_np | hcg_pos
      · have hprod_np : cg_hi * (Real.sqrt d * (Real.sqrt t + Real.sqrt ta)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hcg_np (by positivity)
        linarith only [hprod_np]
      · have hsum_le : Real.sqrt d * (Real.sqrt t + Real.sqrt ta) ≤ 2 * (Real.sqrt t * Real.sqrt d) := by
          nlinarith only [hst_ge, hsd_pos]
        calc cg_hi * Real.sqrt d * (Real.sqrt t + Real.sqrt ta)
            = cg_hi * (Real.sqrt d * (Real.sqrt t + Real.sqrt ta)) := by ring
          _ ≤ cg_hi * (2 * (Real.sqrt t * Real.sqrt d)) :=
              mul_le_mul_of_nonneg_left hsum_le hcg_pos.le
          _ ≤ cg_hi * (2 * (1 / 16)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hsv_16]) hcg_pos.le
          _ = cg_hi * (1 / 8) := by ring
          _ ≤ 1 := hcg_8.le
    have hfac_id : (4 * Real.sqrt t - 4 * cg_hi * t * Real.sqrt d) -
        (4 * Real.sqrt ta - 4 * cg_hi * ta * Real.sqrt d) =
        4 * (Real.sqrt t - Real.sqrt ta) *
          (1 - cg_hi * Real.sqrt d * (Real.sqrt t + Real.sqrt ta)) := by
      calc (4 * Real.sqrt t - 4 * cg_hi * t * Real.sqrt d) -
             (4 * Real.sqrt ta - 4 * cg_hi * ta * Real.sqrt d)
          = (4 * Real.sqrt t - 4 * cg_hi * (Real.sqrt t ^ 2) * Real.sqrt d) -
             (4 * Real.sqrt ta - 4 * cg_hi * (Real.sqrt ta ^ 2) * Real.sqrt d) := by
              rw [Real.sq_sqrt ht_nn, Real.sq_sqrt hta_nn]
        _ = 4 * (Real.sqrt t - Real.sqrt ta) *
              (1 - cg_hi * Real.sqrt d * (Real.sqrt t + Real.sqrt ta)) := by ring
    have hnn : 0 ≤ 4 * (Real.sqrt t - Real.sqrt ta) *
        (1 - cg_hi * Real.sqrt d * (Real.sqrt t + Real.sqrt ta)) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hst_ge)) (sub_nonneg.mpr hcg_nn_or)
    linarith only [hfac_id, hnn]
  have h1 := mul_le_mul_of_nonneg_left (hta_step.trans hg1_div) hal0.le
  have h2 := mul_le_mul_of_nonneg_left hg0 (by linarith only [hal1] : 0 ≤ 1 - al)
  unfold Spair_twoPt
  rw [add_div, mul_div_assoc, mul_div_assoc]
  linarith only [h1, h2]

/-! ## Region 3b Pure-`ℝ` Linear Bounds in `√v` -/

private theorem reg3b_D_div_d_over_sv_lower
    {p0 v d dh p0b p1Lo zHi cSqrtHi gpLo svHi : ℝ}
    (hp0_nn : 0 ≤ p0) (hp0_hi : p0 ≤ p0b) (hp0b_half : p0b ≤ 1 / 2)
    (hd0 : 0 < d) (hd_dh : d ≤ dh)
    (hv_1024 : 1024 * d ≤ v) (hv_256 : v ≤ 1 / 256)
    (hsv_hi : Real.sqrt v ≤ svHi)
    (hp1_lo : p1Lo ≤ 1 - v)
    (hz_hi : (1 - v) - p0 ≤ zHi)
    (hp1d_pos : 0 < p1Lo - dh * zHi)
    (hp0d_lt1 : p0b + dh * zHi < 1)
    (hcSqrt : 4 / (Real.sqrt p1Lo + Real.sqrt (p1Lo - dh * zHi)) ≤ cSqrtHi)
    (hgpLo : gpLo ≤ G_deriv1 (p0b + dh * zHi)) :
    let z0Lo := 1 - p0b
    let aD := (2 * z0Lo) / (Real.sqrt (1 + (1 / 1024) * z0Lo) + 1)
    let bD := (zHi / 2) * ((4 * cL_real + cSqrtHi) - gpLo) + svHi
    aD - bD * Real.sqrt v ≤ D_twoPt p0 (1 - v) d / (d / Real.sqrt v) := by
  intro z0Lo aD bD
  set sv := Real.sqrt v
  set p1 := 1 - v
  set z := p1 - p0
  set z0 := 1 - p0
  set r_dv := d / v
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_1024
  have hsv_pos : 0 < sv := Real.sqrt_pos.mpr hv_pos
  have hsv_sq : sv ^ 2 = v := Real.sq_sqrt hv_pos.le
  have hr_pos : 0 < r_dv := div_pos hd0 hv_pos
  have hr_1024 : r_dv ≤ 1 / 1024 := by
    dsimp [r_dv]; rw [div_le_div_iff₀ hv_pos (by norm_num)]; linarith only [hv_1024]
  have hp1_le1 : p1 ≤ 1 := by dsimp [p1]; linarith only [hv_pos]
  have hp01 : p0 < p1 := by dsimp [p1]; linarith only [hp0_hi, hp0b_half, hv_256]
  have hz_pos : 0 < z := sub_pos.mpr hp01
  have hz0Lo_pos : 0 < z0Lo := by dsimp [z0Lo]; linarith only [hp0b_half]
  have hz0_ge : z0Lo ≤ z0 := by dsimp [z0, z0Lo]; linarith only [hp0_hi]
  have hd_over_sv_pos : 0 < d / sv := div_pos hd0 hsv_pos
  -- Term 1 divided by `d / sv`: `(2 / r_dv) * (√(1 + r_dv * z) - 1)`
  have hvdz_eq : (1 - p1) + d * z = v * (1 + r_dv * z) := by
    dsimp [p1, r_dv]; have hv_ne := hv_pos.ne'; field_simp [hv_ne]; ring
  have hp1_sub : 1 - p1 = v := by dsimp [p1]; ring
  have ht1_eq : 2 * (Real.sqrt ((1 - p1) + d * z) - Real.sqrt (1 - p1)) / (d / sv) =
      (2 / r_dv) * (Real.sqrt (1 + r_dv * z) - 1) := by
    rw [hvdz_eq, hp1_sub, Real.sqrt_mul hv_pos.le]
    change 2 * (sv * Real.sqrt (1 + r_dv * z) - sv) / (d / sv) = _
    dsimp [r_dv]
    have hd_ne := hd0.ne'; have hv_ne := hv_pos.ne'; have hsv_ne := hsv_pos.ne'
    field_simp [hd_ne, hv_ne, hsv_ne]
    rw [hsv_sq]
  -- Lower-bound `(2 / r_dv) * (√(1 + r_dv * z0) - 1) ≥ aD`
  have haD_le : aD ≤ (2 / r_dv) * (Real.sqrt (1 + r_dv * z0) - 1) := by
    have h1 : Real.sqrt (1 + r_dv * z0Lo) ≤ Real.sqrt (1 + r_dv * z0) :=
      Real.sqrt_le_sqrt (by nlinarith only [hr_pos, hz0_ge])
    have hden_r_pos : 0 < Real.sqrt (1 + r_dv * z0Lo) + 1 := by positivity
    have hconj : (2 / r_dv) * (Real.sqrt (1 + r_dv * z0Lo) - 1) =
        (2 * z0Lo) / (Real.sqrt (1 + r_dv * z0Lo) + 1) := by
      rw [eq_div_iff hden_r_pos.ne']
      have s1 := Real.sq_sqrt (by positivity : 0 ≤ 1 + r_dv * z0Lo)
      have hr_ne := hr_pos.ne'
      field_simp [hr_ne]
      nlinarith only [s1]
    have hden_le : Real.sqrt (1 + r_dv * z0Lo) + 1 ≤
        Real.sqrt (1 + (1 / 1024) * z0Lo) + 1 :=
      add_le_add (Real.sqrt_le_sqrt (by nlinarith only [hr_1024, hz0Lo_pos])) le_rfl
    have hdiv : aD ≤ (2 * z0Lo) / (Real.sqrt (1 + r_dv * z0Lo) + 1) :=
      div_le_div_of_nonneg_left (by linarith only [hz0Lo_pos]) hden_r_pos hden_le
    have h2r_pos : 0 ≤ 2 / r_dv := by positivity
    have hstep := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 1) h2r_pos
    linarith only [hstep, hconj, hdiv]
  -- Upper-bound `(2 / r_dv) * (√(1 + r_dv * z0) - √(1 + r_dv * z)) ≤ svHi * sv`
  have hsub_v_le : (2 / r_dv) * (Real.sqrt (1 + r_dv * z0) - Real.sqrt (1 + r_dv * z)) ≤
      svHi * sv := by
    have hs1_ge1 : 1 ≤ Real.sqrt (1 + r_dv * z0) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + r_dv * z0) :=
          Real.sqrt_le_sqrt (by nlinarith only [hr_pos, hz0Lo_pos, hz0_ge])
    have hs2_ge1 : 1 ≤ Real.sqrt (1 + r_dv * z) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + r_dv * z) :=
          Real.sqrt_le_sqrt (by nlinarith only [hr_pos, hz_pos])
    have hden_ge2 : 2 ≤ Real.sqrt (1 + r_dv * z0) + Real.sqrt (1 + r_dv * z) := by
      linarith only [hs1_ge1, hs2_ge1]
    have hden_pos : 0 < Real.sqrt (1 + r_dv * z0) + Real.sqrt (1 + r_dv * z) :=
      lt_of_lt_of_le two_pos hden_ge2
    have hconj : (2 / r_dv) * (Real.sqrt (1 + r_dv * z0) - Real.sqrt (1 + r_dv * z)) =
        (2 * v) / (Real.sqrt (1 + r_dv * z0) + Real.sqrt (1 + r_dv * z)) := by
      rw [eq_div_iff hden_pos.ne']
      have s1 := Real.sq_sqrt (by nlinarith only [hr_pos, hz0Lo_pos, hz0_ge] : 0 ≤ 1 + r_dv * z0)
      have s2 := Real.sq_sqrt (by nlinarith only [hr_pos, hz_pos] : 0 ≤ 1 + r_dv * z)
      have hdiff : (1 + r_dv * z0) - (1 + r_dv * z) = r_dv * v := by dsimp [z0, z, p1]; ring
      have hr_ne := hr_pos.ne'
      field_simp [hr_ne]
      nlinarith only [s1, s2, hdiff]
    have hle_v : (2 * v) / (Real.sqrt (1 + r_dv * z0) + Real.sqrt (1 + r_dv * z)) ≤ v := by
      calc (2 * v) / (Real.sqrt (1 + r_dv * z0) + Real.sqrt (1 + r_dv * z))
          ≤ (2 * v) / 2 := div_le_div_of_nonneg_left (by positivity) two_pos hden_ge2
        _ = v := by ring
    have hv_le_svHi : v ≤ svHi * sv := by
      rw [← hsv_sq, sq]; exact mul_le_mul_of_nonneg_right hsv_hi hsv_pos.le
    rw [hconj]; exact hle_v.trans hv_le_svHi
  -- Remainder terms 2, 3, 4 divided by `d / sv`
  have hrem := reg3ab_D_rem_terms_lower hp0_nn hp0_hi hp01 hp1_lo hp1_le1 hd0 hd_dh hz_hi
    hp1d_pos hp0d_lt1 hcSqrt hgpLo
  have hrem_div := div_le_div_of_nonneg_right hrem hd_over_sv_pos.le
  have hd_div_dsv : -(((zHi / 2) * ((4 * cL_real + cSqrtHi) - gpLo)) * d) / (d / sv) =
      -((zHi / 2) * ((4 * cL_real + cSqrtHi) - gpLo)) * sv := by
    have hd_ne := hd0.ne'; have hsv_ne := hsv_pos.ne'
    field_simp [hd_ne, hsv_ne]
  rw [hd_div_dsv] at hrem_div
  -- Assemble via `D_twoPt_four_term_eq`
  have h4 := D_twoPt_four_term_eq (p0 := p0) (p1 := p1) (d := d)
  dsimp only at h4
  have hD_div : D_twoPt p0 p1 d / (d / sv) =
      2 * (Real.sqrt ((1 - p1) + d * z) - Real.sqrt (1 - p1)) / (d / sv) +
      (-(2 * (Real.sqrt p1 - Real.sqrt (p1 - d * z))) -
        (G_kern ((1 - p1) + d * z) - G_kern (1 - p1)) / 2 +
        (G_kern (p0 + d * z) - G_kern p0) / 2) / (d / sv) := by
    rw [h4]; ring
  rw [hD_div, ht1_eq]
  dsimp only [bD, sv]
  linarith only [haD_le, hsub_v_le, hrem_div]

/-! ## Leaf Soundness for Region 3a (`1 - p₁ ≤ 1024 d`) and Region 3b (`1024 d ≤ 1 - p₁`) -/

private theorem reg3a_quad_sound_aux {b : BandSpec} (hb : b.Valid)
    (h3a : C2Cover (checkReg3aQuadLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero pMid B.zero (B.ofInt 1024) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ 1 / 2 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1)
    (h3a_cond : 1 - p1 ≤ 1024 * d) :
    TwoPtIneqAux b.alR b.muR b.lamR p0 p1 d := by
  have hdE := BandSpec_dEndpoints hb
  obtain ⟨_, _, _, hcg_pos, _, hcg_8, _, _, _, _, hcg_bd, _⟩ := fastCD0_props
  have hmem_cg0 : Bmem fastCD0.cgHi fastCD0.cgHi.ubOf := Bmem_ubOf _
  generalize hcg_val_eq : fastCD0.cgHi.ubOf = cg_val at hmem_cg0 hcg_pos hcg_8 hcg_bd
  clear hcg_val_eq
  set t_pt := (1 - p1) / d
  have ht_pt_nn : 0 ≤ t_pt := div_nonneg (by linarith only [hp.2.2.2]) hd.1.le
  have ht_pt_1024 : t_pt ≤ 1024 := (div_le_iff₀ hd.1).mpr h3a_cond
  have htd_eq : t_pt * d = 1 - p1 := div_mul_cancel₀ (1 - p1) hd.1.ne'
  have htd_256 : t_pt * d ≤ 1 / 256 := by linarith only [htd_eq, hp.2.2.1]
  have hp1_eq : 1 - t_pt * d = p1 := by linarith only [htd_eq]
  rw [← hp1_eq]
  refine C2Cover_sound_exact
    (P := fun qp0 qt qd =>
      0 < qd → qd ≤ b.dHiR → qt * qd ≤ 1 / 256 → TwoPtIneqAux b.alR b.muR b.lamR qp0 (1 - qt * qd) qd)
    h3a ⟨BExact_zero, BExact_pMid, BExact_zero, BExact_1024, hdE.1, hdE.2.1⟩
    ?_ p0 t_pt d
    ⟨by rw [mid_zero]; exact hp.1, by rw [mid_pMid]; exact hp.2.1⟩
    ⟨by rw [mid_zero]; exact ht_pt_nn, by rw [mid_1024]; exact ht_pt_1024⟩
    ⟨hdE.2.2.1.trans hd.2.1, hd.2.2.trans hdE.2.2.2.1⟩
    hd.1 hd.2.2 htd_256
  intro p0a p0b ta tb dlS dhS tag qp0 qt qd hLeaf hSub hqd0 _hqdHi hqtd_256
  have hp0a_nn : 0 ≤ p0a.mid := by have := hSub.b0_lo; rwa [mid_zero] at this
  have hp0b_half : p0b.mid ≤ 1 / 2 := by have := hSub.b0_hi; rwa [mid_pMid] at this
  have hta_nn : 0 ≤ ta.mid := by have := hSub.b1_lo; rwa [mid_zero] at this
  have hqp0_lo : p0a.mid ≤ qp0 := hSub.u0_lo
  have hqp0_hi : qp0 ≤ p0b.mid := hSub.u0_hi
  have hqt_lo  : ta.mid ≤ qt   := hSub.u1_lo
  have hqt_hi  : qt ≤ tb.mid   := hSub.u1_hi
  have hdl_qd  : dlS.mid ≤ qd  := hSub.u2_lo
  have hqd_dhS : qd ≤ dhS.mid  := hSub.u2_hi
  have hdhS_lt16 : dhS.mid < 1 / 16 := lt_of_le_of_lt hSub.b2_hi hdE.2.2.2.2.1
  have hqd16 : qd ≤ 1 / 16 := hqd_dhS.trans hdhS_lt16.le
  have hqd2  : qd ≤ 1 / 2  := hqd16.trans (by norm_num)
  have hqp0_nn : 0 ≤ qp0 := hp0a_nn.trans hqp0_lo
  have hqt_nn  : 0 ≤ qt  := hta_nn.trans hqt_lo
  have hqv_nn  : 0 ≤ qt * qd := mul_nonneg hqt_nn hqd0.le
  have hqp01   : qp0 < 1 - qt * qd := by linarith only [hqp0_hi, hp0b_half, hqtd_256]
  have hqp1_le1 : 1 - qt * qd ≤ 1 := by linarith only [hqv_nn]
  have hD_nn : 0 ≤ D_twoPt qp0 (1 - qt * qd) qd :=
    D_twoPt_nonneg hqp0_nn hqp01.le hqp1_le1 hqd0.le (hqd2.trans (by norm_num))
  have hsh_nn : 0 ≤ sh_twoPt qp0 (1 - qt * qd) :=
    sh_twoPt_nonneg hqp0_nn hqp01.le hqp1_le1
  refine ⟨hD_nn, ?_⟩
  have hmem_p0a := hSub.ex_x0.bmem_mid
  have hmem_p0b := hSub.ex_y0.bmem_mid
  have hmem_ta  := hSub.ex_x1.bmem_mid
  have hmem_tb  := hSub.ex_y1.bmem_mid
  have hmem_dl  := hSub.ex_x2.bmem_mid
  have hmem_dhS := hSub.ex_y2.bmem_mid
  -- Unfold evaluator and isolate `fastCD0.cgHi` into opaque variables
  unfold checkReg3aQuadLeaf at hLeaf
  have hmem_cg : Bmem fastCD0.cgHi cg_val := hmem_cg0
  generalize hcgB_eq : fastCD0.cgHi = cgHiB at hLeaf hmem_cg
  clear hcgB_eq hmem_cg0
  by_cases htag0 : (tag == 0) = true
  · -- Tag 0: Empty intersection `1/256 < ta * dlS ≤ qt * qd ≤ 1/256`
    rw [if_pos htag0] at hLeaf
    have hlt : 1 / 256 < ta.mid * dlS.mid :=
      B.lt_sound hLeaf (by simpa [delta1] using Bmem_ofRat 1 256) (Bmem_mul hmem_ta hmem_dl)
    have h1 : ta.mid * dlS.mid ≤ ta.mid * qd := mul_le_mul_of_nonneg_left hdl_qd hta_nn
    have h2 : ta.mid * qd ≤ qt * qd := mul_le_mul_of_nonneg_right hqt_lo hqd0.le
    linarith only [hlt, h1, h2, hqtd_256]
  · rw [if_neg htag0] at hLeaf
    by_cases htag1 : (tag == 1) = true
    · rw [if_pos htag1] at hLeaf
      dsimp only at hLeaf
      generalize hdhEff_eq :
        (if B.pos ta then (B.min dhS (B.div delta1 ta).upperBall).upperBall else dhS) = dhEff at *
      have hdhEff_spec : dhEff.ok = true → BExact dhEff ∧ qd ≤ dhEff.mid := by
        intro hok_dhEff
        rw [← hdhEff_eq] at hok_dhEff ⊢
        by_cases hta_posB : B.pos ta = true
        · rw [if_pos hta_posB] at hok_dhEff ⊢
          have hta_pos : 0 < ta.mid := B.pos_sound hta_posB hmem_ta
          have hmin_ok : (B.min dhS (B.div delta1 ta).upperBall).ok = true := by
            rwa [B.ok_upperBall] at hok_dhEff
          have hdiv_ok : (B.div delta1 ta).ok = true := by
            rw [B.ok_min, band_eq_true_iff, B.ok_upperBall] at hmin_ok; exact hmin_ok.2
          have hex : BExact (B.min dhS (B.div delta1 ta).upperBall).upperBall :=
            BExact.upperBall hmin_ok
          have hm_div : Bmem (B.div delta1 ta) ((1 / 256) / ta.mid) :=
            Bmem_div (by simpa [delta1] using Bmem_ofRat 1 256) hmem_ta
          have hqd_le_div : qd ≤ (1 / 256) / ta.mid := by
            rw [le_div_iff₀ hta_pos]
            calc qd * ta.mid = ta.mid * qd := mul_comm _ _
              _ ≤ qt * qd := mul_le_mul_of_nonneg_right hqt_lo hqd0.le
              _ ≤ 1 / 256 := hqtd_256
          have hdiv_ub : (1 / 256) / ta.mid ≤ (B.div delta1 ta).ubOf :=
            ((Bin_iff_Icc _ _).mp (hm_div hdiv_ok)).2
          have hm_min : Bmem (B.min dhS (B.div delta1 ta).upperBall)
              (min dhS.mid (B.div delta1 ta).ubOf) :=
            Bmem_min hmem_dhS (Bmem_upperBall_ubOf _)
          have hmin_ub : min dhS.mid (B.div delta1 ta).ubOf ≤
              (B.min dhS (B.div delta1 ta).upperBall).ubOf :=
            ((Bin_iff_Icc _ _).mp (hm_min hmin_ok)).2
          have hub_mid : (B.min dhS (B.div delta1 ta).upperBall).upperBall.mid =
              (B.min dhS (B.div delta1 ta).upperBall).ubOf := by
            rw [← hex.ubOf_eq, (B.upperBall_spec _).2.2]
          exact ⟨hex, (le_min hqd_dhS (hqd_le_div.trans hdiv_ub)).trans (hmin_ub.trans hub_mid.symm.le)⟩
        · rw [if_neg hta_posB]
          exact ⟨hSub.ex_y2, hqd_dhS⟩
      by_cases hdhLtB : B.lt dhEff dlS = true
      · -- Empty `d` interval: `dhEff < dlS ≤ qd ≤ dhEff`
        obtain ⟨hex_dhEff, hqd_dhEff⟩ := hdhEff_spec (B.ok_lt hdhLtB).1
        have hlt : dhEff.mid < dlS.mid := B.lt_sound hdhLtB hex_dhEff.bmem_mid hmem_dl
        linarith only [hlt, hdl_qd, hqd_dhEff]
      · rw [if_neg hdhLtB] at hLeaf
        by_cases hvLoGtB : B.lt delta1 (B.mul ta dlS) = true
        · -- Empty `v` interval: `1/256 < ta * dlS ≤ qt * qd ≤ 1/256`
          have hlt : 1 / 256 < ta.mid * dlS.mid :=
            B.lt_sound hvLoGtB (by simpa [delta1] using Bmem_ofRat 1 256) (Bmem_mul hmem_ta hmem_dl)
          have h1 : ta.mid * dlS.mid ≤ ta.mid * qd := mul_le_mul_of_nonneg_left hdl_qd hta_nn
          have h2 : ta.mid * qd ≤ qt * qd := mul_le_mul_of_nonneg_right hqt_lo hqd0.le
          linarith only [hlt, h1, h2, hqtd_256]
        · rw [if_neg hvLoGtB] at hLeaf
          generalize hvHi_eq   : (if B.lt delta1 (B.mul tb dhEff) then delta1 else B.mul tb dhEff) = vHi at *
          generalize hp1Lo_eq  : B.sub B.one vHi = p1Lo at *
          generalize hp1Hi_eq  : B.sub B.one (B.mul ta dlS) = p1Hi at *
          generalize hzLo_eq   : B.sub p1Lo p0b = zLo at *
          generalize hzHi_eq   : B.sub p1Hi p0a = zHi at *
          generalize hsdLo_eq  : B.sqrtNonneg dlS = sdLo at *
          generalize hsdHi_eq  : B.sqrtNonneg dhEff = sdHi at *
          generalize hz0Lo_eq  : B.sub B.one p0b = z0Lo at *
          generalize haD_eq    : B.div (B.mul B.two z0Lo)
            (B.add (B.sqrt (B.add tb z0Lo)) (B.sqrtNonneg tb)) = aD at *
          generalize hgpLo_eq  : (GDerivPt (B.add p0b (B.mul dhEff zHi))).lowerBall = gpLo at *
          generalize hcSqrt_eq : (B.div B.four (B.add (B.sqrt p1Lo)
            (B.sqrt (B.sub p1Lo (B.mul dhEff zHi))))).upperBall = cSqrtHi at *
          generalize hbD_eq    : B.add (B.mul (B.div zHi B.two) (B.sub (B.add fourL cSqrtHi) gpLo))
            (B.div (B.mul tb sdHi) (B.sqrt (B.add ta zLo))) = bD at *
          generalize hg0Lo_eq  : (GValEncl p0a p0b).lowerBall = g0Lo at *
          generalize hg0Sd_eq  : (if band (B.pos g0Lo) (B.pos sdHi) then B.div g0Lo sdHi else B.zero) = g0OverSd at *
          generalize haS_eq    : B.add (B.mul (B.mul B.four b.al.toB) (B.sqrtNonneg ta))
            (B.mul (B.sub B.one b.al.toB) g0OverSd) = aS at *
          generalize hbS_eq    : B.mul (B.mul B.four b.al.toB) (B.mul cgHiB ta) = bS at *
          generalize haSh_eq   : B.sub B.one (B.sub p0a (B.div (GArb p0a) fourL)) = aSh at *
          generalize hbShR_eq  : B.mul (B.div (B.sqrtNonneg ta) cL)
            (B.sub B.one (B.mul cgHiB (B.sqrtNonneg vHi))) = bShRaw at *
          generalize hbSh_eq   : (if B.nonneg bShRaw then bShRaw else B.zero) = bSh at *
          generalize hds2_eq   : dOverS2Arb dlS = ds2Lo at *
          generalize haT_eq    : B.add aS (B.mul b.lam.toB aD) = aT at *
          generalize hbT_eq    : B.add bS (B.mul b.lam.toB bD) = bT at *
          generalize hq0_eq    : B.sub (B.mul ds2Lo (B.mul aD aT)) (B.mul b.mu.toB (B.sq aSh)) = q0 at *
          generalize hq1_eq    : B.add (B.neg (B.mul ds2Lo (B.add (B.mul aD bT) (B.mul bD aT))))
            (B.mul (B.mul B.two b.mu.toB) (B.mul aSh bSh)) = q1 at *
          generalize hq2_eq    : B.sub (B.mul ds2Lo (B.mul bD bT)) (B.mul b.mu.toB (B.sq bSh)) = q2 at *
          generalize hpMin_eq  : quadMinInterval q0 q1 q2 sdLo sdHi = pMin at *
          obtain ⟨hokPosB, hpMinPosB⟩ := band_eq_true_iff.mp hLeaf
          obtain ⟨hbD_nnB, hD_posB, hS_nnB, hSh_posB⟩ :=
            let ⟨h1, r1⟩ := band_eq_true_iff.mp hokPosB
            let ⟨h2, r2⟩ := band_eq_true_iff.mp r1
            let ⟨h3, h4⟩ := band_eq_true_iff.mp r2
            (⟨h1, h2, h3, h4⟩ :
              B.nonneg bD = true ∧
              B.pos (B.sub aD (B.mul bD sdHi)) = true ∧
              B.nonneg (B.sub aS (B.mul bS sdHi)) = true ∧
              B.pos (B.sub aSh (B.mul bSh sdHi)) = true)
          -- `.ok = true` extractions from `bD` and `sdHi`
          have hsdHi_ok : sdHi.ok = true :=
            (B.ok_mul (ok_of_sub_right (B.ok_pos hD_posB))).2
          have hdhEff_ok : dhEff.ok = true := by
            have h := hsdHi_ok; rw [← hsdHi_eq] at h; exact (B.ok_sqrtNonneg h).1
          obtain ⟨hex_dhEff, hqd_dhEff⟩ := hdhEff_spec hdhEff_ok
          have hmem_dhEff := hex_dhEff.bmem_mid
          have hbD_ok' : (B.add (B.mul (B.div zHi B.two) (B.sub (B.add fourL cSqrtHi) gpLo))
              (B.div (B.mul tb sdHi) (B.sqrt (B.add ta zLo)))).ok = true := by
            rw [hbD_eq]; exact B.ok_nonneg hbD_nnB
          have hcSqrt_in_ok : (B.div B.four (B.add (B.sqrt p1Lo)
              (B.sqrt (B.sub p1Lo (B.mul dhEff zHi))))).ok = true := by
            have h := ok_of_add_right (ok_of_sub_left (B.ok_mul (ok_of_add_left hbD_ok')).2)
            rwa [← hcSqrt_eq, B.ok_upperBall] at h
          have hgpLo_in_ok : (GDerivPt (B.add p0b (B.mul dhEff zHi))).ok = true := by
            have h := ok_of_sub_right (B.ok_mul (ok_of_add_left hbD_ok')).2
            rwa [← hgpLo_eq, B.ok_lowerBall] at h
          have htaz_sqrt_ok : (B.sqrt (B.add ta zLo)).ok = true :=
            (B.ok_div (ok_of_add_right hbD_ok')).2.1
          have hp1Lo_sqrt_ok : (B.sqrt p1Lo).ok = true :=
            ok_of_add_left (B.ok_div hcSqrt_in_ok).2.1
          have hp1d_sqrt_ok : (B.sqrt (B.sub p1Lo (B.mul dhEff zHi))).ok = true :=
            ok_of_add_right (B.ok_div hcSqrt_in_ok).2.1
          -- Real values and `Bmem` witnesses
          set vHi_val : ℝ := if B.lt delta1 (B.mul tb dhEff) then 1 / 256 else tb.mid * dhEff.mid
          have hmem_vHi : Bmem vHi vHi_val := by
            rw [← hvHi_eq]; dsimp only [vHi_val]
            by_cases hc : B.lt delta1 (B.mul tb dhEff) = true
            · rw [if_pos hc, if_pos hc]; simpa [delta1] using Bmem_ofRat 1 256
            · rw [if_neg hc, if_neg hc]; exact Bmem_mul hmem_tb hmem_dhEff
          have hqv_le_vHi : qt * qd ≤ vHi_val := by
            dsimp only [vHi_val]
            by_cases hc : B.lt delta1 (B.mul tb dhEff) = true
            · rw [if_pos hc]; exact hqtd_256
            · rw [if_neg hc]
              exact mul_le_mul hqt_hi hqd_dhEff hqd0.le (hqt_nn.trans hqt_hi)
          set vLo_val := ta.mid * dlS.mid
          set p1Lo_val := 1 - vHi_val
          set p1Hi_val := 1 - vLo_val
          set zLo_val := p1Lo_val - p0b.mid
          set zHi_val := p1Hi_val - p0a.mid
          set sdLo_val := Real.sqrt dlS.mid
          set sdHi_val := Real.sqrt dhEff.mid
          set z0Lo_val := 1 - p0b.mid
          set aD_val := (2 * z0Lo_val) / (Real.sqrt (tb.mid + z0Lo_val) + Real.sqrt tb.mid)
          set gpLo_val := (GDerivPt (B.add p0b (B.mul dhEff zHi))).lbOf
          set cSqrtHi_val := (B.div B.four (B.add (B.sqrt p1Lo)
            (B.sqrt (B.sub p1Lo (B.mul dhEff zHi))))).ubOf
          set bD_val := (zHi_val / 2) * ((4 * cL_real + cSqrtHi_val) - gpLo_val) +
            (tb.mid * sdHi_val) / Real.sqrt (ta.mid + zLo_val)
          have hmem_p1Lo : Bmem p1Lo p1Lo_val := by rw [← hp1Lo_eq]; exact Bmem_sub Bmem_one hmem_vHi
          have hmem_p1Hi : Bmem p1Hi p1Hi_val := by
            rw [← hp1Hi_eq]; exact Bmem_sub Bmem_one (Bmem_mul hmem_ta hmem_dl)
          have hmem_zLo : Bmem zLo zLo_val := by rw [← hzLo_eq]; exact Bmem_sub hmem_p1Lo hmem_p0b
          have hmem_zHi : Bmem zHi zHi_val := by rw [← hzHi_eq]; exact Bmem_sub hmem_p1Hi hmem_p0a
          have hmem_sdLo : Bmem sdLo sdLo_val := by rw [← hsdLo_eq]; exact Bmem_sqrtNonneg hmem_dl
          have hmem_sdHi : Bmem sdHi sdHi_val := by rw [← hsdHi_eq]; exact Bmem_sqrtNonneg hmem_dhEff
          have hmem_z0Lo : Bmem z0Lo z0Lo_val := by rw [← hz0Lo_eq]; exact Bmem_sub Bmem_one hmem_p0b
          have hmem_aD : Bmem aD aD_val := by
            rw [← haD_eq]
            exact Bmem_div (Bmem_mul Bmem_two hmem_z0Lo)
              (Bmem_add (Bmem_sqrt (Bmem_add hmem_tb hmem_z0Lo)) (Bmem_sqrtNonneg hmem_tb))
          have hmem_gpLo : Bmem gpLo gpLo_val := by
            rw [← hgpLo_eq]; exact Bmem_lowerBall_lbOf _
          have hmem_cSqrt : Bmem cSqrtHi cSqrtHi_val := by
            rw [← hcSqrt_eq]; exact Bmem_upperBall_ubOf _
          have hmem_bD : Bmem bD bD_val := by
            rw [← hbD_eq]
            exact Bmem_add
              (Bmem_mul (Bmem_div hmem_zHi Bmem_two)
                (Bmem_sub (Bmem_add (Bmem_mul Bmem_four Bmem_cL) hmem_cSqrt) hmem_gpLo))
              (Bmem_div (Bmem_mul hmem_tb hmem_sdHi) (Bmem_sqrt (Bmem_add hmem_ta hmem_zLo)))
          -- Domain positivity from `.ok = true` of `sqrt` and `GDerivPt`
          have htaz_pos : 0 < ta.mid + zLo_val := by
            obtain ⟨hok_s, hv_s⟩ := B.ok_sqrt htaz_sqrt_ok
            exact pos_of_sqrtV hv_s ((Bmem_add hmem_ta hmem_zLo) hok_s)
          have hp1d_pos : 0 < p1Lo_val - dhEff.mid * zHi_val := by
            obtain ⟨hok_s, hv_s⟩ := B.ok_sqrt hp1d_sqrt_ok
            exact pos_of_sqrtV hv_s ((Bmem_sub hmem_p1Lo (Bmem_mul hmem_dhEff hmem_zHi)) hok_s)
          have hp0d_lt1 : p0b.mid + dhEff.mid * zHi_val < 1 :=
            lt_one_of_GDerivPt_ok (Bmem_add hmem_p0b (Bmem_mul hmem_dhEff hmem_zHi)) hgpLo_in_ok
          have hvLo_le_qv : vLo_val ≤ qt * qd :=
            (mul_le_mul_of_nonneg_left hdl_qd hta_nn).trans
              (mul_le_mul_of_nonneg_right hqt_lo hqd0.le)
          have hp1Lo_le : p1Lo_val ≤ 1 - qt * qd := by dsimp [p1Lo_val]; linarith only [hqv_le_vHi]
          have hp1Hi_ge : 1 - qt * qd ≤ p1Hi_val := by dsimp [p1Hi_val]; linarith only [hvLo_le_qv]
          have hzLo_le : zLo_val ≤ (1 - qt * qd) - qp0 := by
            dsimp [zLo_val]; linarith only [hp1Lo_le, hqp0_hi]
          have hzHi_ge : (1 - qt * qd) - qp0 ≤ zHi_val := by
            dsimp [zHi_val]; linarith only [hp1Hi_ge, hqp0_lo]
          have hcSqrt_ge : 4 / (Real.sqrt p1Lo_val + Real.sqrt (p1Lo_val - dhEff.mid * zHi_val)) ≤
              cSqrtHi_val := by
            have hm := Bmem_div Bmem_four
              (Bmem_add (Bmem_sqrt hmem_p1Lo)
                (Bmem_sqrt (Bmem_sub hmem_p1Lo (Bmem_mul hmem_dhEff hmem_zHi))))
            exact ((Bin_iff_Icc _ _).mp (hm hcSqrt_in_ok)).2
          have hgpLo_le : gpLo_val ≤ G_deriv1 (p0b.mid + dhEff.mid * zHi_val) := by
            have hzHi_pos : 0 < zHi_val := by linarith only [hqp01, hzHi_ge]
            have hdhEff_pos : 0 < dhEff.mid := lt_of_lt_of_le hqd0 hqd_dhEff
            have hp0d_nn : 0 ≤ p0b.mid + dhEff.mid * zHi_val :=
              add_nonneg (hqp0_nn.trans hqp0_hi) (mul_nonneg hdhEff_pos.le hzHi_pos.le)
            have hm := Bmem_GDerivPt (Bmem_add hmem_p0b (Bmem_mul hmem_dhEff hmem_zHi))
              hp0d_nn hp0d_lt1
            exact ((Bin_iff_Icc _ _).mp (hm hgpLo_in_ok)).1
          have hD_lin : aD_val - bD_val * Real.sqrt qd ≤
              D_twoPt qp0 (1 - qt * qd) qd / Real.sqrt qd :=
            reg3a_D_div_sd_lower hqp0_nn hqp0_hi hp0b_half hta_nn hqt_lo hqt_hi hqd0 hqd_dhEff
              hqtd_256 hp1Lo_le hzLo_le hzHi_ge htaz_pos hp1d_pos hp0d_lt1 hcSqrt_ge hgpLo_le
          -- `Spair` + `lam * D` linear bound in `√qd`
          have hmem_g0Lo : Bmem g0Lo (GValEncl p0a p0b).lbOf := by
            rw [← hg0Lo_eq]; exact Bmem_lowerBall_lbOf _
          set g0OverSd_val : ℝ :=
            if band (B.pos g0Lo) (B.pos sdHi) then (GValEncl p0a p0b).lbOf / sdHi_val else 0
          have hmem_g0Sd : Bmem g0OverSd g0OverSd_val := by
            rw [← hg0Sd_eq]; dsimp only [g0OverSd_val]
            by_cases hc : band (B.pos g0Lo) (B.pos sdHi) = true
            · rw [if_pos hc, if_pos hc]; exact Bmem_div hmem_g0Lo hmem_sdHi
            · rw [if_neg hc, if_neg hc]; exact Bmem_zero
          have hg0Sd_le : g0OverSd_val ≤ G_kern qp0 / Real.sqrt qd := by
            dsimp only [g0OverSd_val]
            by_cases hc : band (B.pos g0Lo) (B.pos sdHi) = true
            · rw [if_pos hc]
              obtain ⟨hg0PosB, _⟩ := band_eq_true_iff.mp hc
              have hg0_pos : 0 < (GValEncl p0a p0b).lbOf := B.pos_sound hg0PosB hmem_g0Lo
              have hg0_in_ok : (GValEncl p0a p0b).ok = true := by
                have h := B.ok_pos hg0PosB; rwa [← hg0Lo_eq, B.ok_lowerBall] at h
              have hm_g0 := Bmem_GValEncl hmem_p0a hmem_p0b hp0a_nn
                (hp0b_half.trans (by norm_num)) ⟨hqp0_lo, hqp0_hi⟩
              have hg0_lb : (GValEncl p0a p0b).lbOf ≤ G_kern qp0 :=
                ((Bin_iff_Icc _ _).mp (hm_g0 hg0_in_ok)).1
              have hsd_pos : 0 < Real.sqrt qd := Real.sqrt_pos.mpr hqd0
              have hsd_le : Real.sqrt qd ≤ sdHi_val := Real.sqrt_le_sqrt hqd_dhEff
              exact (div_le_div_of_nonneg_left hg0_pos.le hsd_pos hsd_le).trans
                (div_le_div_of_nonneg_right hg0_lb hsd_pos.le)
            · rw [if_neg hc]
              exact div_nonneg (G_kern_nonneg hqp0_nn (hqp0_hi.trans (hp0b_half.trans (by norm_num))))
                (Real.sqrt_nonneg _)
          have hal_pos : 0 < b.alR := by linarith only [hb.al_gt_half]
          have hal_lt1 : b.alR < 1 := hb.al_lt_one
          have hlam_pos : 0 < b.lamR := lt_trans hb.mu_pos hb.mu_lt_lam
          set aS_val := 4 * b.alR * Real.sqrt ta.mid + (1 - b.alR) * g0OverSd_val
          set bS_val := 4 * b.alR * (cg_val * ta.mid)
          have hmem_aS : Bmem aS aS_val := by
            rw [← haS_eq]
            exact Bmem_add (Bmem_mul (Bmem_mul Bmem_four (Bmem_RatPair_toB b.al)) (Bmem_sqrtNonneg hmem_ta))
              (Bmem_mul (Bmem_sub Bmem_one (Bmem_RatPair_toB b.al)) hmem_g0Sd)
          have hmem_bS : Bmem bS bS_val := by
            rw [← hbS_eq]
            exact Bmem_mul (Bmem_mul Bmem_four (Bmem_RatPair_toB b.al)) (Bmem_mul hmem_cg hmem_ta)
          have hSp_lin : aS_val - bS_val * Real.sqrt qd ≤
              Spair_twoPt b.alR qp0 (1 - qt * qd) / Real.sqrt qd :=
            reg3a_Spair_div_sd_lower hal_pos hal_lt1 hta_nn hqt_lo hqd0 hqtd_256 hg0Sd_le hcg_8 hcg_bd
          set aT_val := aS_val + b.lamR * aD_val
          set bT_val := bS_val + b.lamR * bD_val
          have hmem_aT : Bmem aT aT_val := by
            rw [← haT_eq]; exact Bmem_add hmem_aS (Bmem_mul (Bmem_RatPair_toB b.lam) hmem_aD)
          have hmem_bT : Bmem bT bT_val := by
            rw [← hbT_eq]; exact Bmem_add hmem_bS (Bmem_mul (Bmem_RatPair_toB b.lam) hmem_bD)
          have hT_lin : aT_val - bT_val * Real.sqrt qd ≤
              (Spair_twoPt b.alR qp0 (1 - qt * qd) + b.lamR * D_twoPt qp0 (1 - qt * qd) qd) / Real.sqrt qd := by
            rw [add_div, mul_div_assoc]
            have hlamD := mul_le_mul_of_nonneg_left hD_lin hlam_pos.le
            dsimp only [aT_val, bT_val]
            linarith only [hSp_lin, hlamD]
          -- `sh_twoPt` linear upper bound in `√qd`
          set aSh_val := 1 - fSh_real p0a.mid
          set bShRaw_val := (Real.sqrt ta.mid / cL_real) * (1 - cg_val * Real.sqrt vHi_val)
          set bSh_val : ℝ := if B.nonneg bShRaw then bShRaw_val else 0
          have hmem_aSh : Bmem aSh aSh_val := by
            rw [← haSh_eq]; unfold aSh_val fSh_real
            exact Bmem_sub Bmem_one
              (Bmem_sub hmem_p0a (Bmem_div
                (Bmem_GArb hmem_p0a hp0a_nn ((hqp0_lo.trans hqp0_hi).trans (hp0b_half.trans (by norm_num))))
                (Bmem_mul Bmem_four Bmem_cL)))
          have hmem_bShRaw : Bmem bShRaw bShRaw_val := by
            rw [← hbShR_eq]
            exact Bmem_mul (Bmem_div (Bmem_sqrtNonneg hmem_ta) Bmem_cL)
              (Bmem_sub Bmem_one (Bmem_mul hmem_cg (Bmem_sqrtNonneg hmem_vHi)))
          have hmem_bSh : Bmem bSh bSh_val := by
            rw [← hbSh_eq]; dsimp only [bSh_val]
            by_cases hc : B.nonneg bShRaw = true
            · rw [if_pos hc, if_pos hc]; exact hmem_bShRaw
            · rw [if_neg hc, if_neg hc]; exact Bmem_zero
          have hbSh_nn : 0 ≤ bSh_val := by
            dsimp only [bSh_val]
            by_cases hc : B.nonneg bShRaw = true
            · rw [if_pos hc]; exact B.nonneg_sound hc hmem_bShRaw
            · rw [if_neg hc]
          have hsh_lin : sh_twoPt qp0 (1 - qt * qd) ≤ aSh_val - bSh_val * Real.sqrt qd := by
            have hf0_ge : fSh_real p0a.mid ≤ fSh_real qp0 :=
              fSh_real_strictMonoOn.monotoneOn
                ⟨hp0a_nn, (hqp0_lo.trans hqp0_hi).trans (hp0b_half.trans (by norm_num))⟩
                ⟨hqp0_nn, hqp0_hi.trans (hp0b_half.trans (by norm_num))⟩ hqp0_lo
            unfold sh_twoPt
            dsimp only [bSh_val]
            by_cases hc : B.nonneg bShRaw = true
            · rw [if_pos hc]
              have hbR_nn : 0 ≤ bShRaw_val := B.nonneg_sound hc hmem_bShRaw
              have hf1_ub := fSh_one_sub_v_upper hqv_nn hqtd_256 hcg_bd
              dsimp only at hf1_ub
              have hsv_le : Real.sqrt (qt * qd) ≤ Real.sqrt vHi_val := Real.sqrt_le_sqrt hqv_le_vHi
              have hcg_step : 1 - cg_val * Real.sqrt vHi_val ≤ 1 - cg_val * Real.sqrt (qt * qd) := by
                have hm := mul_le_mul_of_nonneg_left hsv_le hcg_pos.le
                linarith only [hm]
              have hsv_eq : Real.sqrt (qt * qd) = Real.sqrt qt * Real.sqrt qd := Real.sqrt_mul hqt_nn qd
              have hta_le_qt : Real.sqrt ta.mid / cL_real ≤ Real.sqrt qt / cL_real :=
                div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hqt_lo) cL_real_pos.le
              have hbR_step : bShRaw_val * Real.sqrt qd ≤
                  (Real.sqrt (qt * qd) / cL_real) * (1 - cg_val * Real.sqrt (qt * qd)) := by
                rcases eq_or_lt_of_le (Real.sqrt_nonneg ta.mid) with hsta0 | hsta_pos
                · have hb0 : bShRaw_val = 0 := by dsimp [bShRaw_val]; rw [← hsta0]; ring
                  rw [hb0, zero_mul]
                  have h16 : Real.sqrt (qt * qd) ≤ 1 / 16 := by
                    have hle : Real.sqrt (qt * qd) ≤ Real.sqrt ((1 / 16 : ℝ) ^ 2) :=
                      Real.sqrt_le_sqrt (by linarith only [hqtd_256])
                    rwa [Real.sqrt_sq (by norm_num)] at hle
                  have hcg16 : cg_val * Real.sqrt (qt * qd) ≤ 1 := by
                    calc cg_val * Real.sqrt (qt * qd) ≤ cg_val * (1 / 16) :=
                          mul_le_mul_of_nonneg_left h16 hcg_pos.le
                      _ ≤ cg_val * (1 / 8) := mul_le_mul_of_nonneg_left (by norm_num) hcg_pos.le
                      _ ≤ 1 := hcg_8.le
                  exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) cL_real_pos.le) (sub_nonneg.mpr hcg16)
                · have hfac_nn : 0 ≤ 1 - cg_val * Real.sqrt vHi_val :=
                    nonneg_of_mul_nonneg_right hbR_nn (div_pos hsta_pos cL_real_pos)
                  have hm := mul_le_mul hta_le_qt hcg_step hfac_nn
                    (div_nonneg (Real.sqrt_nonneg _) cL_real_pos.le)
                  have hm_sd := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg qd)
                  have hrw1 : ((Real.sqrt ta.mid / cL_real) * (1 - cg_val * Real.sqrt vHi_val)) * Real.sqrt qd =
                      bShRaw_val * Real.sqrt qd := rfl
                  have hrw2 : ((Real.sqrt qt / cL_real) * (1 - cg_val * Real.sqrt (qt * qd))) * Real.sqrt qd =
                      (Real.sqrt (qt * qd) / cL_real) * (1 - cg_val * Real.sqrt (qt * qd)) := by
                    rw [hsv_eq]; ring
                  rwa [hrw1, hrw2] at hm_sd
              dsimp only [aSh_val]
              linarith only [hf0_ge, hf1_ub, hbR_step]
            · rw [if_neg hc]
              have hf1_le1 : fSh_real (1 - qt * qd) ≤ 1 := by
                calc fSh_real (1 - qt * qd)
                    ≤ fSh_real 1 := fSh_real_strictMonoOn.monotoneOn
                        ⟨(hp0a_nn.trans hqp0_lo).trans hqp01.le, hqp1_le1⟩ ⟨zero_le_one, le_rfl⟩ hqp1_le1
                  _ = 1 := by unfold fSh_real; rw [G_kern_one]; norm_num
              dsimp only [aSh_val]; linarith only [hf0_ge, hf1_le1]
          -- Certified `okPos` & `quadMinInterval` combination
          obtain ⟨ds2_val, hmem_ds2', hds2_ge, hds2_le⟩ :=
            dOverS2Arb_subbox_bound hb hSub.ex_x2 hSub.b2_lo hdl_qd hqd0 hqd16
          rw [hds2_eq] at hmem_ds2'
          have hbD_nn : 0 ≤ bD_val := B.nonneg_sound hbD_nnB hmem_bD
          have hbS_nn : 0 ≤ bS_val := by
            dsimp [bS_val]; exact mul_nonneg (mul_nonneg (by norm_num) hal_pos.le)
              (mul_nonneg hcg_pos.le hta_nn)
          have hbT_nn : 0 ≤ bT_val := add_nonneg hbS_nn (mul_nonneg hlam_pos.le hbD_nn)
          have hD_hi_pos : 0 < aD_val - bD_val * sdHi_val :=
            B.pos_sound hD_posB (Bmem_sub hmem_aD (Bmem_mul hmem_bD hmem_sdHi))
          have hS_hi_nn : 0 ≤ aS_val - bS_val * sdHi_val :=
            B.nonneg_sound hS_nnB (Bmem_sub hmem_aS (Bmem_mul hmem_bS hmem_sdHi))
          have hT_hi_nn : 0 ≤ aT_val - bT_val * sdHi_val := by
            have hlam_hi := mul_nonneg hlam_pos.le hD_hi_pos.le
            dsimp only [aT_val, bT_val]; linarith only [hS_hi_nn, hlam_hi]
          have hSh_hi_pos : 0 < aSh_val - bSh_val * sdHi_val :=
            B.pos_sound hSh_posB (Bmem_sub hmem_aSh (Bmem_mul hmem_bSh hmem_sdHi))
          have hmem_q0 : Bmem q0 (ds2_val * (aD_val * aT_val) - b.muR * aSh_val ^ 2) := by
            rw [← hq0_eq]
            exact Bmem_sub (Bmem_mul hmem_ds2' (Bmem_mul hmem_aD hmem_aT))
              (Bmem_mul (Bmem_RatPair_toB b.mu) (Bmem_sq hmem_aSh))
          have hmem_q1 : Bmem q1
              (-(ds2_val * (aD_val * bT_val + bD_val * aT_val)) +
                (2 * b.muR) * (aSh_val * bSh_val)) := by
            rw [← hq1_eq]
            exact Bmem_add
              (Bmem_neg (Bmem_mul hmem_ds2'
                (Bmem_add (Bmem_mul hmem_aD hmem_bT) (Bmem_mul hmem_bD hmem_aT))))
              (Bmem_mul (Bmem_mul Bmem_two (Bmem_RatPair_toB b.mu)) (Bmem_mul hmem_aSh hmem_bSh))
          have hmem_q2 : Bmem q2 (ds2_val * (bD_val * bT_val) - b.muR * bSh_val ^ 2) := by
            rw [← hq2_eq]
            exact Bmem_sub (Bmem_mul hmem_ds2' (Bmem_mul hmem_bD hmem_bT))
              (Bmem_mul (Bmem_RatPair_toB b.mu) (Bmem_sq hmem_bSh))
          obtain ⟨y, hy_mem, hy_le⟩ := quadMinInterval_sound hmem_q0 hmem_q1 hmem_q2 hmem_sdLo hmem_sdHi
            ⟨Real.sqrt_le_sqrt hdl_qd, Real.sqrt_le_sqrt hqd_dhEff⟩
          rw [hpMin_eq] at hy_mem
          have hy_pos : 0 < y := B.pos_sound hpMinPosB hy_mem
          have hscale_eq : qd * ((D_twoPt qp0 (1 - qt * qd) qd / Real.sqrt qd) *
              ((Spair_twoPt b.alR qp0 (1 - qt * qd) + b.lamR * D_twoPt qp0 (1 - qt * qd) qd) / Real.sqrt qd)) ≤
              D_twoPt qp0 (1 - qt * qd) qd *
                (Spair_twoPt b.alR qp0 (1 - qt * qd) + b.lamR * D_twoPt qp0 (1 - qt * qd) qd) := by
            apply le_of_eq
            set A := D_twoPt qp0 (1 - qt * qd) qd
            set B_term := Spair_twoPt b.alR qp0 (1 - qt * qd) + b.lamR * A
            calc qd * ((A / Real.sqrt qd) * (B_term / Real.sqrt qd))
                = qd * ((A * B_term) / (Real.sqrt qd * Real.sqrt qd)) := by rw [div_mul_div_comm]
              _ = qd * (A * B_term) / qd := by rw [Real.mul_self_sqrt hqd0.le]; ring
              _ = A * B_term := mul_div_cancel_left₀ _ hqd0.ne'
          exact quad_twoPt_combine hqd0 hqd2 hb.mu_pos (by linarith only [hds2_ge]) hds2_le
            (Real.sqrt_le_sqrt hqd_dhEff) hbD_nn hD_hi_pos hbT_nn hT_hi_nn hbSh_nn hSh_hi_pos
            hD_lin hT_lin hsh_nn hsh_lin hscale_eq hy_pos hy_le
    · rw [if_neg htag1] at hLeaf; cases hLeaf

private theorem reg3b_quad_sound_aux {b : BandSpec} (hb : b.Valid)
    (h3b : C2Cover (fun p0a p0b va vb _ _ tag =>
        checkReg3bQuadLeaf b.al.toB b.mu.toB p0a p0b va vb b.dLo.toB.lowerBall b.dHi.toB.upperBall tag)
      B.zero pMid B.zero delta1 b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ 1 / 2 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1)
    (h3b_cond : 1024 * d ≤ 1 - p1) :
    TwoPtIneqAux b.alR b.muR b.lamR p0 p1 d := by
  have hdE := BandSpec_dEndpoints hb
  obtain ⟨_, _, _, hcg_pos, _, hcg_8, _, _, _, _, hcg_bd, _⟩ := fastCD0_props
  have hmem_cg0 : Bmem fastCD0.cgHi fastCD0.cgHi.ubOf := Bmem_ubOf _
  generalize hcg_val_eq : fastCD0.cgHi.ubOf = cg_val at hmem_cg0 hcg_pos hcg_8 hcg_bd
  clear hcg_val_eq
  set v_pt := 1 - p1
  have hv_pt_nn : 0 ≤ v_pt := by dsimp [v_pt]; linarith only [hp.2.2.2]
  have hv_pt_256 : v_pt ≤ 1 / 256 := by dsimp [v_pt]; linarith only [hp.2.2.1]
  have hp1_eq : 1 - v_pt = p1 := by dsimp [v_pt]; ring
  rw [← hp1_eq]
  refine C2Cover_sound_exact
    (P := fun qp0 qv qd =>
      0 < qd → b.dLoR ≤ qd → qd ≤ b.dHiR → 1024 * qd ≤ qv →
      TwoPtIneqAux b.alR b.muR b.lamR qp0 (1 - qv) qd)
    h3b ⟨BExact_zero, BExact_pMid, BExact_zero, BExact_delta1, hdE.1, hdE.2.1⟩
    ?_ p0 v_pt d
    ⟨by rw [mid_zero]; exact hp.1, by rw [mid_pMid]; exact hp.2.1⟩
    ⟨by rw [mid_zero]; exact hv_pt_nn, by rw [mid_delta1]; exact hv_pt_256⟩
    ⟨hdE.2.2.1.trans hd.2.1, hd.2.2.trans hdE.2.2.2.1⟩
    hd.1 hd.2.1 hd.2.2 h3b_cond
  intro p0a p0b va vb _dlZ _dhZ tag qp0 qv qd hLeaf hSub hqd0 hqdLo hqdHi hqv_1024
  have hp0a_nn : 0 ≤ p0a.mid := by have := hSub.b0_lo; rwa [mid_zero] at this
  have hp0b_half : p0b.mid ≤ 1 / 2 := by have := hSub.b0_hi; rwa [mid_pMid] at this
  have hva_nn : 0 ≤ va.mid := by have := hSub.b1_lo; rwa [mid_zero] at this
  have hvb_256 : vb.mid ≤ 1 / 256 := by have := hSub.b1_hi; rwa [mid_delta1] at this
  have hqp0_lo : p0a.mid ≤ qp0 := hSub.u0_lo
  have hqp0_hi : qp0 ≤ p0b.mid := hSub.u0_hi
  have hqv_lo  : va.mid ≤ qv   := hSub.u1_lo
  have hqv_hi  : qv ≤ vb.mid   := hSub.u1_hi
  have hqv_256 : qv ≤ 1 / 256  := hqv_hi.trans hvb_256
  have hqv_pos : 0 < qv := lt_of_lt_of_le (by positivity) hqv_1024
  set dLoB := b.dLo.toB.lowerBall
  set dHiB := b.dHi.toB.upperBall
  have hdLo_qd : dLoB.mid ≤ qd := hdE.2.2.1.trans hqdLo
  have hqd_dHi : qd ≤ dHiB.mid := hqdHi.trans hdE.2.2.2.1
  have hdHi_lt16 : dHiB.mid < 1 / 16 := hdE.2.2.2.2.1
  have hqd16 : qd ≤ 1 / 16 := hqd_dHi.trans hdHi_lt16.le
  have hqd2  : qd ≤ 1 / 2  := hqd16.trans (by norm_num)
  have hqp0_nn : 0 ≤ qp0 := hp0a_nn.trans hqp0_lo
  have hqp01   : qp0 < 1 - qv := by linarith only [hqp0_hi, hp0b_half, hqv_256]
  have hqp1_le1 : 1 - qv ≤ 1 := by linarith only [hqv_pos]
  have hD_nn : 0 ≤ D_twoPt qp0 (1 - qv) qd :=
    D_twoPt_nonneg hqp0_nn hqp01.le hqp1_le1 hqd0.le (hqd2.trans (by norm_num))
  have hsh_nn : 0 ≤ sh_twoPt qp0 (1 - qv) :=
    sh_twoPt_nonneg hqp0_nn hqp01.le hqp1_le1
  refine ⟨hD_nn, ?_⟩
  have hmem_p0a := hSub.ex_x0.bmem_mid
  have hmem_p0b := hSub.ex_y0.bmem_mid
  have hmem_va  := hSub.ex_x1.bmem_mid
  have hmem_vb  := hSub.ex_y1.bmem_mid
  have hmem_dLo := hdE.1.bmem_mid
  have hmem_dHi := hdE.2.1.bmem_mid
  change checkReg3bQuadLeaf b.al.toB b.mu.toB p0a p0b va vb dLoB dHiB tag = true at hLeaf
  unfold checkReg3bQuadLeaf at hLeaf
  have hmem_cg : Bmem fastCD0.cgHi cg_val := hmem_cg0
  generalize hcgB_eq : fastCD0.cgHi = cgHiB at hLeaf hmem_cg
  clear hcgB_eq hmem_cg0
  by_cases htag0 : (tag == 0) = true
  · -- Tag 0: Empty intersection `qv ≤ vb < 1024 * dLo ≤ 1024 * qd ≤ qv`
    rw [if_pos htag0] at hLeaf
    have hlt : vb.mid < 1024 * dLoB.mid :=
      B.lt_sound hLeaf hmem_vb (Bmem_mul (by simpa using Bmem_ofInt 1024) hmem_dLo)
    linarith only [hlt, hdLo_qd, hqv_1024, hqv_hi]
  · rw [if_neg htag0] at hLeaf
    by_cases htag1 : (tag == 1) = true
    · rw [if_pos htag1] at hLeaf
      dsimp only at hLeaf
      generalize hds2_eq   : dOverS2Arb dLoB = ds2Lo at *
      generalize hp1Lo_eq  : B.sub B.one vb = p1Lo at *
      generalize hp1Hi_eq  : B.sub B.one va = p1Hi at *
      generalize hzHi_eq   : B.sub p1Hi p0a = zHi at *
      generalize hsvLo_eq  : B.sqrtNonneg va = svLo at *
      generalize hsvHi_eq  : B.sqrtNonneg vb = svHi at *
      generalize hz0Lo_eq  : B.sub B.one p0b = z0Lo at *
      generalize haD_eq    : B.div (B.mul B.two z0Lo)
        (B.add (B.sqrt (B.add B.one (B.mul (B.ofRat 1 1024) z0Lo))) B.one) = aD at *
      generalize hgpLo_eq  : (GDerivPt (B.add p0b (B.mul dHiB zHi))).lowerBall = gpLo at *
      generalize hcSqrt_eq : (B.div B.four (B.add (B.sqrt p1Lo)
        (B.sqrt (B.sub p1Lo (B.mul dHiB zHi))))).upperBall = cSqrtHi at *
      generalize hbD_eq    : B.add (B.mul (B.div zHi B.two) (B.sub (B.add fourL cSqrtHi) gpLo))
        svHi = bD at *
      generalize hg0Lo_eq  : (GValEncl p0a p0b).lowerBall = g0Lo at *
      generalize hg0Sv_eq  : (if band (B.pos g0Lo) (B.pos svHi) then B.div g0Lo svHi else B.zero) = g0OverSv at *
      generalize haS_eq    : B.add (B.mul B.four b.al.toB)
        (B.mul (B.sub B.one b.al.toB) g0OverSv) = aS at *
      generalize hbS_eq    : B.mul (B.mul B.four b.al.toB) cgHiB = bS at *
      generalize haSh_eq   : B.sub B.one (B.sub p0a (B.div (GArb p0a) fourL)) = aSh at *
      generalize hbShR_eq  : B.mul (B.div B.one cL)
        (B.sub B.one (B.mul cgHiB svHi)) = bShRaw at *
      generalize hbSh_eq   : (if B.nonneg bShRaw then bShRaw else B.zero) = bSh at *
      generalize hq0_eq    : B.sub (B.mul ds2Lo (B.mul aD aS)) (B.mul b.mu.toB (B.sq aSh)) = q0 at *
      generalize hq1_eq    : B.add (B.neg (B.mul ds2Lo (B.add (B.mul aD bS) (B.mul bD aS))))
        (B.mul (B.mul B.two b.mu.toB) (B.mul aSh bSh)) = q1 at *
      generalize hq2_eq    : B.sub (B.mul ds2Lo (B.mul bD bS)) (B.mul b.mu.toB (B.sq bSh)) = q2 at *
      generalize hpMin_eq  : quadMinInterval q0 q1 q2 svLo svHi = pMin at *
      obtain ⟨hokPosB, hpMinPosB⟩ := band_eq_true_iff.mp hLeaf
      obtain ⟨hbD_nnB, hD_posB, hS_nnB, hSh_posB⟩ :=
        let ⟨h1, r1⟩ := band_eq_true_iff.mp hokPosB
        let ⟨h2, r2⟩ := band_eq_true_iff.mp r1
        let ⟨h3, h4⟩ := band_eq_true_iff.mp r2
        (⟨h1, h2, h3, h4⟩ :
          B.nonneg bD = true ∧
          B.pos (B.sub aD (B.mul bD svHi)) = true ∧
          B.nonneg (B.sub aS (B.mul bS svHi)) = true ∧
          B.pos (B.sub aSh (B.mul bSh svHi)) = true)
      -- `.ok = true` extractions from `bD`
      have hbD_ok' : (B.add (B.mul (B.div zHi B.two) (B.sub (B.add fourL cSqrtHi) gpLo)) svHi).ok = true := by
        rw [hbD_eq]; exact B.ok_nonneg hbD_nnB
      have hcSqrt_in_ok : (B.div B.four (B.add (B.sqrt p1Lo)
          (B.sqrt (B.sub p1Lo (B.mul dHiB zHi))))).ok = true := by
        have h := ok_of_add_right (ok_of_sub_left (B.ok_mul (ok_of_add_left hbD_ok')).2)
        rwa [← hcSqrt_eq, B.ok_upperBall] at h
      have hgpLo_in_ok : (GDerivPt (B.add p0b (B.mul dHiB zHi))).ok = true := by
        have h := ok_of_sub_right (B.ok_mul (ok_of_add_left hbD_ok')).2
        rwa [← hgpLo_eq, B.ok_lowerBall] at h
      have hp1d_sqrt_ok : (B.sqrt (B.sub p1Lo (B.mul dHiB zHi))).ok = true :=
        ok_of_add_right (B.ok_div hcSqrt_in_ok).2.1
      have hsvHi_ok : svHi.ok = true := ok_of_add_right hbD_ok'
      -- Real values and `Bmem` witnesses
      set p1Lo_val := 1 - vb.mid
      set p1Hi_val := 1 - va.mid
      set zHi_val := p1Hi_val - p0a.mid
      set svLo_val := Real.sqrt va.mid
      set svHi_val := svHi.ubOf
      set z0Lo_val := 1 - p0b.mid
      set aD_val := (2 * z0Lo_val) / (Real.sqrt (1 + (1 / 1024) * z0Lo_val) + 1)
      set gpLo_val := (GDerivPt (B.add p0b (B.mul dHiB zHi))).lbOf
      set cSqrtHi_val := (B.div B.four (B.add (B.sqrt p1Lo)
        (B.sqrt (B.sub p1Lo (B.mul dHiB zHi))))).ubOf
      set bD_val := (zHi_val / 2) * ((4 * cL_real + cSqrtHi_val) - gpLo_val) + svHi_val
      have hmem_p1Lo : Bmem p1Lo p1Lo_val := by rw [← hp1Lo_eq]; exact Bmem_sub Bmem_one hmem_vb
      have hmem_p1Hi : Bmem p1Hi p1Hi_val := by rw [← hp1Hi_eq]; exact Bmem_sub Bmem_one hmem_va
      have hmem_zHi  : Bmem zHi zHi_val   := by rw [← hzHi_eq];  exact Bmem_sub hmem_p1Hi hmem_p0a
      have hmem_svLo : Bmem svLo svLo_val := by rw [← hsvLo_eq]; exact Bmem_sqrtNonneg hmem_va
      have hmem_svHi : Bmem svHi svHi_val := Bmem_ubOf svHi
      have hsv_le_svHi : Real.sqrt qv ≤ svHi_val := by
        have hm_svb : Bmem svHi (Real.sqrt vb.mid) := by
          rw [← hsvHi_eq]; exact Bmem_sqrtNonneg hmem_vb
        exact (Real.sqrt_le_sqrt hqv_hi).trans (((Bin_iff_Icc _ _).mp (hm_svb hsvHi_ok)).2)
      have hmem_z0Lo : Bmem z0Lo z0Lo_val := by rw [← hz0Lo_eq]; exact Bmem_sub Bmem_one hmem_p0b
      have hmem_aD : Bmem aD aD_val := by
        rw [← haD_eq]
        exact Bmem_div (Bmem_mul Bmem_two hmem_z0Lo)
          (Bmem_add (Bmem_sqrt (Bmem_add Bmem_one
            (Bmem_mul (by simpa using Bmem_ofRat 1 1024) hmem_z0Lo))) Bmem_one)
      have hmem_gpLo : Bmem gpLo gpLo_val := by rw [← hgpLo_eq]; exact Bmem_lowerBall_lbOf _
      have hmem_cSqrt : Bmem cSqrtHi cSqrtHi_val := by rw [← hcSqrt_eq]; exact Bmem_upperBall_ubOf _
      have hmem_bD : Bmem bD bD_val := by
        rw [← hbD_eq]
        exact Bmem_add
          (Bmem_mul (Bmem_div hmem_zHi Bmem_two)
            (Bmem_sub (Bmem_add (Bmem_mul Bmem_four Bmem_cL) hmem_cSqrt) hmem_gpLo))
          hmem_svHi
      -- Domain positivity
      have hp1d_pos : 0 < p1Lo_val - dHiB.mid * zHi_val := by
        obtain ⟨hok_s, hv_s⟩ := B.ok_sqrt hp1d_sqrt_ok
        exact pos_of_sqrtV hv_s ((Bmem_sub hmem_p1Lo (Bmem_mul hmem_dHi hmem_zHi)) hok_s)
      have hp0d_lt1 : p0b.mid + dHiB.mid * zHi_val < 1 :=
        lt_one_of_GDerivPt_ok (Bmem_add hmem_p0b (Bmem_mul hmem_dHi hmem_zHi)) hgpLo_in_ok
      have hp1Lo_le : p1Lo_val ≤ 1 - qv := by dsimp [p1Lo_val]; linarith only [hqv_hi]
      have hzHi_ge  : (1 - qv) - qp0 ≤ zHi_val := by dsimp [zHi_val, p1Hi_val]; linarith only [hqv_lo, hqp0_lo]
      have hcSqrt_ge : 4 / (Real.sqrt p1Lo_val + Real.sqrt (p1Lo_val - dHiB.mid * zHi_val)) ≤
          cSqrtHi_val := by
        have hm := Bmem_div Bmem_four
          (Bmem_add (Bmem_sqrt hmem_p1Lo)
            (Bmem_sqrt (Bmem_sub hmem_p1Lo (Bmem_mul hmem_dHi hmem_zHi))))
        exact ((Bin_iff_Icc _ _).mp (hm hcSqrt_in_ok)).2
      have hgpLo_le : gpLo_val ≤ G_deriv1 (p0b.mid + dHiB.mid * zHi_val) := by
        have hzHi_pos : 0 < zHi_val := by linarith only [hqp01, hzHi_ge]
        have hdHi_pos : 0 < dHiB.mid := lt_of_lt_of_le hqd0 hqd_dHi
        have hp0d_nn : 0 ≤ p0b.mid + dHiB.mid * zHi_val :=
          add_nonneg (hqp0_nn.trans hqp0_hi) (mul_nonneg hdHi_pos.le hzHi_pos.le)
        have hm := Bmem_GDerivPt (Bmem_add hmem_p0b (Bmem_mul hmem_dHi hmem_zHi))
          hp0d_nn hp0d_lt1
        exact ((Bin_iff_Icc _ _).mp (hm hgpLo_in_ok)).1
      have hD_lin : aD_val - bD_val * Real.sqrt qv ≤
          D_twoPt qp0 (1 - qv) qd / (qd / Real.sqrt qv) :=
        reg3b_D_div_d_over_sv_lower hqp0_nn hqp0_hi hp0b_half hqd0 hqd_dHi hqv_1024 hqv_256
          hsv_le_svHi hp1Lo_le hzHi_ge hp1d_pos hp0d_lt1 hcSqrt_ge hgpLo_le
      -- `Spair` linear bound in `√qv`
      have hmem_g0Lo : Bmem g0Lo (GValEncl p0a p0b).lbOf := by
        rw [← hg0Lo_eq]; exact Bmem_lowerBall_lbOf _
      set g0OverSv_val : ℝ :=
        if band (B.pos g0Lo) (B.pos svHi) then (GValEncl p0a p0b).lbOf / svHi_val else 0
      have hmem_g0Sv : Bmem g0OverSv g0OverSv_val := by
        rw [← hg0Sv_eq]; dsimp only [g0OverSv_val]
        by_cases hc : band (B.pos g0Lo) (B.pos svHi) = true
        · rw [if_pos hc, if_pos hc]; exact Bmem_div hmem_g0Lo hmem_svHi
        · rw [if_neg hc, if_neg hc]; exact Bmem_zero
      have hg0Sv_le : g0OverSv_val ≤ G_kern qp0 / Real.sqrt qv := by
        dsimp only [g0OverSv_val]
        by_cases hc : band (B.pos g0Lo) (B.pos svHi) = true
        · rw [if_pos hc]
          obtain ⟨hg0PosB, _⟩ := band_eq_true_iff.mp hc
          have hg0_pos : 0 < (GValEncl p0a p0b).lbOf := B.pos_sound hg0PosB hmem_g0Lo
          have hg0_in_ok : (GValEncl p0a p0b).ok = true := by
            have h := B.ok_pos hg0PosB; rwa [← hg0Lo_eq, B.ok_lowerBall] at h
          have hm_g0 := Bmem_GValEncl hmem_p0a hmem_p0b hp0a_nn
            (hp0b_half.trans (by norm_num)) ⟨hqp0_lo, hqp0_hi⟩
          have hg0_lb : (GValEncl p0a p0b).lbOf ≤ G_kern qp0 :=
            ((Bin_iff_Icc _ _).mp (hm_g0 hg0_in_ok)).1
          have hsv_pos : 0 < Real.sqrt qv := Real.sqrt_pos.mpr hqv_pos
          exact (div_le_div_of_nonneg_left hg0_pos.le hsv_pos hsv_le_svHi).trans
            (div_le_div_of_nonneg_right hg0_lb hsv_pos.le)
        · rw [if_neg hc]
          exact div_nonneg (G_kern_nonneg hqp0_nn (hqp0_hi.trans (hp0b_half.trans (by norm_num))))
            (Real.sqrt_nonneg _)
      have hal_pos : 0 < b.alR := by linarith only [hb.al_gt_half]
      have hal_lt1 : b.alR < 1 := hb.al_lt_one
      have hlam_pos : 0 < b.lamR := lt_trans hb.mu_pos hb.mu_lt_lam
      set aS_val := 4 * b.alR + (1 - b.alR) * g0OverSv_val
      set bS_val := 4 * b.alR * cg_val
      have hmem_aS : Bmem aS aS_val := by
        rw [← haS_eq]
        exact Bmem_add (Bmem_mul Bmem_four (Bmem_RatPair_toB b.al))
          (Bmem_mul (Bmem_sub Bmem_one (Bmem_RatPair_toB b.al)) hmem_g0Sv)
      have hmem_bS : Bmem bS bS_val := by
        rw [← hbS_eq]
        exact Bmem_mul (Bmem_mul Bmem_four (Bmem_RatPair_toB b.al)) hmem_cg
      have hS_lin : aS_val - bS_val * Real.sqrt qv ≤ Spair_twoPt b.alR qp0 (1 - qv) / Real.sqrt qv := by
        have hsv_pos : 0 < Real.sqrt qv := Real.sqrt_pos.mpr hqv_pos
        have hg1 := G_kern_one_sub_v_lower hqv_pos.le hqv_256 hcg_bd
        dsimp only at hg1
        have hg1_div : 4 - 4 * cg_val * Real.sqrt qv ≤ G_kern (1 - qv) / Real.sqrt qv := by
          rw [le_div_iff₀ hsv_pos]
          have hlhs : (4 - 4 * cg_val * Real.sqrt qv) * Real.sqrt qv =
              4 * Real.sqrt qv * (1 - cg_val * Real.sqrt qv) := by ring
          rw [hlhs]; exact hg1
        have h1 := mul_le_mul_of_nonneg_left hg1_div hal_pos.le
        have h2 := mul_le_mul_of_nonneg_left hg0Sv_le (by linarith only [hal_lt1] : 0 ≤ 1 - b.alR)
        unfold Spair_twoPt
        rw [add_div, mul_div_assoc, mul_div_assoc]
        dsimp only [aS_val, bS_val]
        linarith only [h1, h2]
      -- `sh_twoPt` linear upper bound in `√qv`
      set aSh_val := 1 - fSh_real p0a.mid
      set bShRaw_val := (1 / cL_real) * (1 - cg_val * svHi_val)
      set bSh_val : ℝ := if B.nonneg bShRaw then bShRaw_val else 0
      have hmem_aSh : Bmem aSh aSh_val := by
        rw [← haSh_eq]; unfold aSh_val fSh_real
        exact Bmem_sub Bmem_one
          (Bmem_sub hmem_p0a (Bmem_div
            (Bmem_GArb hmem_p0a hp0a_nn ((hqp0_lo.trans hqp0_hi).trans (hp0b_half.trans (by norm_num))))
            (Bmem_mul Bmem_four Bmem_cL)))
      have hmem_bShRaw : Bmem bShRaw bShRaw_val := by
        rw [← hbShR_eq]
        exact Bmem_mul (Bmem_div Bmem_one Bmem_cL) (Bmem_sub Bmem_one (Bmem_mul hmem_cg hmem_svHi))
      have hmem_bSh : Bmem bSh bSh_val := by
        rw [← hbSh_eq]; dsimp only [bSh_val]
        by_cases hc : B.nonneg bShRaw = true
        · rw [if_pos hc, if_pos hc]; exact hmem_bShRaw
        · rw [if_neg hc, if_neg hc]; exact Bmem_zero
      have hbSh_nn : 0 ≤ bSh_val := by
        dsimp only [bSh_val]
        by_cases hc : B.nonneg bShRaw = true
        · rw [if_pos hc]; exact B.nonneg_sound hc hmem_bShRaw
        · rw [if_neg hc]
      have hsh_lin : sh_twoPt qp0 (1 - qv) ≤ aSh_val - bSh_val * Real.sqrt qv := by
        have hf0_ge : fSh_real p0a.mid ≤ fSh_real qp0 :=
          fSh_real_strictMonoOn.monotoneOn
            ⟨hp0a_nn, (hqp0_lo.trans hqp0_hi).trans (hp0b_half.trans (by norm_num))⟩
            ⟨hqp0_nn, hqp0_hi.trans (hp0b_half.trans (by norm_num))⟩ hqp0_lo
        unfold sh_twoPt
        dsimp only [bSh_val]
        by_cases hc : B.nonneg bShRaw = true
        · rw [if_pos hc]
          have hf1_ub := fSh_one_sub_v_upper hqv_pos.le hqv_256 hcg_bd
          dsimp only at hf1_ub
          have hcg_step : 1 - cg_val * svHi_val ≤ 1 - cg_val * Real.sqrt qv := by
            have hm := mul_le_mul_of_nonneg_left hsv_le_svHi hcg_pos.le
            linarith only [hm]
          have hbR_step : bShRaw_val * Real.sqrt qv ≤
              (Real.sqrt qv / cL_real) * (1 - cg_val * Real.sqrt qv) := by
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcg_step (div_nonneg zero_le_one cL_real_pos.le))
              (Real.sqrt_nonneg qv)
            have hrw : ((1 / cL_real) * (1 - cg_val * Real.sqrt qv)) * Real.sqrt qv =
                (Real.sqrt qv / cL_real) * (1 - cg_val * Real.sqrt qv) := by ring
            rwa [hrw] at hm
          dsimp only [aSh_val, bShRaw_val] at *
          linarith only [hf0_ge, hf1_ub, hbR_step]
        · rw [if_neg hc]
          have hf1_le1 : fSh_real (1 - qv) ≤ 1 := by
            calc fSh_real (1 - qv)
                ≤ fSh_real 1 := fSh_real_strictMonoOn.monotoneOn
                    ⟨hqp0_nn.trans hqp01.le, hqp1_le1⟩ ⟨zero_le_one, le_rfl⟩ hqp1_le1
              _ = 1 := by unfold fSh_real; rw [G_kern_one]; norm_num
          dsimp only [aSh_val]; linarith only [hf0_ge, hf1_le1]
      -- Certified `okPos` & `quadMinInterval` combination
      obtain ⟨ds2_val, hmem_ds2', hds2_ge, hds2_le⟩ :=
        dOverS2Arb_subbox_bound hb hdE.1 le_rfl hdLo_qd hqd0 hqd16
      rw [hds2_eq] at hmem_ds2'
      have hbD_nn : 0 ≤ bD_val := B.nonneg_sound hbD_nnB hmem_bD
      have hbS_nn : 0 ≤ bS_val := by
        dsimp [bS_val]; exact mul_nonneg (mul_nonneg (by norm_num) hal_pos.le) hcg_pos.le
      have hD_hi_pos : 0 < aD_val - bD_val * svHi_val :=
        B.pos_sound hD_posB (Bmem_sub hmem_aD (Bmem_mul hmem_bD hmem_svHi))
      have hS_hi_nn : 0 ≤ aS_val - bS_val * svHi_val :=
        B.nonneg_sound hS_nnB (Bmem_sub hmem_aS (Bmem_mul hmem_bS hmem_svHi))
      have hSh_hi_pos : 0 < aSh_val - bSh_val * svHi_val :=
        B.pos_sound hSh_posB (Bmem_sub hmem_aSh (Bmem_mul hmem_bSh hmem_svHi))
      have hmem_q0 : Bmem q0 (ds2_val * (aD_val * aS_val) - b.muR * aSh_val ^ 2) := by
        rw [← hq0_eq]
        exact Bmem_sub (Bmem_mul hmem_ds2' (Bmem_mul hmem_aD hmem_aS))
          (Bmem_mul (Bmem_RatPair_toB b.mu) (Bmem_sq hmem_aSh))
      have hmem_q1 : Bmem q1
          (-(ds2_val * (aD_val * bS_val + bD_val * aS_val)) +
            (2 * b.muR) * (aSh_val * bSh_val)) := by
        rw [← hq1_eq]
        exact Bmem_add
          (Bmem_neg (Bmem_mul hmem_ds2'
            (Bmem_add (Bmem_mul hmem_aD hmem_bS) (Bmem_mul hmem_bD hmem_aS))))
          (Bmem_mul (Bmem_mul Bmem_two (Bmem_RatPair_toB b.mu)) (Bmem_mul hmem_aSh hmem_bSh))
      have hmem_q2 : Bmem q2 (ds2_val * (bD_val * bS_val) - b.muR * bSh_val ^ 2) := by
        rw [← hq2_eq]
        exact Bmem_sub (Bmem_mul hmem_ds2' (Bmem_mul hmem_bD hmem_bS))
          (Bmem_mul (Bmem_RatPair_toB b.mu) (Bmem_sq hmem_bSh))
      obtain ⟨y, hy_mem, hy_le⟩ := quadMinInterval_sound hmem_q0 hmem_q1 hmem_q2 hmem_svLo hmem_svHi
        ⟨Real.sqrt_le_sqrt hqv_lo, hsv_le_svHi⟩
      rw [hpMin_eq] at hy_mem
      have hy_pos : 0 < y := B.pos_sound hpMinPosB hy_mem
      have hscale_le : qd * ((D_twoPt qp0 (1 - qv) qd / (qd / Real.sqrt qv)) *
          (Spair_twoPt b.alR qp0 (1 - qv) / Real.sqrt qv)) ≤
          D_twoPt qp0 (1 - qv) qd *
            (Spair_twoPt b.alR qp0 (1 - qv) + b.lamR * D_twoPt qp0 (1 - qv) qd) := by
        have hlhs : qd * ((D_twoPt qp0 (1 - qv) qd / (qd / Real.sqrt qv)) *
            (Spair_twoPt b.alR qp0 (1 - qv) / Real.sqrt qv)) =
            D_twoPt qp0 (1 - qv) qd * Spair_twoPt b.alR qp0 (1 - qv) := by
          have hd_ne := hqd0.ne'; have hsv_ne := (Real.sqrt_pos.mpr hqv_pos).ne'
          field_simp [hd_ne, hsv_ne]
        rw [hlhs]
        have hlam_D2 : 0 ≤ D_twoPt qp0 (1 - qv) qd * (b.lamR * D_twoPt qp0 (1 - qv) qd) :=
          mul_nonneg hD_nn (mul_nonneg hlam_pos.le hD_nn)
        linarith only [hlam_D2, show D_twoPt qp0 (1 - qv) qd *
          (Spair_twoPt b.alR qp0 (1 - qv) + b.lamR * D_twoPt qp0 (1 - qv) qd) =
          D_twoPt qp0 (1 - qv) qd * Spair_twoPt b.alR qp0 (1 - qv) +
          D_twoPt qp0 (1 - qv) qd * (b.lamR * D_twoPt qp0 (1 - qv) qd) by ring]
      exact quad_twoPt_combine hqd0 hqd2 hb.mu_pos (by linarith only [hds2_ge]) hds2_le
        hsv_le_svHi hbD_nn hD_hi_pos hbS_nn hS_hi_nn hbSh_nn hSh_hi_pos
        hD_lin hS_lin hsh_nn hsh_lin hscale_le hy_pos hy_le
    · rw [if_neg htag1] at hLeaf; cases hLeaf

/-! ## Coupled `reg3ab_quad_sound_aux` -/

theorem reg3ab_quad_sound_aux {b : BandSpec} (hb : b.Valid)
    (h3a : C2Cover (checkReg3aQuadLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero pMid B.zero (B.ofInt 1024) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (h3b : C2Cover (fun p0a p0b va vb _ _ tag =>
        checkReg3bQuadLeaf b.al.toB b.mu.toB p0a p0b va vb b.dLo.toB.lowerBall b.dHi.toB.upperBall tag)
      B.zero pMid B.zero delta1 b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ 1 / 2 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1) :
    TwoPtIneqAux b.alR b.muR b.lamR p0 p1 d := by
  rcases le_total (1 - p1) (1024 * d) with h3a_cond | h3b_cond
  · exact reg3a_quad_sound_aux hb h3a hd hp h3a_cond
  · exact reg3b_quad_sound_aux hb h3b hd hp h3b_cond

end YuHalf.Check2


theorem solution :
    (∀ {b : BandSpec} (hb : b.Valid)
    (h3a : C2Cover (checkReg3aQuadLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero pMid B.zero (B.ofInt 1024) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (h3b : C2Cover (fun p0a p0b va vb _ _ tag =>
        checkReg3bQuadLeaf b.al.toB b.mu.toB p0a p0b va vb b.dLo.toB.lowerBall b.dHi.toB.upperBall tag)
      B.zero pMid B.zero delta1 b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ 1 / 2 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1), TwoPtIneqAux b.alR b.muR b.lamR p0 p1 d) := @YuHalf.Check2.reg3ab_quad_sound_aux
