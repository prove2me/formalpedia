-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:38:21.945667+00:00
-- url     : https://prove2.me/submissions/e4b76fbd-7d87-4b78-b23f-f965d8d58cca

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B1a_sub_79_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13765354 13765354) (.lf 14674601 15531846)) (.spT (.lf 13733082 13733082) (.lf 14646051 15503296))) (.lf 20476616 20476616)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_79_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13701013 13701013) (.lf 14603003 15460831)) (.spT (.lf 13669146 13669146) (.lf 14574565 15425283))) (.lf 20402720 20402720)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_79_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25858556 25858556) (.lf 27698626 29345132)) (.spT (.lf 25776853 25776853) (.lf 27617636 29264142))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_79_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13637478 13637478) (.lf 14544814 15398563)) (.spT (.lf 13606009 13606009) (.lf 14516490 15370238))) (.lf 20329805 20329805)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_79_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13574735 13574735) (.lf 14480987 15335240)) (.spT (.lf 13543656 13543656) (.lf 14452759 15307012))) (.lf 20257853 20257853)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_79_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25696275 25696275) (.lf 27523404 29164569)) (.spT (.lf 25616798 25616798) (.lf 27442926 29084091))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_79_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13512770 13512770) (.lf 14408894 15258788)) (.spT (.lf 13482074 13482074) (.lf 14373750 15216616))) (.lf 20186845 20186845)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_79_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13451567 13451567) (.lf 14338703 15182117)) (.spT (.lf 13421248 13421248) (.lf 14303679 15147093))) (.lf 20116764 20116764)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_79_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25538402 25538402) (.lf 27375688 29028165)) (.spT (.lf 25461069 25461069) (.lf 27282392 28921541))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_79_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13391114 13391114) (.lf 14288154 15131091)) (.spT (.lf 13361163 13361163) (.lf 14260247 15110161))) (.lf 20047594 20047594)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_79_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13331395 13331395) (.lf 14218605 15062137)) (.spT (.lf 13301807 13301807) (.lf 14190807 15027389))) (.lf 19979317 19979317)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_79_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25384777 25384777) (.lf 27205825 28842995)) (.spT (.lf 25309508 25309508) (.lf 27139501 28789936))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_79 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13765354 13765354) (.lf 14674601 15531846)) (.spT (.lf 13733082 13733082) (.lf 14646051 15503296))) (.lf 20476616 20476616)) (.spT (.spC (.spT (.lf 13701013 13701013) (.lf 14603003 15460831)) (.spT (.lf 13669146 13669146) (.lf 14574565 15425283))) (.lf 20402720 20402720))) (.spC (.spT (.lf 25858556 25858556) (.lf 27698626 29345132)) (.spT (.lf 25776853 25776853) (.lf 27617636 29264142)))) (.spT (.spC (.spT (.spC (.spT (.lf 13637478 13637478) (.lf 14544814 15398563)) (.spT (.lf 13606009 13606009) (.lf 14516490 15370238))) (.lf 20329805 20329805)) (.spT (.spC (.spT (.lf 13574735 13574735) (.lf 14480987 15335240)) (.spT (.lf 13543656 13543656) (.lf 14452759 15307012))) (.lf 20257853 20257853))) (.spC (.spT (.lf 25696275 25696275) (.lf 27523404 29164569)) (.spT (.lf 25616798 25616798) (.lf 27442926 29084091))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13512770 13512770) (.lf 14408894 15258788)) (.spT (.lf 13482074 13482074) (.lf 14373750 15216616))) (.lf 20186845 20186845)) (.spT (.spC (.spT (.lf 13451567 13451567) (.lf 14338703 15182117)) (.spT (.lf 13421248 13421248) (.lf 14303679 15147093))) (.lf 20116764 20116764))) (.spC (.spT (.lf 25538402 25538402) (.lf 27375688 29028165)) (.spT (.lf 25461069 25461069) (.lf 27282392 28921541)))) (.spT (.spC (.spT (.spC (.spT (.lf 13391114 13391114) (.lf 14288154 15131091)) (.spT (.lf 13361163 13361163) (.lf 14260247 15110161))) (.lf 20047594 20047594)) (.spT (.spC (.spT (.lf 13331395 13331395) (.lf 14218605 15062137)) (.spT (.lf 13301807 13301807) (.lf 14190807 15027389))) (.lf 19979317 19979317))) (.spC (.spT (.lf 25384777 25384777) (.lf 27205825 28842995)) (.spT (.lf 25309508 25309508) (.lf 27139501 28789936)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩) (by decide +kernel) c4_B1a_sub_79_p0 c4_B1a_sub_79_p1) c4_B1a_sub_79_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩) (by decide +kernel) c4_B1a_sub_79_p3 c4_B1a_sub_79_p4) c4_B1a_sub_79_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩) (by decide +kernel) c4_B1a_sub_79_p6 c4_B1a_sub_79_p7) c4_B1a_sub_79_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩) (by decide +kernel) c4_B1a_sub_79_p9 c4_B1a_sub_79_p10) c4_B1a_sub_79_p11)))

private theorem c4_B1a_sub_80_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13272398 13272398) (.lf 14161190 15001327)) (.spT (.lf 13243167 13243167) (.lf 14133612 14973749))) (.lf 19911918 19911918)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_80_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13214111 13214111) (.lf 14106034 14946788)) (.spT (.lf 13185229 13185229) (.lf 14078564 14919317))) (.lf 19845380 19845380)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_80_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25235244 25235244) (.lf 27039324 28681000)) (.spT (.lf 25161965 25161965) (.lf 26973375 28615051))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_80_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13156519 13156519) (.lf 14057894 14899099)) (.spT (.lf 13127981 13127981) (.lf 14030517 14871723))) (.lf 19779688 19779688)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_80_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13099611 13099611) (.lf 13982578 14816374)) (.spT (.lf 13071410 13071410) (.lf 13955321 14789117))) (.lf 19714827 19714827)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_80_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25089656 25089656) (.lf 26881354 28521112)) (.spT (.lf 25018297 25018297) (.lf 26815789 28455548))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_80_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13043376 13043376) (.lf 13940185 14776374)) (.spT (.lf 13015506 13015506) (.lf 13913024 14749214))) (.lf 19650783 19650783)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_80_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12987800 12987800) (.lf 13879113 14705728)) (.spT (.lf 12960256 12960256) (.lf 13838491 14665107))) (.lf 19587540 19587540)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_80_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24947873 24947873) (.lf 26724609 28349428)) (.spT (.lf 24878367 24878367) (.lf 26685500 28323355))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_80_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12932872 12932872) (.lf 13818259 14649479)) (.spT (.lf 12905648 12905648) (.lf 13791297 14622516))) (.lf 19525086 19525086)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_80_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12878582 12878582) (.lf 13757643 14587264)) (.spT (.lf 12851673 12851673) (.lf 13730747 14560367))) (.lf 19463406 19463406)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_80_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24809762 24809762) (.lf 26610449 28246389)) (.spT (.lf 24742044 24742044) (.lf 26532565 28168505))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_80 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13272398 13272398) (.lf 14161190 15001327)) (.spT (.lf 13243167 13243167) (.lf 14133612 14973749))) (.lf 19911918 19911918)) (.spT (.spC (.spT (.lf 13214111 13214111) (.lf 14106034 14946788)) (.spT (.lf 13185229 13185229) (.lf 14078564 14919317))) (.lf 19845380 19845380))) (.spC (.spT (.lf 25235244 25235244) (.lf 27039324 28681000)) (.spT (.lf 25161965 25161965) (.lf 26973375 28615051)))) (.spT (.spC (.spT (.spC (.spT (.lf 13156519 13156519) (.lf 14057894 14899099)) (.spT (.lf 13127981 13127981) (.lf 14030517 14871723))) (.lf 19779688 19779688)) (.spT (.spC (.spT (.lf 13099611 13099611) (.lf 13982578 14816374)) (.spT (.lf 13071410 13071410) (.lf 13955321 14789117))) (.lf 19714827 19714827))) (.spC (.spT (.lf 25089656 25089656) (.lf 26881354 28521112)) (.spT (.lf 25018297 25018297) (.lf 26815789 28455548))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13043376 13043376) (.lf 13940185 14776374)) (.spT (.lf 13015506 13015506) (.lf 13913024 14749214))) (.lf 19650783 19650783)) (.spT (.spC (.spT (.lf 12987800 12987800) (.lf 13879113 14705728)) (.spT (.lf 12960256 12960256) (.lf 13838491 14665107))) (.lf 19587540 19587540))) (.spC (.spT (.lf 24947873 24947873) (.lf 26724609 28349428)) (.spT (.lf 24878367 24878367) (.lf 26685500 28323355)))) (.spT (.spC (.spT (.spC (.spT (.lf 12932872 12932872) (.lf 13818259 14649479)) (.spT (.lf 12905648 12905648) (.lf 13791297 14622516))) (.lf 19525086 19525086)) (.spT (.spC (.spT (.lf 12878582 12878582) (.lf 13757643 14587264)) (.spT (.lf 12851673 12851673) (.lf 13730747 14560367))) (.lf 19463406 19463406))) (.spC (.spT (.lf 24809762 24809762) (.lf 26610449 28246389)) (.spT (.lf 24742044 24742044) (.lf 26532565 28168505)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩) (by decide +kernel) c4_B1a_sub_80_p0 c4_B1a_sub_80_p1) c4_B1a_sub_80_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩) (by decide +kernel) c4_B1a_sub_80_p3 c4_B1a_sub_80_p4) c4_B1a_sub_80_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩) (by decide +kernel) c4_B1a_sub_80_p6 c4_B1a_sub_80_p7) c4_B1a_sub_80_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩) (by decide +kernel) c4_B1a_sub_80_p9 c4_B1a_sub_80_p10) c4_B1a_sub_80_p11)))

private theorem c4_B1a_sub_81_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12824918 12824918) (.lf 13703955 14532804)) (.spT (.lf 12798318 12798318) (.lf 13683881 14512730))) (.lf 19402487 19402487)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_81_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12771870 12771870) (.lf 13657135 14486443)) (.spT (.lf 12745573 12745573) (.lf 13630448 14459756))) (.lf 19342315 19342315)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_81_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24675197 24675197) (.lf 26480567 28116758)) (.spT (.lf 24609206 24609206) (.lf 26403214 28039404))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_81_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12719427 12719427) (.lf 13597261 14422383)) (.spT (.lf 12693429 12693429) (.lf 13570652 14395773))) (.lf 19282879 19282879)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_81_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12667578 12667578) (.lf 13544173 14368675)) (.spT (.lf 12641874 12641874) (.lf 13517668 14342170))) (.lf 19224166 19224166)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_81_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24544055 24544055) (.lf 26344571 27978653)) (.spT (.lf 24479732 24479732) (.lf 26267465 27901547))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_81_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12616314 12616314) (.lf 13496366 14316603)) (.spT (.lf 12590899 12590899) (.lf 13469967 14290204))) (.lf 19166163 19166163)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_81_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12565626 12565626) (.lf 13450258 14269806)) (.spT (.lf 12540494 12540494) (.lf 13417372 14236920))) (.lf 19108858 19108858)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_81_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24416222 24416222) (.lf 26203488 27835798)) (.spT (.lf 24353511 24353511) (.lf 26139577 27771887))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_81_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12515502 12515502) (.lf 13392790 14214420)) (.spT (.lf 12490650 12490650) (.lf 13373209 14194839))) (.lf 19052241 19052241)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_81_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12465935 12465935) (.lf 13353607 14175762)) (.spT (.lf 12441357 12441357) (.lf 13321085 14136735))) (.lf 18996299 18996299)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_81_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24291586 24291586) (.lf 26063158 27693704)) (.spT (.lf 24230435 24230435) (.lf 25999589 27630135))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_81 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12824918 12824918) (.lf 13703955 14532804)) (.spT (.lf 12798318 12798318) (.lf 13683881 14512730))) (.lf 19402487 19402487)) (.spT (.spC (.spT (.lf 12771870 12771870) (.lf 13657135 14486443)) (.spT (.lf 12745573 12745573) (.lf 13630448 14459756))) (.lf 19342315 19342315))) (.spC (.spT (.lf 24675197 24675197) (.lf 26480567 28116758)) (.spT (.lf 24609206 24609206) (.lf 26403214 28039404)))) (.spT (.spC (.spT (.spC (.spT (.lf 12719427 12719427) (.lf 13597261 14422383)) (.spT (.lf 12693429 12693429) (.lf 13570652 14395773))) (.lf 19282879 19282879)) (.spT (.spC (.spT (.lf 12667578 12667578) (.lf 13544173 14368675)) (.spT (.lf 12641874 12641874) (.lf 13517668 14342170))) (.lf 19224166 19224166))) (.spC (.spT (.lf 24544055 24544055) (.lf 26344571 27978653)) (.spT (.lf 24479732 24479732) (.lf 26267465 27901547))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12616314 12616314) (.lf 13496366 14316603)) (.spT (.lf 12590899 12590899) (.lf 13469967 14290204))) (.lf 19166163 19166163)) (.spT (.spC (.spT (.lf 12565626 12565626) (.lf 13450258 14269806)) (.spT (.lf 12540494 12540494) (.lf 13417372 14236920))) (.lf 19108858 19108858))) (.spC (.spT (.lf 24416222 24416222) (.lf 26203488 27835798)) (.spT (.lf 24353511 24353511) (.lf 26139577 27771887)))) (.spT (.spC (.spT (.spC (.spT (.lf 12515502 12515502) (.lf 13392790 14214420)) (.spT (.lf 12490650 12490650) (.lf 13373209 14194839))) (.lf 19052241 19052241)) (.spT (.spC (.spT (.lf 12465935 12465935) (.lf 13353607 14175762)) (.spT (.lf 12441357 12441357) (.lf 13321085 14136735))) (.lf 18996299 18996299))) (.spC (.spT (.lf 24291586 24291586) (.lf 26063158 27693704)) (.spT (.lf 24230435 24230435) (.lf 25999589 27630135)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩) (by decide +kernel) c4_B1a_sub_81_p0 c4_B1a_sub_81_p1) c4_B1a_sub_81_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩) (by decide +kernel) c4_B1a_sub_81_p3 c4_B1a_sub_81_p4) c4_B1a_sub_81_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩) (by decide +kernel) c4_B1a_sub_81_p6 c4_B1a_sub_81_p7) c4_B1a_sub_81_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩) (by decide +kernel) c4_B1a_sub_81_p9 c4_B1a_sub_81_p10) c4_B1a_sub_81_p11)))

private theorem c4_B1a_sub_82_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12416915 12416915) (.lf 13289159 14106651)) (.spT (.lf 12392607 12392607) (.lf 13269712 14087203))) (.lf 18941021 18941021)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_82_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12368432 12368432) (.lf 13243759 14061795)) (.spT (.lf 12344390 12344390) (.lf 13224378 14042414))) (.lf 18886397 18886397)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_82_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24170043 24170043) (.lf 25937266 27565632)) (.spT (.lf 24110399 24110399) (.lf 25874035 27502401))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_82_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12320479 12320479) (.lf 13196786 14010292)) (.spT (.lf 12296699 12296699) (.lf 13170998 13984505))) (.lf 18832416 18832416)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_82_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12273047 12273047) (.lf 13154531 13964577)) (.spT (.lf 12249524 12249524) (.lf 13128963 13939009))) (.lf 18779068 18779068)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_82_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24051491 24051491) (.lf 25798404 27425184)) (.spT (.lf 23993307 23993307) (.lf 25748066 27374846))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_82_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12226127 12226127) (.lf 13101204 13913267)) (.spT (.lf 12202857 12202857) (.lf 13075715 13887778))) (.lf 18726342 18726342)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_82_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12179711 12179711) (.lf 13066526 13881983)) (.spT (.lf 12156690 12156690) (.lf 13034625 13843703))) (.lf 18674228 18674228)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_82_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23935834 23935834) (.lf 25684982 27310061)) (.spT (.lf 23879062 23879062) (.lf 25622366 27247445))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_82_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12133792 12133792) (.lf 13005702 13818375)) (.spT (.lf 12111015 12111015) (.lf 12993038 13805712))) (.lf 18622717 18622717)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_82_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12088360 12088360) (.lf 12958548 13768255)) (.spT (.lf 12065825 12065825) (.lf 12945868 13749236))) (.lf 18571799 18571799)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_82_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23822980 23822980) (.lf 25565387 27190867)) (.spT (.lf 23767576 23767576) (.lf 25502972 27128452))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_82 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12416915 12416915) (.lf 13289159 14106651)) (.spT (.lf 12392607 12392607) (.lf 13269712 14087203))) (.lf 18941021 18941021)) (.spT (.spC (.spT (.lf 12368432 12368432) (.lf 13243759 14061795)) (.spT (.lf 12344390 12344390) (.lf 13224378 14042414))) (.lf 18886397 18886397))) (.spC (.spT (.lf 24170043 24170043) (.lf 25937266 27565632)) (.spT (.lf 24110399 24110399) (.lf 25874035 27502401)))) (.spT (.spC (.spT (.spC (.spT (.lf 12320479 12320479) (.lf 13196786 14010292)) (.spT (.lf 12296699 12296699) (.lf 13170998 13984505))) (.lf 18832416 18832416)) (.spT (.spC (.spT (.lf 12273047 12273047) (.lf 13154531 13964577)) (.spT (.lf 12249524 12249524) (.lf 13128963 13939009))) (.lf 18779068 18779068))) (.spC (.spT (.lf 24051491 24051491) (.lf 25798404 27425184)) (.spT (.lf 23993307 23993307) (.lf 25748066 27374846))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12226127 12226127) (.lf 13101204 13913267)) (.spT (.lf 12202857 12202857) (.lf 13075715 13887778))) (.lf 18726342 18726342)) (.spT (.spC (.spT (.lf 12179711 12179711) (.lf 13066526 13881983)) (.spT (.lf 12156690 12156690) (.lf 13034625 13843703))) (.lf 18674228 18674228))) (.spC (.spT (.lf 23935834 23935834) (.lf 25684982 27310061)) (.spT (.lf 23879062 23879062) (.lf 25622366 27247445)))) (.spT (.spC (.spT (.spC (.spT (.lf 12133792 12133792) (.lf 13005702 13818375)) (.spT (.lf 12111015 12111015) (.lf 12993038 13805712))) (.lf 18622717 18622717)) (.spT (.spC (.spT (.lf 12088360 12088360) (.lf 12958548 13768255)) (.spT (.lf 12065825 12065825) (.lf 12945868 13749236))) (.lf 18571799 18571799))) (.spC (.spT (.lf 23822980 23822980) (.lf 25565387 27190867)) (.spT (.lf 23767576 23767576) (.lf 25502972 27128452)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩) (by decide +kernel) c4_B1a_sub_82_p0 c4_B1a_sub_82_p1) c4_B1a_sub_82_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩) (by decide +kernel) c4_B1a_sub_82_p3 c4_B1a_sub_82_p4) c4_B1a_sub_82_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩) (by decide +kernel) c4_B1a_sub_82_p6 c4_B1a_sub_82_p7) c4_B1a_sub_82_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩) (by decide +kernel) c4_B1a_sub_82_p9 c4_B1a_sub_82_p10) c4_B1a_sub_82_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13765354 13765354) (.lf 14674601 15531846)) (.spT (.lf 13733082 13733082) (.lf 14646051 15503296))) (.lf 20476616 20476616)) (.spT (.spC (.spT (.lf 13701013 13701013) (.lf 14603003 15460831)) (.spT (.lf 13669146 13669146) (.lf 14574565 15425283))) (.lf 20402720 20402720))) (.spC (.spT (.lf 25858556 25858556) (.lf 27698626 29345132)) (.spT (.lf 25776853 25776853) (.lf 27617636 29264142)))) (.spT (.spC (.spT (.spC (.spT (.lf 13637478 13637478) (.lf 14544814 15398563)) (.spT (.lf 13606009 13606009) (.lf 14516490 15370238))) (.lf 20329805 20329805)) (.spT (.spC (.spT (.lf 13574735 13574735) (.lf 14480987 15335240)) (.spT (.lf 13543656 13543656) (.lf 14452759 15307012))) (.lf 20257853 20257853))) (.spC (.spT (.lf 25696275 25696275) (.lf 27523404 29164569)) (.spT (.lf 25616798 25616798) (.lf 27442926 29084091))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13512770 13512770) (.lf 14408894 15258788)) (.spT (.lf 13482074 13482074) (.lf 14373750 15216616))) (.lf 20186845 20186845)) (.spT (.spC (.spT (.lf 13451567 13451567) (.lf 14338703 15182117)) (.spT (.lf 13421248 13421248) (.lf 14303679 15147093))) (.lf 20116764 20116764))) (.spC (.spT (.lf 25538402 25538402) (.lf 27375688 29028165)) (.spT (.lf 25461069 25461069) (.lf 27282392 28921541)))) (.spT (.spC (.spT (.spC (.spT (.lf 13391114 13391114) (.lf 14288154 15131091)) (.spT (.lf 13361163 13361163) (.lf 14260247 15110161))) (.lf 20047594 20047594)) (.spT (.spC (.spT (.lf 13331395 13331395) (.lf 14218605 15062137)) (.spT (.lf 13301807 13301807) (.lf 14190807 15027389))) (.lf 19979317 19979317))) (.spC (.spT (.lf 25384777 25384777) (.lf 27205825 28842995)) (.spT (.lf 25309508 25309508) (.lf 27139501 28789936)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13272398 13272398) (.lf 14161190 15001327)) (.spT (.lf 13243167 13243167) (.lf 14133612 14973749))) (.lf 19911918 19911918)) (.spT (.spC (.spT (.lf 13214111 13214111) (.lf 14106034 14946788)) (.spT (.lf 13185229 13185229) (.lf 14078564 14919317))) (.lf 19845380 19845380))) (.spC (.spT (.lf 25235244 25235244) (.lf 27039324 28681000)) (.spT (.lf 25161965 25161965) (.lf 26973375 28615051)))) (.spT (.spC (.spT (.spC (.spT (.lf 13156519 13156519) (.lf 14057894 14899099)) (.spT (.lf 13127981 13127981) (.lf 14030517 14871723))) (.lf 19779688 19779688)) (.spT (.spC (.spT (.lf 13099611 13099611) (.lf 13982578 14816374)) (.spT (.lf 13071410 13071410) (.lf 13955321 14789117))) (.lf 19714827 19714827))) (.spC (.spT (.lf 25089656 25089656) (.lf 26881354 28521112)) (.spT (.lf 25018297 25018297) (.lf 26815789 28455548))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13043376 13043376) (.lf 13940185 14776374)) (.spT (.lf 13015506 13015506) (.lf 13913024 14749214))) (.lf 19650783 19650783)) (.spT (.spC (.spT (.lf 12987800 12987800) (.lf 13879113 14705728)) (.spT (.lf 12960256 12960256) (.lf 13838491 14665107))) (.lf 19587540 19587540))) (.spC (.spT (.lf 24947873 24947873) (.lf 26724609 28349428)) (.spT (.lf 24878367 24878367) (.lf 26685500 28323355)))) (.spT (.spC (.spT (.spC (.spT (.lf 12932872 12932872) (.lf 13818259 14649479)) (.spT (.lf 12905648 12905648) (.lf 13791297 14622516))) (.lf 19525086 19525086)) (.spT (.spC (.spT (.lf 12878582 12878582) (.lf 13757643 14587264)) (.spT (.lf 12851673 12851673) (.lf 13730747 14560367))) (.lf 19463406 19463406))) (.spC (.spT (.lf 24809762 24809762) (.lf 26610449 28246389)) (.spT (.lf 24742044 24742044) (.lf 26532565 28168505)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12824918 12824918) (.lf 13703955 14532804)) (.spT (.lf 12798318 12798318) (.lf 13683881 14512730))) (.lf 19402487 19402487)) (.spT (.spC (.spT (.lf 12771870 12771870) (.lf 13657135 14486443)) (.spT (.lf 12745573 12745573) (.lf 13630448 14459756))) (.lf 19342315 19342315))) (.spC (.spT (.lf 24675197 24675197) (.lf 26480567 28116758)) (.spT (.lf 24609206 24609206) (.lf 26403214 28039404)))) (.spT (.spC (.spT (.spC (.spT (.lf 12719427 12719427) (.lf 13597261 14422383)) (.spT (.lf 12693429 12693429) (.lf 13570652 14395773))) (.lf 19282879 19282879)) (.spT (.spC (.spT (.lf 12667578 12667578) (.lf 13544173 14368675)) (.spT (.lf 12641874 12641874) (.lf 13517668 14342170))) (.lf 19224166 19224166))) (.spC (.spT (.lf 24544055 24544055) (.lf 26344571 27978653)) (.spT (.lf 24479732 24479732) (.lf 26267465 27901547))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12616314 12616314) (.lf 13496366 14316603)) (.spT (.lf 12590899 12590899) (.lf 13469967 14290204))) (.lf 19166163 19166163)) (.spT (.spC (.spT (.lf 12565626 12565626) (.lf 13450258 14269806)) (.spT (.lf 12540494 12540494) (.lf 13417372 14236920))) (.lf 19108858 19108858))) (.spC (.spT (.lf 24416222 24416222) (.lf 26203488 27835798)) (.spT (.lf 24353511 24353511) (.lf 26139577 27771887)))) (.spT (.spC (.spT (.spC (.spT (.lf 12515502 12515502) (.lf 13392790 14214420)) (.spT (.lf 12490650 12490650) (.lf 13373209 14194839))) (.lf 19052241 19052241)) (.spT (.spC (.spT (.lf 12465935 12465935) (.lf 13353607 14175762)) (.spT (.lf 12441357 12441357) (.lf 13321085 14136735))) (.lf 18996299 18996299))) (.spC (.spT (.lf 24291586 24291586) (.lf 26063158 27693704)) (.spT (.lf 24230435 24230435) (.lf 25999589 27630135)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12416915 12416915) (.lf 13289159 14106651)) (.spT (.lf 12392607 12392607) (.lf 13269712 14087203))) (.lf 18941021 18941021)) (.spT (.spC (.spT (.lf 12368432 12368432) (.lf 13243759 14061795)) (.spT (.lf 12344390 12344390) (.lf 13224378 14042414))) (.lf 18886397 18886397))) (.spC (.spT (.lf 24170043 24170043) (.lf 25937266 27565632)) (.spT (.lf 24110399 24110399) (.lf 25874035 27502401)))) (.spT (.spC (.spT (.spC (.spT (.lf 12320479 12320479) (.lf 13196786 14010292)) (.spT (.lf 12296699 12296699) (.lf 13170998 13984505))) (.lf 18832416 18832416)) (.spT (.spC (.spT (.lf 12273047 12273047) (.lf 13154531 13964577)) (.spT (.lf 12249524 12249524) (.lf 13128963 13939009))) (.lf 18779068 18779068))) (.spC (.spT (.lf 24051491 24051491) (.lf 25798404 27425184)) (.spT (.lf 23993307 23993307) (.lf 25748066 27374846))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12226127 12226127) (.lf 13101204 13913267)) (.spT (.lf 12202857 12202857) (.lf 13075715 13887778))) (.lf 18726342 18726342)) (.spT (.spC (.spT (.lf 12179711 12179711) (.lf 13066526 13881983)) (.spT (.lf 12156690 12156690) (.lf 13034625 13843703))) (.lf 18674228 18674228))) (.spC (.spT (.lf 23935834 23935834) (.lf 25684982 27310061)) (.spT (.lf 23879062 23879062) (.lf 25622366 27247445)))) (.spT (.spC (.spT (.spC (.spT (.lf 12133792 12133792) (.lf 13005702 13818375)) (.spT (.lf 12111015 12111015) (.lf 12993038 13805712))) (.lf 18622717 18622717)) (.spT (.spC (.spT (.lf 12088360 12088360) (.lf 12958548 13768255)) (.spT (.lf 12065825 12065825) (.lf 12945868 13749236))) (.lf 18571799 18571799))) (.spC (.spT (.lf 23822980 23822980) (.lf 25565387 27190867)) (.spT (.lf 23767576 23767576) (.lf 25502972 27128452)))))) = true) :=
  ⟨c4_B1a_sub_79, c4_B1a_sub_80, c4_B1a_sub_81, c4_B1a_sub_82⟩
