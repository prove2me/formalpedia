-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:47.621988+00:00
-- url     : https://prove2.me/submissions/54c86730-f896-4a03-9231-4b9d4ea8fc21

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_64_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12142594 12142594) (.lf 12387101 14309363)) (.spT (.lf 12121294 12121294) (.lf 12369018 14285252))) (.lf 18824533 18824533)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_64_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12100101 12100101) (.lf 12354548 14261932)) (.spT (.lf 12079015 12079015) (.lf 12336424 14243808))) (.lf 18777344 18777344)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_64_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24178614 24178614) (.lf 24656216 28533508)) (.spT (.lf 24127584 24127584) (.lf 24608060 28473312))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_64_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12058035 12058035) (.lf 12312370 14209845)) (.spT (.lf 12037161 12037161) (.lf 12288276 14185750))) (.lf 18730676 18730676)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_64_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12016391 12016391) (.lf 12282355 14166386)) (.spT (.lf 11995726 11995726) (.lf 12258319 14142350))) (.lf 18684518 18684518)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_64_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24077148 24077148) (.lf 24560091 28405447)) (.spT (.lf 24027297 24027297) (.lf 24536106 28357478))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_64_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11975163 11975163) (.lf 12252409 14123636)) (.spT (.lf 11954702 11954702) (.lf 12228432 14099659))) (.lf 18638866 18638866)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_64_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11934343 11934343) (.lf 12203063 14068053)) (.spT (.lf 11914085 11914085) (.lf 12191215 14056205))) (.lf 18593709 18593709)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_64_p8 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23978022 23978022) (.lf 24476285 28292200)) (.spT (.lf 23929316 23929316) (.lf 24440448 28232473))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_64_p9 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11893926 11893926) (.lf 12167381 14031691)) (.spT (.lf 11873867 11873867) (.lf 12155568 14008065))) (.lf 18549043 18549043)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_64_p10 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11853907 11853907) (.lf 12137647 13976817)) (.spT (.lf 11834044 11834044) (.lf 12114078 13959140))) (.lf 18504859 18504859)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_64_p11 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23881170 23881170) (.lf 24392759 28174580)) (.spT (.lf 23833575 23833575) (.lf 24357063 28115086))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_64 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12142594 12142594) (.lf 12387101 14309363)) (.spT (.lf 12121294 12121294) (.lf 12369018 14285252))) (.lf 18824533 18824533)) (.spT (.spC (.spT (.lf 12100101 12100101) (.lf 12354548 14261932)) (.spT (.lf 12079015 12079015) (.lf 12336424 14243808))) (.lf 18777344 18777344))) (.spC (.spT (.lf 24178614 24178614) (.lf 24656216 28533508)) (.spT (.lf 24127584 24127584) (.lf 24608060 28473312)))) (.spT (.spC (.spT (.spC (.spT (.lf 12058035 12058035) (.lf 12312370 14209845)) (.spT (.lf 12037161 12037161) (.lf 12288276 14185750))) (.lf 18730676 18730676)) (.spT (.spC (.spT (.lf 12016391 12016391) (.lf 12282355 14166386)) (.spT (.lf 11995726 11995726) (.lf 12258319 14142350))) (.lf 18684518 18684518))) (.spC (.spT (.lf 24077148 24077148) (.lf 24560091 28405447)) (.spT (.lf 24027297 24027297) (.lf 24536106 28357478))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11975163 11975163) (.lf 12252409 14123636)) (.spT (.lf 11954702 11954702) (.lf 12228432 14099659))) (.lf 18638866 18638866)) (.spT (.spC (.spT (.lf 11934343 11934343) (.lf 12203063 14068053)) (.spT (.lf 11914085 11914085) (.lf 12191215 14056205))) (.lf 18593709 18593709))) (.spC (.spT (.lf 23978022 23978022) (.lf 24476285 28292200)) (.spT (.lf 23929316 23929316) (.lf 24440448 28232473)))) (.spT (.spC (.spT (.spC (.spT (.lf 11893926 11893926) (.lf 12167381 14031691)) (.spT (.lf 11873867 11873867) (.lf 12155568 14008065))) (.lf 18549043 18549043)) (.spT (.spC (.spT (.lf 11853907 11853907) (.lf 12137647 13976817)) (.spT (.lf 11834044 11834044) (.lf 12114078 13959140))) (.lf 18504859 18504859))) (.spC (.spT (.lf 23881170 23881170) (.lf 24392759 28174580)) (.spT (.lf 23833575 23833575) (.lf 24357063 28115086)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩) (by decide +kernel) c4_B2b_sub_64_p0 c4_B2b_sub_64_p1) c4_B2b_sub_64_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩) (by decide +kernel) c4_B2b_sub_64_p3 c4_B2b_sub_64_p4) c4_B2b_sub_64_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩) (by decide +kernel) c4_B2b_sub_64_p6 c4_B2b_sub_64_p7) c4_B2b_sub_64_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩) (by decide +kernel) c4_B2b_sub_64_p9 c4_B2b_sub_64_p10) c4_B2b_sub_64_p11)))

private theorem c4_B2b_sub_65_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11814279 11814279) (.lf 12096742 13933467)) (.spT (.lf 11794610 11794610) (.lf 12079108 13915833))) (.lf 18461150 18461150)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_65_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11775037 11775037) (.lf 12072989 13891990)) (.spT (.lf 11755559 11755559) (.lf 12043686 13868547))) (.lf 18417910 18417910)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_65_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23786524 23786524) (.lf 24298394 28057561)) (.spT (.lf 23740009 23740009) (.lf 24274712 28010195))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_65_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11736176 11736176) (.lf 12026058 13847446)) (.spT (.lf 11716886 11716886) (.lf 12014360 13829898))) (.lf 18375132 18375132)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_65_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11697689 11697689) (.lf 11990848 13804640)) (.spT (.lf 11678585 11678585) (.lf 11973335 13781289))) (.lf 18332809 18332809)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_65_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23694023 23694023) (.lf 24227162 27952555)) (.spT (.lf 23648557 23648557) (.lf 24191776 27893580))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_65_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11659572 11659572) (.lf 11955855 13764170)) (.spT (.lf 11640651 11640651) (.lf 11944214 13740887))) (.lf 18290936 18290936)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_65_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11621820 11621820) (.lf 11926529 13718492)) (.spT (.lf 11603079 11603079) (.lf 11909118 13695278))) (.lf 18249504 18249504)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_65_p8 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23603604 23603604) (.lf 24165404 27838281)) (.spT (.lf 23559157 23559157) (.lf 24118114 27790990))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_65_p9 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11584427 11584427) (.lf 11894879 13677616)) (.spT (.lf 11565864 11565864) (.lf 11877498 13654441))) (.lf 18208510 18208510)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_65_p10 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11547388 11547388) (.lf 11860229 13631115)) (.spT (.lf 11529000 11529000) (.lf 11837109 13607996))) (.lf 18167945 18167945)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_65_p11 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23515210 23515210) (.lf 24071100 27727791)) (.spT (.lf 23471755 23471755) (.lf 24047524 27692427))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_65 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11814279 11814279) (.lf 12096742 13933467)) (.spT (.lf 11794610 11794610) (.lf 12079108 13915833))) (.lf 18461150 18461150)) (.spT (.spC (.spT (.lf 11775037 11775037) (.lf 12072989 13891990)) (.spT (.lf 11755559 11755559) (.lf 12043686 13868547))) (.lf 18417910 18417910))) (.spC (.spT (.lf 23786524 23786524) (.lf 24298394 28057561)) (.spT (.lf 23740009 23740009) (.lf 24274712 28010195)))) (.spT (.spC (.spT (.spC (.spT (.lf 11736176 11736176) (.lf 12026058 13847446)) (.spT (.lf 11716886 11716886) (.lf 12014360 13829898))) (.lf 18375132 18375132)) (.spT (.spC (.spT (.lf 11697689 11697689) (.lf 11990848 13804640)) (.spT (.lf 11678585 11678585) (.lf 11973335 13781289))) (.lf 18332809 18332809))) (.spC (.spT (.lf 23694023 23694023) (.lf 24227162 27952555)) (.spT (.lf 23648557 23648557) (.lf 24191776 27893580))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11659572 11659572) (.lf 11955855 13764170)) (.spT (.lf 11640651 11640651) (.lf 11944214 13740887))) (.lf 18290936 18290936)) (.spT (.spC (.spT (.lf 11621820 11621820) (.lf 11926529 13718492)) (.spT (.lf 11603079 11603079) (.lf 11909118 13695278))) (.lf 18249504 18249504))) (.spC (.spT (.lf 23603604 23603604) (.lf 24165404 27838281)) (.spT (.lf 23559157 23559157) (.lf 24118114 27790990)))) (.spT (.spC (.spT (.spC (.spT (.lf 11584427 11584427) (.lf 11894879 13677616)) (.spT (.lf 11565864 11565864) (.lf 11877498 13654441))) (.lf 18208510 18208510)) (.spT (.spC (.spT (.lf 11547388 11547388) (.lf 11860229 13631115)) (.spT (.lf 11529000 11529000) (.lf 11837109 13607996))) (.lf 18167945 18167945))) (.spC (.spT (.lf 23515210 23515210) (.lf 24071100 27727791)) (.spT (.lf 23471755 23471755) (.lf 24047524 27692427)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩) (by decide +kernel) c4_B2b_sub_65_p0 c4_B2b_sub_65_p1) c4_B2b_sub_65_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩) (by decide +kernel) c4_B2b_sub_65_p3 c4_B2b_sub_65_p4) c4_B2b_sub_65_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩) (by decide +kernel) c4_B2b_sub_65_p6 c4_B2b_sub_65_p7) c4_B2b_sub_65_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩) (by decide +kernel) c4_B2b_sub_65_p9 c4_B2b_sub_65_p10) c4_B2b_sub_65_p11)))

private theorem c4_B2b_sub_66_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11510699 11510699) (.lf 11826039 13596574)) (.spT (.lf 11492484 11492484) (.lf 11814501 13573499))) (.lf 18127805 18127805)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_66_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11474355 11474355) (.lf 11791594 13551667)) (.spT (.lf 11456310 11456310) (.lf 11780090 13528659))) (.lf 18088083 18088083)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_66_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23428784 23428784) (.lf 24013760 27634740)) (.spT (.lf 23386293 23386293) (.lf 23966812 27587792))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_66_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11438350 11438350) (.lf 11762792 13512162)) (.spT (.lf 11420474 11420474) (.lf 11745578 13489211))) (.lf 18048774 18048774)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_66_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11402680 11402680) (.lf 11728453 13464734)) (.spT (.lf 11384970 11384970) (.lf 11717000 13453281))) (.lf 18009873 18009873)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_66_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23344273 23344273) (.lf 23931802 27533978)) (.spT (.lf 23302719 23302719) (.lf 23885014 27475493))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_66_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11367342 11367342) (.lf 11699814 13432464)) (.spT (.lf 11349795 11349795) (.lf 11688388 13409612))) (.lf 17971372 17971372)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_66_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11332329 11332329) (.lf 11665634 13387748)) (.spT (.lf 11314944 11314944) (.lf 11648538 13359254))) (.lf 17933268 17933268)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_66_p8 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23261624 23261624) (.lf 23861774 27431224)) (.spT (.lf 23220981 23220981) (.lf 23826803 27384596))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_66_p9 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11297639 11297639) (.lf 11637193 13355431)) (.spT (.lf 11280412 11280412) (.lf 11625817 13321304))) (.lf 17895555 17895555)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_66_p10 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11263265 11263265) (.lf 11608837 13309731)) (.spT (.lf 11246196 11246196) (.lf 11597489 13287035))) (.lf 17858227 17858227)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_66_p11 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23180786 23180786) (.lf 23792031 27340463)) (.spT (.lf 23141032 23141032) (.lf 23768796 27293994))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_66 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11510699 11510699) (.lf 11826039 13596574)) (.spT (.lf 11492484 11492484) (.lf 11814501 13573499))) (.lf 18127805 18127805)) (.spT (.spC (.spT (.lf 11474355 11474355) (.lf 11791594 13551667)) (.spT (.lf 11456310 11456310) (.lf 11780090 13528659))) (.lf 18088083 18088083))) (.spC (.spT (.lf 23428784 23428784) (.lf 24013760 27634740)) (.spT (.lf 23386293 23386293) (.lf 23966812 27587792)))) (.spT (.spC (.spT (.spC (.spT (.lf 11438350 11438350) (.lf 11762792 13512162)) (.spT (.lf 11420474 11420474) (.lf 11745578 13489211))) (.lf 18048774 18048774)) (.spT (.spC (.spT (.lf 11402680 11402680) (.lf 11728453 13464734)) (.spT (.lf 11384970 11384970) (.lf 11717000 13453281))) (.lf 18009873 18009873))) (.spC (.spT (.lf 23344273 23344273) (.lf 23931802 27533978)) (.spT (.lf 23302719 23302719) (.lf 23885014 27475493))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11367342 11367342) (.lf 11699814 13432464)) (.spT (.lf 11349795 11349795) (.lf 11688388 13409612))) (.lf 17971372 17971372)) (.spT (.spC (.spT (.lf 11332329 11332329) (.lf 11665634 13387748)) (.spT (.lf 11314944 11314944) (.lf 11648538 13359254))) (.lf 17933268 17933268))) (.spC (.spT (.lf 23261624 23261624) (.lf 23861774 27431224)) (.spT (.lf 23220981 23220981) (.lf 23826803 27384596)))) (.spT (.spC (.spT (.spC (.spT (.lf 11297639 11297639) (.lf 11637193 13355431)) (.spT (.lf 11280412 11280412) (.lf 11625817 13321304))) (.lf 17895555 17895555)) (.spT (.spC (.spT (.lf 11263265 11263265) (.lf 11608837 13309731)) (.spT (.lf 11246196 11246196) (.lf 11597489 13287035))) (.lf 17858227 17858227))) (.spC (.spT (.lf 23180786 23180786) (.lf 23792031 27340463)) (.spT (.lf 23141032 23141032) (.lf 23768796 27293994)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩) (by decide +kernel) c4_B2b_sub_66_p0 c4_B2b_sub_66_p1) c4_B2b_sub_66_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩) (by decide +kernel) c4_B2b_sub_66_p3 c4_B2b_sub_66_p4) c4_B2b_sub_66_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩) (by decide +kernel) c4_B2b_sub_66_p6 c4_B2b_sub_66_p7) c4_B2b_sub_66_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩) (by decide +kernel) c4_B2b_sub_66_p9 c4_B2b_sub_66_p10) c4_B2b_sub_66_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12142594 12142594) (.lf 12387101 14309363)) (.spT (.lf 12121294 12121294) (.lf 12369018 14285252))) (.lf 18824533 18824533)) (.spT (.spC (.spT (.lf 12100101 12100101) (.lf 12354548 14261932)) (.spT (.lf 12079015 12079015) (.lf 12336424 14243808))) (.lf 18777344 18777344))) (.spC (.spT (.lf 24178614 24178614) (.lf 24656216 28533508)) (.spT (.lf 24127584 24127584) (.lf 24608060 28473312)))) (.spT (.spC (.spT (.spC (.spT (.lf 12058035 12058035) (.lf 12312370 14209845)) (.spT (.lf 12037161 12037161) (.lf 12288276 14185750))) (.lf 18730676 18730676)) (.spT (.spC (.spT (.lf 12016391 12016391) (.lf 12282355 14166386)) (.spT (.lf 11995726 11995726) (.lf 12258319 14142350))) (.lf 18684518 18684518))) (.spC (.spT (.lf 24077148 24077148) (.lf 24560091 28405447)) (.spT (.lf 24027297 24027297) (.lf 24536106 28357478))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11975163 11975163) (.lf 12252409 14123636)) (.spT (.lf 11954702 11954702) (.lf 12228432 14099659))) (.lf 18638866 18638866)) (.spT (.spC (.spT (.lf 11934343 11934343) (.lf 12203063 14068053)) (.spT (.lf 11914085 11914085) (.lf 12191215 14056205))) (.lf 18593709 18593709))) (.spC (.spT (.lf 23978022 23978022) (.lf 24476285 28292200)) (.spT (.lf 23929316 23929316) (.lf 24440448 28232473)))) (.spT (.spC (.spT (.spC (.spT (.lf 11893926 11893926) (.lf 12167381 14031691)) (.spT (.lf 11873867 11873867) (.lf 12155568 14008065))) (.lf 18549043 18549043)) (.spT (.spC (.spT (.lf 11853907 11853907) (.lf 12137647 13976817)) (.spT (.lf 11834044 11834044) (.lf 12114078 13959140))) (.lf 18504859 18504859))) (.spC (.spT (.lf 23881170 23881170) (.lf 24392759 28174580)) (.spT (.lf 23833575 23833575) (.lf 24357063 28115086)))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11814279 11814279) (.lf 12096742 13933467)) (.spT (.lf 11794610 11794610) (.lf 12079108 13915833))) (.lf 18461150 18461150)) (.spT (.spC (.spT (.lf 11775037 11775037) (.lf 12072989 13891990)) (.spT (.lf 11755559 11755559) (.lf 12043686 13868547))) (.lf 18417910 18417910))) (.spC (.spT (.lf 23786524 23786524) (.lf 24298394 28057561)) (.spT (.lf 23740009 23740009) (.lf 24274712 28010195)))) (.spT (.spC (.spT (.spC (.spT (.lf 11736176 11736176) (.lf 12026058 13847446)) (.spT (.lf 11716886 11716886) (.lf 12014360 13829898))) (.lf 18375132 18375132)) (.spT (.spC (.spT (.lf 11697689 11697689) (.lf 11990848 13804640)) (.spT (.lf 11678585 11678585) (.lf 11973335 13781289))) (.lf 18332809 18332809))) (.spC (.spT (.lf 23694023 23694023) (.lf 24227162 27952555)) (.spT (.lf 23648557 23648557) (.lf 24191776 27893580))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11659572 11659572) (.lf 11955855 13764170)) (.spT (.lf 11640651 11640651) (.lf 11944214 13740887))) (.lf 18290936 18290936)) (.spT (.spC (.spT (.lf 11621820 11621820) (.lf 11926529 13718492)) (.spT (.lf 11603079 11603079) (.lf 11909118 13695278))) (.lf 18249504 18249504))) (.spC (.spT (.lf 23603604 23603604) (.lf 24165404 27838281)) (.spT (.lf 23559157 23559157) (.lf 24118114 27790990)))) (.spT (.spC (.spT (.spC (.spT (.lf 11584427 11584427) (.lf 11894879 13677616)) (.spT (.lf 11565864 11565864) (.lf 11877498 13654441))) (.lf 18208510 18208510)) (.spT (.spC (.spT (.lf 11547388 11547388) (.lf 11860229 13631115)) (.spT (.lf 11529000 11529000) (.lf 11837109 13607996))) (.lf 18167945 18167945))) (.spC (.spT (.lf 23515210 23515210) (.lf 24071100 27727791)) (.spT (.lf 23471755 23471755) (.lf 24047524 27692427)))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11510699 11510699) (.lf 11826039 13596574)) (.spT (.lf 11492484 11492484) (.lf 11814501 13573499))) (.lf 18127805 18127805)) (.spT (.spC (.spT (.lf 11474355 11474355) (.lf 11791594 13551667)) (.spT (.lf 11456310 11456310) (.lf 11780090 13528659))) (.lf 18088083 18088083))) (.spC (.spT (.lf 23428784 23428784) (.lf 24013760 27634740)) (.spT (.lf 23386293 23386293) (.lf 23966812 27587792)))) (.spT (.spC (.spT (.spC (.spT (.lf 11438350 11438350) (.lf 11762792 13512162)) (.spT (.lf 11420474 11420474) (.lf 11745578 13489211))) (.lf 18048774 18048774)) (.spT (.spC (.spT (.lf 11402680 11402680) (.lf 11728453 13464734)) (.spT (.lf 11384970 11384970) (.lf 11717000 13453281))) (.lf 18009873 18009873))) (.spC (.spT (.lf 23344273 23344273) (.lf 23931802 27533978)) (.spT (.lf 23302719 23302719) (.lf 23885014 27475493))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11367342 11367342) (.lf 11699814 13432464)) (.spT (.lf 11349795 11349795) (.lf 11688388 13409612))) (.lf 17971372 17971372)) (.spT (.spC (.spT (.lf 11332329 11332329) (.lf 11665634 13387748)) (.spT (.lf 11314944 11314944) (.lf 11648538 13359254))) (.lf 17933268 17933268))) (.spC (.spT (.lf 23261624 23261624) (.lf 23861774 27431224)) (.spT (.lf 23220981 23220981) (.lf 23826803 27384596)))) (.spT (.spC (.spT (.spC (.spT (.lf 11297639 11297639) (.lf 11637193 13355431)) (.spT (.lf 11280412 11280412) (.lf 11625817 13321304))) (.lf 17895555 17895555)) (.spT (.spC (.spT (.lf 11263265 11263265) (.lf 11608837 13309731)) (.spT (.lf 11246196 11246196) (.lf 11597489 13287035))) (.lf 17858227 17858227))) (.spC (.spT (.lf 23180786 23180786) (.lf 23792031 27340463)) (.spT (.lf 23141032 23141032) (.lf 23768796 27293994)))))) = true) :=
  ⟨c4_B2b_sub_64, c4_B2b_sub_65, c4_B2b_sub_66⟩
