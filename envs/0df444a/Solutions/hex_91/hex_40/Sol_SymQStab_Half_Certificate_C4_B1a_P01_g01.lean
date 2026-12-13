-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:42:28.163248+00:00
-- url     : https://prove2.me/submissions/475a8b1b-2ee0-4511-8640-8917b3c1e41c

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

private theorem c4_B1a_sub_22_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8909832 8909832) (.lf 9667319 10386411)) (.spT (.lf 8896213 8896213) (.lf 9657888 10376980))) (.lf 14522198 14522198)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_22_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8882649 8882649) (.lf 9639098 10364167)) (.spT (.lf 8869138 8869138) (.lf 9629685 10350047))) (.lf 14497701 14497701)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_22_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19017543 19017543) (.lf 20456601 22050363)) (.spT (.lf 18995152 18995152) (.lf 20446632 22030424))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_22_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8855681 8855681) (.lf 9615180 10333701)) (.spT (.lf 8842278 8842278) (.lf 9605795 10324316))) (.lf 14473415 14473415)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_22_p4 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8828928 8828928) (.lf 9591643 10308333)) (.spT (.lf 8815630 8815630) (.lf 9582277 10294283))) (.lf 14449338 14449338)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_22_p5 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18972969 18972969) (.lf 20426621 21999620)) (.spT (.lf 18950991 18950991) (.lf 20406731 21989675))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_22_p6 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8802385 8802385) (.lf 9568327 10282194)) (.spT (.lf 8789192 8789192) (.lf 9554304 10268171))) (.lf 14425468 14425468)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_22_p7 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8776050 8776050) (.lf 9544882 10254407)) (.spT (.lf 8762961 8762961) (.lf 9526221 10240412))) (.lf 14401801 14401801)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_22_p8 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18929216 18929216) (.lf 20386745 21962904)) (.spT (.lf 18907643 18907643) (.lf 20366913 21943073))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_22_p9 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8749922 8749922) (.lf 9517955 10225676)) (.spT (.lf 8736934 8736934) (.lf 9504012 10211734))) (.lf 14378336 14378336)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_22_p10 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8723997 8723997) (.lf 9494839 10200893)) (.spT (.lf 8711110 8711110) (.lf 9480938 10186991))) (.lf 14355069 14355069)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_22_p11 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18886267 18886267) (.lf 20343127 21918295)) (.spT (.lf 18865087 18865087) (.lf 20323222 21898390))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_22 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8909832 8909832) (.lf 9667319 10386411)) (.spT (.lf 8896213 8896213) (.lf 9657888 10376980))) (.lf 14522198 14522198)) (.spT (.spC (.spT (.lf 8882649 8882649) (.lf 9639098 10364167)) (.spT (.lf 8869138 8869138) (.lf 9629685 10350047))) (.lf 14497701 14497701))) (.spC (.spT (.lf 19017543 19017543) (.lf 20456601 22050363)) (.spT (.lf 18995152 18995152) (.lf 20446632 22030424)))) (.spT (.spC (.spT (.spC (.spT (.lf 8855681 8855681) (.lf 9615180 10333701)) (.spT (.lf 8842278 8842278) (.lf 9605795 10324316))) (.lf 14473415 14473415)) (.spT (.spC (.spT (.lf 8828928 8828928) (.lf 9591643 10308333)) (.spT (.lf 8815630 8815630) (.lf 9582277 10294283))) (.lf 14449338 14449338))) (.spC (.spT (.lf 18972969 18972969) (.lf 20426621 21999620)) (.spT (.lf 18950991 18950991) (.lf 20406731 21989675))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8802385 8802385) (.lf 9568327 10282194)) (.spT (.lf 8789192 8789192) (.lf 9554304 10268171))) (.lf 14425468 14425468)) (.spT (.spC (.spT (.lf 8776050 8776050) (.lf 9544882 10254407)) (.spT (.lf 8762961 8762961) (.lf 9526221 10240412))) (.lf 14401801 14401801))) (.spC (.spT (.lf 18929216 18929216) (.lf 20386745 21962904)) (.spT (.lf 18907643 18907643) (.lf 20366913 21943073)))) (.spT (.spC (.spT (.spC (.spT (.lf 8749922 8749922) (.lf 9517955 10225676)) (.spT (.lf 8736934 8736934) (.lf 9504012 10211734))) (.lf 14378336 14378336)) (.spT (.spC (.spT (.lf 8723997 8723997) (.lf 9494839 10200893)) (.spT (.lf 8711110 8711110) (.lf 9480938 10186991))) (.lf 14355069 14355069))) (.spC (.spT (.lf 18886267 18886267) (.lf 20343127 21918295)) (.spT (.lf 18865087 18865087) (.lf 20323222 21898390)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩) (by decide +kernel) c4_B1a_sub_22_p0 c4_B1a_sub_22_p1) c4_B1a_sub_22_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩) (by decide +kernel) c4_B1a_sub_22_p3 c4_B1a_sub_22_p4) c4_B1a_sub_22_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩) (by decide +kernel) c4_B1a_sub_22_p6 c4_B1a_sub_22_p7) c4_B1a_sub_22_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩) (by decide +kernel) c4_B1a_sub_22_p9 c4_B1a_sub_22_p10) c4_B1a_sub_22_p11)))

private theorem c4_B1a_sub_23_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 37608380 41083649) (.lf 37608380 41083649)) (.spC (.lf 37315708 40717809) (.spT (.lf 34702349 34702349) (.lf 37242826 40644927)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_23_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34543605 34543605) (.lf 37097620 40481783)) (.spT (.lf 34390134 34390134) (.lf 36952990 40319074))) (.spC (.spT (.lf 34241703 34241703) (.lf 36827054 40157121)) (.spT (.lf 34098090 34098090) (.lf 36701364 40013476)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_23_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33959087 33959087) (.lf 36558645 39870658)) (.spT (.lf 33824497 33824497) (.lf 36451644 39727990))) (.spC (.spT (.lf 33694135 33694135) (.lf 36327417 39586068)) (.spT (.lf 33567824 33567824) (.lf 36238856 39462084)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_23_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33445400 33445400) (.lf 36115179 39338302)) (.spT (.lf 33326704 33326704) (.lf 36009527 39215042))) (.spC (.spT (.lf 33211588 33211588) (.lf 35904305 39092245)) (.spT (.lf 33099911 33099911) (.lf 35816690 38987108)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_23_p4 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32991539 32991539) (.lf 35718267 38872827)) (.spT (.lf 32886345 32886345) (.lf 35613828 38750981))) (.spC (.spT (.lf 32784208 32784208) (.lf 35527134 38646949)) (.spT (.lf 32685014 32685014) (.lf 35440440 38542916)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_23_p5 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32588652 32588652) (.lf 35353830 38456483)) (.spT (.lf 32495021 32495021) (.lf 35284846 38353008))) (.spC (.spT (.lf 32404019 32404019) (.lf 35198844 38249844)) (.spT (.lf 32315554 32315554) (.lf 35112994 38163994)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_23_p6 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32229536 32229536) (.lf 35045202 38079113)) (.spT (.lf 32145879 32145879) (.lf 34976821 37993636))) (.spC (.spT (.lf 32064500 32064500) (.lf 34891570 37925414)) (.spT (.lf 31985322 31985322) (.lf 34840509 37840312)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_23_p7 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31908271 31908271) (.lf 34772476 37755426)) (.spT (.lf 31833275 31833275) (.lf 34704628 37687577))) (.spC (.spT (.lf 31760265 31760265) (.lf 34637010 37603022)) (.spT (.lf 31689177 31689177) (.lf 34586297 37535405)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_23 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37608380 41083649) (.lf 37608380 41083649)) (.spC (.lf 37315708 40717809) (.spT (.lf 34702349 34702349) (.lf 37242826 40644927)))) (.spC (.spC (.spT (.lf 34543605 34543605) (.lf 37097620 40481783)) (.spT (.lf 34390134 34390134) (.lf 36952990 40319074))) (.spC (.spT (.lf 34241703 34241703) (.lf 36827054 40157121)) (.spT (.lf 34098090 34098090) (.lf 36701364 40013476))))) (.spC (.spC (.spC (.spT (.lf 33959087 33959087) (.lf 36558645 39870658)) (.spT (.lf 33824497 33824497) (.lf 36451644 39727990))) (.spC (.spT (.lf 33694135 33694135) (.lf 36327417 39586068)) (.spT (.lf 33567824 33567824) (.lf 36238856 39462084)))) (.spC (.spC (.spT (.lf 33445400 33445400) (.lf 36115179 39338302)) (.spT (.lf 33326704 33326704) (.lf 36009527 39215042))) (.spC (.spT (.lf 33211588 33211588) (.lf 35904305 39092245)) (.spT (.lf 33099911 33099911) (.lf 35816690 38987108)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32991539 32991539) (.lf 35718267 38872827)) (.spT (.lf 32886345 32886345) (.lf 35613828 38750981))) (.spC (.spT (.lf 32784208 32784208) (.lf 35527134 38646949)) (.spT (.lf 32685014 32685014) (.lf 35440440 38542916)))) (.spC (.spC (.spT (.lf 32588652 32588652) (.lf 35353830 38456483)) (.spT (.lf 32495021 32495021) (.lf 35284846 38353008))) (.spC (.spT (.lf 32404019 32404019) (.lf 35198844 38249844)) (.spT (.lf 32315554 32315554) (.lf 35112994 38163994))))) (.spC (.spC (.spC (.spT (.lf 32229536 32229536) (.lf 35045202 38079113)) (.spT (.lf 32145879 32145879) (.lf 34976821 37993636))) (.spC (.spT (.lf 32064500 32064500) (.lf 34891570 37925414)) (.spT (.lf 31985322 31985322) (.lf 34840509 37840312)))) (.spC (.spC (.spT (.lf 31908271 31908271) (.lf 34772476 37755426)) (.spT (.lf 31833275 31833275) (.lf 34704628 37687577))) (.spC (.spT (.lf 31760265 31760265) (.lf 34637010 37603022)) (.spT (.lf 31689177 31689177) (.lf 34586297 37535405))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B1a_sub_23_p0 c4_B1a_sub_23_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B1a_sub_23_p2 c4_B1a_sub_23_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B1a_sub_23_p4 c4_B1a_sub_23_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B1a_sub_23_p6 c4_B1a_sub_23_p7)))

private theorem c4_B1a_sub_24_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31619948 31619948) (.lf 34518054 37454538)) (.spT (.lf 31552518 31552518) (.lf 34450701 37387186))) (.spC (.spT (.lf 31486830 31486830) (.lf 34400286 37319957)) (.spT (.lf 31422828 31422828) (.lf 34349919 37269590)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_24_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31360461 31360461) (.lf 34299585 37202434)) (.spT (.lf 31299678 31299678) (.lf 34249390 37135508))) (.spC (.spT (.lf 31240429 31240429) (.lf 34199277 37085420)) (.spT (.lf 31182669 31182669) (.lf 34149205 37035348)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_24_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31126353 31126353) (.lf 34099268 36968515)) (.spT (.lf 31071437 31071437) (.lf 34049366 36901980))) (.spC (.spT (.lf 31017881 31017881) (.lf 34016131 36852111)) (.spT (.lf 30965644 30965644) (.lf 33966327 36802307)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_24_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30914688 30914688) (.lf 33916701 36752681)) (.spT (.lf 30864977 30864977) (.lf 33883595 36703023))) (.spC (.spT (.lf 30816475 30816475) (.lf 33850522 36653429)) (.spT (.lf 30769148 30769148) (.lf 33800960 36603867)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_24_p4 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30722962 30722962) (.lf 33769286 36556505)) (.spT (.lf 30677887 30677887) (.lf 33719867 36507086))) (.spC (.spT (.lf 30633892 30633892) (.lf 33686954 36474173)) (.spT (.lf 30590947 30590947) (.lf 33654072 36424850)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_24_p5 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30549023 30549023) (.lf 33621094 36391857)) (.spT (.lf 30508094 30508094) (.lf 33588277 36342631))) (.spC (.spT (.lf 30468133 30468133) (.lf 33555492 36309846)) (.spT (.lf 30429114 30429114) (.lf 33522739 36260716)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_24_p6 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30391013 30391013) (.lf 33490655 36228600)) (.spT (.lf 30353805 30353805) (.lf 33474310 36195910))) (.spC (.spT (.lf 30317468 30317468) (.lf 33441644 36163244)) (.spT (.lf 30281980 30281980) (.lf 33409002 36130602)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_24_p7 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30247319 30247319) (.lf 33376337 36081592)) (.spT (.lf 30213463 30213463) (.lf 33360039 36065295))) (.spC (.spT (.lf 30180393 30180393) (.lf 33327477 36016451)) (.spT (.lf 30148090 30148090) (.lf 33311212 36000186)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_24 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31619948 31619948) (.lf 34518054 37454538)) (.spT (.lf 31552518 31552518) (.lf 34450701 37387186))) (.spC (.spT (.lf 31486830 31486830) (.lf 34400286 37319957)) (.spT (.lf 31422828 31422828) (.lf 34349919 37269590)))) (.spC (.spC (.spT (.lf 31360461 31360461) (.lf 34299585 37202434)) (.spT (.lf 31299678 31299678) (.lf 34249390 37135508))) (.spC (.spT (.lf 31240429 31240429) (.lf 34199277 37085420)) (.spT (.lf 31182669 31182669) (.lf 34149205 37035348))))) (.spC (.spC (.spC (.spT (.lf 31126353 31126353) (.lf 34099268 36968515)) (.spT (.lf 31071437 31071437) (.lf 34049366 36901980))) (.spC (.spT (.lf 31017881 31017881) (.lf 34016131 36852111)) (.spT (.lf 30965644 30965644) (.lf 33966327 36802307)))) (.spC (.spC (.spT (.lf 30914688 30914688) (.lf 33916701 36752681)) (.spT (.lf 30864977 30864977) (.lf 33883595 36703023))) (.spC (.spT (.lf 30816475 30816475) (.lf 33850522 36653429)) (.spT (.lf 30769148 30769148) (.lf 33800960 36603867)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30722962 30722962) (.lf 33769286 36556505)) (.spT (.lf 30677887 30677887) (.lf 33719867 36507086))) (.spC (.spT (.lf 30633892 30633892) (.lf 33686954 36474173)) (.spT (.lf 30590947 30590947) (.lf 33654072 36424850)))) (.spC (.spC (.spT (.lf 30549023 30549023) (.lf 33621094 36391857)) (.spT (.lf 30508094 30508094) (.lf 33588277 36342631))) (.spC (.spT (.lf 30468133 30468133) (.lf 33555492 36309846)) (.spT (.lf 30429114 30429114) (.lf 33522739 36260716))))) (.spC (.spC (.spC (.spT (.lf 30391013 30391013) (.lf 33490655 36228600)) (.spT (.lf 30353805 30353805) (.lf 33474310 36195910))) (.spC (.spT (.lf 30317468 30317468) (.lf 33441644 36163244)) (.spT (.lf 30281980 30281980) (.lf 33409002 36130602)))) (.spC (.spC (.spT (.lf 30247319 30247319) (.lf 33376337 36081592)) (.spT (.lf 30213463 30213463) (.lf 33360039 36065295))) (.spC (.spT (.lf 30180393 30180393) (.lf 33327477 36016451)) (.spT (.lf 30148090 30148090) (.lf 33311212 36000186))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B1a_sub_24_p0 c4_B1a_sub_24_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B1a_sub_24_p2 c4_B1a_sub_24_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B1a_sub_24_p4 c4_B1a_sub_24_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B1a_sub_24_p6 c4_B1a_sub_24_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8909832 8909832) (.lf 9667319 10386411)) (.spT (.lf 8896213 8896213) (.lf 9657888 10376980))) (.lf 14522198 14522198)) (.spT (.spC (.spT (.lf 8882649 8882649) (.lf 9639098 10364167)) (.spT (.lf 8869138 8869138) (.lf 9629685 10350047))) (.lf 14497701 14497701))) (.spC (.spT (.lf 19017543 19017543) (.lf 20456601 22050363)) (.spT (.lf 18995152 18995152) (.lf 20446632 22030424)))) (.spT (.spC (.spT (.spC (.spT (.lf 8855681 8855681) (.lf 9615180 10333701)) (.spT (.lf 8842278 8842278) (.lf 9605795 10324316))) (.lf 14473415 14473415)) (.spT (.spC (.spT (.lf 8828928 8828928) (.lf 9591643 10308333)) (.spT (.lf 8815630 8815630) (.lf 9582277 10294283))) (.lf 14449338 14449338))) (.spC (.spT (.lf 18972969 18972969) (.lf 20426621 21999620)) (.spT (.lf 18950991 18950991) (.lf 20406731 21989675))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8802385 8802385) (.lf 9568327 10282194)) (.spT (.lf 8789192 8789192) (.lf 9554304 10268171))) (.lf 14425468 14425468)) (.spT (.spC (.spT (.lf 8776050 8776050) (.lf 9544882 10254407)) (.spT (.lf 8762961 8762961) (.lf 9526221 10240412))) (.lf 14401801 14401801))) (.spC (.spT (.lf 18929216 18929216) (.lf 20386745 21962904)) (.spT (.lf 18907643 18907643) (.lf 20366913 21943073)))) (.spT (.spC (.spT (.spC (.spT (.lf 8749922 8749922) (.lf 9517955 10225676)) (.spT (.lf 8736934 8736934) (.lf 9504012 10211734))) (.lf 14378336 14378336)) (.spT (.spC (.spT (.lf 8723997 8723997) (.lf 9494839 10200893)) (.spT (.lf 8711110 8711110) (.lf 9480938 10186991))) (.lf 14355069 14355069))) (.spC (.spT (.lf 18886267 18886267) (.lf 20343127 21918295)) (.spT (.lf 18865087 18865087) (.lf 20323222 21898390)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37608380 41083649) (.lf 37608380 41083649)) (.spC (.lf 37315708 40717809) (.spT (.lf 34702349 34702349) (.lf 37242826 40644927)))) (.spC (.spC (.spT (.lf 34543605 34543605) (.lf 37097620 40481783)) (.spT (.lf 34390134 34390134) (.lf 36952990 40319074))) (.spC (.spT (.lf 34241703 34241703) (.lf 36827054 40157121)) (.spT (.lf 34098090 34098090) (.lf 36701364 40013476))))) (.spC (.spC (.spC (.spT (.lf 33959087 33959087) (.lf 36558645 39870658)) (.spT (.lf 33824497 33824497) (.lf 36451644 39727990))) (.spC (.spT (.lf 33694135 33694135) (.lf 36327417 39586068)) (.spT (.lf 33567824 33567824) (.lf 36238856 39462084)))) (.spC (.spC (.spT (.lf 33445400 33445400) (.lf 36115179 39338302)) (.spT (.lf 33326704 33326704) (.lf 36009527 39215042))) (.spC (.spT (.lf 33211588 33211588) (.lf 35904305 39092245)) (.spT (.lf 33099911 33099911) (.lf 35816690 38987108)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32991539 32991539) (.lf 35718267 38872827)) (.spT (.lf 32886345 32886345) (.lf 35613828 38750981))) (.spC (.spT (.lf 32784208 32784208) (.lf 35527134 38646949)) (.spT (.lf 32685014 32685014) (.lf 35440440 38542916)))) (.spC (.spC (.spT (.lf 32588652 32588652) (.lf 35353830 38456483)) (.spT (.lf 32495021 32495021) (.lf 35284846 38353008))) (.spC (.spT (.lf 32404019 32404019) (.lf 35198844 38249844)) (.spT (.lf 32315554 32315554) (.lf 35112994 38163994))))) (.spC (.spC (.spC (.spT (.lf 32229536 32229536) (.lf 35045202 38079113)) (.spT (.lf 32145879 32145879) (.lf 34976821 37993636))) (.spC (.spT (.lf 32064500 32064500) (.lf 34891570 37925414)) (.spT (.lf 31985322 31985322) (.lf 34840509 37840312)))) (.spC (.spC (.spT (.lf 31908271 31908271) (.lf 34772476 37755426)) (.spT (.lf 31833275 31833275) (.lf 34704628 37687577))) (.spC (.spT (.lf 31760265 31760265) (.lf 34637010 37603022)) (.spT (.lf 31689177 31689177) (.lf 34586297 37535405))))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31619948 31619948) (.lf 34518054 37454538)) (.spT (.lf 31552518 31552518) (.lf 34450701 37387186))) (.spC (.spT (.lf 31486830 31486830) (.lf 34400286 37319957)) (.spT (.lf 31422828 31422828) (.lf 34349919 37269590)))) (.spC (.spC (.spT (.lf 31360461 31360461) (.lf 34299585 37202434)) (.spT (.lf 31299678 31299678) (.lf 34249390 37135508))) (.spC (.spT (.lf 31240429 31240429) (.lf 34199277 37085420)) (.spT (.lf 31182669 31182669) (.lf 34149205 37035348))))) (.spC (.spC (.spC (.spT (.lf 31126353 31126353) (.lf 34099268 36968515)) (.spT (.lf 31071437 31071437) (.lf 34049366 36901980))) (.spC (.spT (.lf 31017881 31017881) (.lf 34016131 36852111)) (.spT (.lf 30965644 30965644) (.lf 33966327 36802307)))) (.spC (.spC (.spT (.lf 30914688 30914688) (.lf 33916701 36752681)) (.spT (.lf 30864977 30864977) (.lf 33883595 36703023))) (.spC (.spT (.lf 30816475 30816475) (.lf 33850522 36653429)) (.spT (.lf 30769148 30769148) (.lf 33800960 36603867)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30722962 30722962) (.lf 33769286 36556505)) (.spT (.lf 30677887 30677887) (.lf 33719867 36507086))) (.spC (.spT (.lf 30633892 30633892) (.lf 33686954 36474173)) (.spT (.lf 30590947 30590947) (.lf 33654072 36424850)))) (.spC (.spC (.spT (.lf 30549023 30549023) (.lf 33621094 36391857)) (.spT (.lf 30508094 30508094) (.lf 33588277 36342631))) (.spC (.spT (.lf 30468133 30468133) (.lf 33555492 36309846)) (.spT (.lf 30429114 30429114) (.lf 33522739 36260716))))) (.spC (.spC (.spC (.spT (.lf 30391013 30391013) (.lf 33490655 36228600)) (.spT (.lf 30353805 30353805) (.lf 33474310 36195910))) (.spC (.spT (.lf 30317468 30317468) (.lf 33441644 36163244)) (.spT (.lf 30281980 30281980) (.lf 33409002 36130602)))) (.spC (.spC (.spT (.lf 30247319 30247319) (.lf 33376337 36081592)) (.spT (.lf 30213463 30213463) (.lf 33360039 36065295))) (.spC (.spT (.lf 30180393 30180393) (.lf 33327477 36016451)) (.spT (.lf 30148090 30148090) (.lf 33311212 36000186))))))) = true) :=
  ⟨c4_B1a_sub_22, c4_B1a_sub_23, c4_B1a_sub_24⟩
