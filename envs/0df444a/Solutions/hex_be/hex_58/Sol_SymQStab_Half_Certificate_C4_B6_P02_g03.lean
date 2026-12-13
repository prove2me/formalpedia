-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:25:42.191583+00:00
-- url     : https://prove2.me/submissions/bda92c07-ea5d-458b-9ce1-8810304c4720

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_62_p0 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15436681 20712560) (.lf 17800857 23841617)) (.spT (.lf 15414211 20665293) (.lf 17774946 23789795))) (.lf 22417205 30042812)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p1 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15391595 20616639) (.lf 17748866 23736557)) (.spT (.lf 15346765 20556799) (.lf 17697171 23667629))) (.lf 22362582 29922642)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p2 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15324245 20508273) (.lf 17671201 23614539)) (.spT (.lf 15301884 20461236) (.lf 17645416 23562969))) (.lf 22308045 29802727)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p3 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15271962 20411024) (.lf 17610911 23506691)) (.spT (.lf 15249667 20364124) (.lf 17585201 23455273))) (.lf 22242753 29693907)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p4 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15227465 20326922) (.lf 17559599 23413570)) (.spT (.lf 15197811 20273090) (.lf 17525404 23353728))) (.lf 22188744 29585763)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p5 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15175552 20227250) (.lf 17499736 23303376)) (.spT (.lf 15145970 20173550) (.lf 17465623 23243679))) (.lf 22134651 29477578)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p6 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15116417 20126330) (.lf 17431544 23190468)) (.spT (.lf 15067642 20052752) (.lf 17414521 23147911))) (.lf 22091462 29369646)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p7 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15079533 19976202) (.lf 17389011 23100790)) (.spT (.lf 14989629 19929858) (.lf 17363552 23049871))) (.lf 22026804 29261883)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p8 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14960103 19878889) (.lf 17329350 22992756)) (.spT (.lf 14998416 19834157) (.lf 17295471 22941937))) (.lf 21983417 29175592)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p9 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14916321 19795846) (.lf 17278634 22900600)) (.spT (.lf 14894439 19749705) (.lf 17253287 22849905))) (.lf 21929799 29068356)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p10 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14871492 19713317) (.lf 17226706 22808740)) (.spT (.lf 14842531 19652250) (.lf 17193158 22741645))) (.lf 21876390 28961475)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p11 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14828022 19613934) (.lf 17176351 22700310)) (.spT (.lf 14799118 19578098) (.lf 17142869 22658457))) (.lf 21833704 28876104)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p12 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14784665 19534468) (.lf 17126128 22611819)) (.spT (.lf 14755845 19498736) (.lf 17092743 22570089))) (.lf 21769862 28769555)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p13 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14741435 19449287) (.lf 17076051 22517640)) (.spT (.lf 14712671 19413625) (.lf 17042732 22475991))) (.lf 21727384 28663360)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p14 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14698261 19370298) (.lf 17026040 22429664)) (.spT (.lf 14669553 19326392) (.lf 16992786 22379784))) (.lf 21684907 28578425)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_62_p15 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14653616 19288718) (.lf 16974325 22338792)) (.spT (.lf 14625107 19187195) (.lf 16941301 22297512))) (.lf 21642594 28493801)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_62 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15436681 20712560) (.lf 17800857 23841617)) (.spT (.lf 15414211 20665293) (.lf 17774946 23789795))) (.lf 22417205 30042812)) (.spT (.spC (.spT (.lf 15391595 20616639) (.lf 17748866 23736557)) (.spT (.lf 15346765 20556799) (.lf 17697171 23667629))) (.lf 22362582 29922642))) (.spC (.spT (.spC (.spT (.lf 15324245 20508273) (.lf 17671201 23614539)) (.spT (.lf 15301884 20461236) (.lf 17645416 23562969))) (.lf 22308045 29802727)) (.spT (.spC (.spT (.lf 15271962 20411024) (.lf 17610911 23506691)) (.spT (.lf 15249667 20364124) (.lf 17585201 23455273))) (.lf 22242753 29693907)))) (.spC (.spC (.spT (.spC (.spT (.lf 15227465 20326922) (.lf 17559599 23413570)) (.spT (.lf 15197811 20273090) (.lf 17525404 23353728))) (.lf 22188744 29585763)) (.spT (.spC (.spT (.lf 15175552 20227250) (.lf 17499736 23303376)) (.spT (.lf 15145970 20173550) (.lf 17465623 23243679))) (.lf 22134651 29477578))) (.spC (.spT (.spC (.spT (.lf 15116417 20126330) (.lf 17431544 23190468)) (.spT (.lf 15067642 20052752) (.lf 17414521 23147911))) (.lf 22091462 29369646)) (.spT (.spC (.spT (.lf 15079533 19976202) (.lf 17389011 23100790)) (.spT (.lf 14989629 19929858) (.lf 17363552 23049871))) (.lf 22026804 29261883))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14960103 19878889) (.lf 17329350 22992756)) (.spT (.lf 14998416 19834157) (.lf 17295471 22941937))) (.lf 21983417 29175592)) (.spT (.spC (.spT (.lf 14916321 19795846) (.lf 17278634 22900600)) (.spT (.lf 14894439 19749705) (.lf 17253287 22849905))) (.lf 21929799 29068356))) (.spC (.spT (.spC (.spT (.lf 14871492 19713317) (.lf 17226706 22808740)) (.spT (.lf 14842531 19652250) (.lf 17193158 22741645))) (.lf 21876390 28961475)) (.spT (.spC (.spT (.lf 14828022 19613934) (.lf 17176351 22700310)) (.spT (.lf 14799118 19578098) (.lf 17142869 22658457))) (.lf 21833704 28876104)))) (.spC (.spC (.spT (.spC (.spT (.lf 14784665 19534468) (.lf 17126128 22611819)) (.spT (.lf 14755845 19498736) (.lf 17092743 22570089))) (.lf 21769862 28769555)) (.spT (.spC (.spT (.lf 14741435 19449287) (.lf 17076051 22517640)) (.spT (.lf 14712671 19413625) (.lf 17042732 22475991))) (.lf 21727384 28663360))) (.spC (.spT (.spC (.spT (.lf 14698261 19370298) (.lf 17026040 22429664)) (.spT (.lf 14669553 19326392) (.lf 16992786 22379784))) (.lf 21684907 28578425)) (.spT (.spC (.spT (.lf 14653616 19288718) (.lf 16974325 22338792)) (.spT (.lf 14625107 19187195) (.lf 16941301 22297512))) (.lf 21642594 28493801)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B6_sub_62_p0 c4_B6_sub_62_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B6_sub_62_p2 c4_B6_sub_62_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B6_sub_62_p4 c4_B6_sub_62_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B6_sub_62_p6 c4_B6_sub_62_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B6_sub_62_p8 c4_B6_sub_62_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B6_sub_62_p10 c4_B6_sub_62_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B6_sub_62_p12 c4_B6_sub_62_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B6_sub_62_p14 c4_B6_sub_62_p15))))

private theorem c4_B6_sub_63_p0 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14605179 19144419) (.lf 16918216 22250497)) (.spT (.lf 14517857 19107772) (.lf 16893506 22209314))) (.lf 26315322 34548245)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p1 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14503659 19063267) (.lf 16876985 22161776)) (.spT (.lf 14515380 19034912) (.lf 16852323 22128894))) (.lf 26263975 34451970)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p2 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14494124 18992014) (.lf 16827645 22081465)) (.spT (.lf 14505742 18947305) (.lf 16803031 22032237))) (.lf 26212728 34355882)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p3 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14418966 18910756) (.lf 16778433 21991172)) (.spT (.lf 14397855 18874324) (.lf 16753867 21950229))) (.lf 26161581 34259981)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p4 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14383808 18837983) (.lf 16737522 21910887)) (.spT (.lf 14369761 18800120) (.lf 16721176 21870024))) (.lf 26110534 34237483)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p5 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14341722 18765221) (.lf 16688550 21829135)) (.spT (.lf 14327703 18735590) (.lf 16672236 21796508))) (.lf 26059586 34141793)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p6 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14306742 18693075) (.lf 16647846 21749516)) (.spT (.lf 14285755 18656855) (.lf 16623423 21708812))) (.lf 26008738 34046290)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p7 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14269959 18621323) (.lf 16605044 21669906)) (.spT (.lf 14249117 18585355) (.lf 16580791 21629484))) (.lf 26041188 33950974)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p8 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14235291 18548899) (.lf 16564702 21590075)) (.spT (.lf 14149868 18448372) (.lf 16540485 21549712))) (.lf 26003241 33869392)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p9 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14129150 18414186) (.lf 16516267 21510986)) (.spT (.lf 14115366 18376923) (.lf 16500154 21470702))) (.lf 25952503 33774400)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p10 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14094702 18345130) (.lf 16475999 21434380)) (.spT (.lf 14074066 18309448) (.lf 16451876 21394175))) (.lf 25901864 33689948)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p11 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14064860 18270023) (.lf 16441115 21352732)) (.spT (.lf 14051192 18241063) (.lf 16425137 21320776))) (.lf 25781326 33598313)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p12 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14023728 18202735) (.lf 16393033 21276429)) (.spT (.lf 14010086 18173832) (.lf 16377087 21244536))) (.lf 25895877 33514022)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p13 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13989573 18136772) (.lf 16353109 21202980)) (.spT (.lf 13975952 18107911) (.lf 16337185 21171134))) (.lf 25857962 33422656)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p14 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13955506 18075618) (.lf 16313285 21134359)) (.spT (.lf 13955506 18043819) (.lf 16313285 21102560))) (.lf 25820133 33352058)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_63_p15 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13928275 18011403) (.lf 16281454 21064176)) (.spT (.lf 13914700 17982641) (.lf 16265585 21032438))) (.lf 25769752 33258035)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_63 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14605179 19144419) (.lf 16918216 22250497)) (.spT (.lf 14517857 19107772) (.lf 16893506 22209314))) (.lf 26315322 34548245)) (.spT (.spC (.spT (.lf 14503659 19063267) (.lf 16876985 22161776)) (.spT (.lf 14515380 19034912) (.lf 16852323 22128894))) (.lf 26263975 34451970))) (.spC (.spT (.spC (.spT (.lf 14494124 18992014) (.lf 16827645 22081465)) (.spT (.lf 14505742 18947305) (.lf 16803031 22032237))) (.lf 26212728 34355882)) (.spT (.spC (.spT (.lf 14418966 18910756) (.lf 16778433 21991172)) (.spT (.lf 14397855 18874324) (.lf 16753867 21950229))) (.lf 26161581 34259981)))) (.spC (.spC (.spT (.spC (.spT (.lf 14383808 18837983) (.lf 16737522 21910887)) (.spT (.lf 14369761 18800120) (.lf 16721176 21870024))) (.lf 26110534 34237483)) (.spT (.spC (.spT (.lf 14341722 18765221) (.lf 16688550 21829135)) (.spT (.lf 14327703 18735590) (.lf 16672236 21796508))) (.lf 26059586 34141793))) (.spC (.spT (.spC (.spT (.lf 14306742 18693075) (.lf 16647846 21749516)) (.spT (.lf 14285755 18656855) (.lf 16623423 21708812))) (.lf 26008738 34046290)) (.spT (.spC (.spT (.lf 14269959 18621323) (.lf 16605044 21669906)) (.spT (.lf 14249117 18585355) (.lf 16580791 21629484))) (.lf 26041188 33950974))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14235291 18548899) (.lf 16564702 21590075)) (.spT (.lf 14149868 18448372) (.lf 16540485 21549712))) (.lf 26003241 33869392)) (.spT (.spC (.spT (.lf 14129150 18414186) (.lf 16516267 21510986)) (.spT (.lf 14115366 18376923) (.lf 16500154 21470702))) (.lf 25952503 33774400))) (.spC (.spT (.spC (.spT (.lf 14094702 18345130) (.lf 16475999 21434380)) (.spT (.lf 14074066 18309448) (.lf 16451876 21394175))) (.lf 25901864 33689948)) (.spT (.spC (.spT (.lf 14064860 18270023) (.lf 16441115 21352732)) (.spT (.lf 14051192 18241063) (.lf 16425137 21320776))) (.lf 25781326 33598313)))) (.spC (.spC (.spT (.spC (.spT (.lf 14023728 18202735) (.lf 16393033 21276429)) (.spT (.lf 14010086 18173832) (.lf 16377087 21244536))) (.lf 25895877 33514022)) (.spT (.spC (.spT (.lf 13989573 18136772) (.lf 16353109 21202980)) (.spT (.lf 13975952 18107911) (.lf 16337185 21171134))) (.lf 25857962 33422656))) (.spC (.spT (.spC (.spT (.lf 13955506 18075618) (.lf 16313285 21134359)) (.spT (.lf 13955506 18043819) (.lf 16313285 21102560))) (.lf 25820133 33352058)) (.spT (.spC (.spT (.lf 13928275 18011403) (.lf 16281454 21064176)) (.spT (.lf 13914700 17982641) (.lf 16265585 21032438))) (.lf 25769752 33258035)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B6_sub_63_p0 c4_B6_sub_63_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B6_sub_63_p2 c4_B6_sub_63_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B6_sub_63_p4 c4_B6_sub_63_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B6_sub_63_p6 c4_B6_sub_63_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B6_sub_63_p8 c4_B6_sub_63_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B6_sub_63_p10 c4_B6_sub_63_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B6_sub_63_p12 c4_B6_sub_63_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B6_sub_63_p14 c4_B6_sub_63_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15436681 20712560) (.lf 17800857 23841617)) (.spT (.lf 15414211 20665293) (.lf 17774946 23789795))) (.lf 22417205 30042812)) (.spT (.spC (.spT (.lf 15391595 20616639) (.lf 17748866 23736557)) (.spT (.lf 15346765 20556799) (.lf 17697171 23667629))) (.lf 22362582 29922642))) (.spC (.spT (.spC (.spT (.lf 15324245 20508273) (.lf 17671201 23614539)) (.spT (.lf 15301884 20461236) (.lf 17645416 23562969))) (.lf 22308045 29802727)) (.spT (.spC (.spT (.lf 15271962 20411024) (.lf 17610911 23506691)) (.spT (.lf 15249667 20364124) (.lf 17585201 23455273))) (.lf 22242753 29693907)))) (.spC (.spC (.spT (.spC (.spT (.lf 15227465 20326922) (.lf 17559599 23413570)) (.spT (.lf 15197811 20273090) (.lf 17525404 23353728))) (.lf 22188744 29585763)) (.spT (.spC (.spT (.lf 15175552 20227250) (.lf 17499736 23303376)) (.spT (.lf 15145970 20173550) (.lf 17465623 23243679))) (.lf 22134651 29477578))) (.spC (.spT (.spC (.spT (.lf 15116417 20126330) (.lf 17431544 23190468)) (.spT (.lf 15067642 20052752) (.lf 17414521 23147911))) (.lf 22091462 29369646)) (.spT (.spC (.spT (.lf 15079533 19976202) (.lf 17389011 23100790)) (.spT (.lf 14989629 19929858) (.lf 17363552 23049871))) (.lf 22026804 29261883))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14960103 19878889) (.lf 17329350 22992756)) (.spT (.lf 14998416 19834157) (.lf 17295471 22941937))) (.lf 21983417 29175592)) (.spT (.spC (.spT (.lf 14916321 19795846) (.lf 17278634 22900600)) (.spT (.lf 14894439 19749705) (.lf 17253287 22849905))) (.lf 21929799 29068356))) (.spC (.spT (.spC (.spT (.lf 14871492 19713317) (.lf 17226706 22808740)) (.spT (.lf 14842531 19652250) (.lf 17193158 22741645))) (.lf 21876390 28961475)) (.spT (.spC (.spT (.lf 14828022 19613934) (.lf 17176351 22700310)) (.spT (.lf 14799118 19578098) (.lf 17142869 22658457))) (.lf 21833704 28876104)))) (.spC (.spC (.spT (.spC (.spT (.lf 14784665 19534468) (.lf 17126128 22611819)) (.spT (.lf 14755845 19498736) (.lf 17092743 22570089))) (.lf 21769862 28769555)) (.spT (.spC (.spT (.lf 14741435 19449287) (.lf 17076051 22517640)) (.spT (.lf 14712671 19413625) (.lf 17042732 22475991))) (.lf 21727384 28663360))) (.spC (.spT (.spC (.spT (.lf 14698261 19370298) (.lf 17026040 22429664)) (.spT (.lf 14669553 19326392) (.lf 16992786 22379784))) (.lf 21684907 28578425)) (.spT (.spC (.spT (.lf 14653616 19288718) (.lf 16974325 22338792)) (.spT (.lf 14625107 19187195) (.lf 16941301 22297512))) (.lf 21642594 28493801)))))) = true) ∧
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14605179 19144419) (.lf 16918216 22250497)) (.spT (.lf 14517857 19107772) (.lf 16893506 22209314))) (.lf 26315322 34548245)) (.spT (.spC (.spT (.lf 14503659 19063267) (.lf 16876985 22161776)) (.spT (.lf 14515380 19034912) (.lf 16852323 22128894))) (.lf 26263975 34451970))) (.spC (.spT (.spC (.spT (.lf 14494124 18992014) (.lf 16827645 22081465)) (.spT (.lf 14505742 18947305) (.lf 16803031 22032237))) (.lf 26212728 34355882)) (.spT (.spC (.spT (.lf 14418966 18910756) (.lf 16778433 21991172)) (.spT (.lf 14397855 18874324) (.lf 16753867 21950229))) (.lf 26161581 34259981)))) (.spC (.spC (.spT (.spC (.spT (.lf 14383808 18837983) (.lf 16737522 21910887)) (.spT (.lf 14369761 18800120) (.lf 16721176 21870024))) (.lf 26110534 34237483)) (.spT (.spC (.spT (.lf 14341722 18765221) (.lf 16688550 21829135)) (.spT (.lf 14327703 18735590) (.lf 16672236 21796508))) (.lf 26059586 34141793))) (.spC (.spT (.spC (.spT (.lf 14306742 18693075) (.lf 16647846 21749516)) (.spT (.lf 14285755 18656855) (.lf 16623423 21708812))) (.lf 26008738 34046290)) (.spT (.spC (.spT (.lf 14269959 18621323) (.lf 16605044 21669906)) (.spT (.lf 14249117 18585355) (.lf 16580791 21629484))) (.lf 26041188 33950974))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14235291 18548899) (.lf 16564702 21590075)) (.spT (.lf 14149868 18448372) (.lf 16540485 21549712))) (.lf 26003241 33869392)) (.spT (.spC (.spT (.lf 14129150 18414186) (.lf 16516267 21510986)) (.spT (.lf 14115366 18376923) (.lf 16500154 21470702))) (.lf 25952503 33774400))) (.spC (.spT (.spC (.spT (.lf 14094702 18345130) (.lf 16475999 21434380)) (.spT (.lf 14074066 18309448) (.lf 16451876 21394175))) (.lf 25901864 33689948)) (.spT (.spC (.spT (.lf 14064860 18270023) (.lf 16441115 21352732)) (.spT (.lf 14051192 18241063) (.lf 16425137 21320776))) (.lf 25781326 33598313)))) (.spC (.spC (.spT (.spC (.spT (.lf 14023728 18202735) (.lf 16393033 21276429)) (.spT (.lf 14010086 18173832) (.lf 16377087 21244536))) (.lf 25895877 33514022)) (.spT (.spC (.spT (.lf 13989573 18136772) (.lf 16353109 21202980)) (.spT (.lf 13975952 18107911) (.lf 16337185 21171134))) (.lf 25857962 33422656))) (.spC (.spT (.spC (.spT (.lf 13955506 18075618) (.lf 16313285 21134359)) (.spT (.lf 13955506 18043819) (.lf 16313285 21102560))) (.lf 25820133 33352058)) (.spT (.spC (.spT (.lf 13928275 18011403) (.lf 16281454 21064176)) (.spT (.lf 13914700 17982641) (.lf 16265585 21032438))) (.lf 25769752 33258035)))))) = true) :=
  ⟨c4_B6_sub_62, c4_B6_sub_63⟩
