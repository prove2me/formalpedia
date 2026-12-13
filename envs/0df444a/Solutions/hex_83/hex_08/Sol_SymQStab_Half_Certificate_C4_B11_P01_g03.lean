-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:50.219198+00:00
-- url     : https://prove2.me/submissions/a12377e6-2af4-4877-aec6-910c83282441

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_50_p0 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9463117 15184880) (.lf 11535991 18429378)) (.spT (.lf 9453849 15142863) (.lf 11524692 18384183))) (.lf 15588900 24906754)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p1 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9426152 15092455) (.lf 11490928 18324279)) (.spT (.lf 9416902 15050520) (.lf 11479652 18279172))) (.lf 15558483 24800293)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p2 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9407778 15007482) (.lf 11468529 18233006)) (.spT (.lf 9380108 14960751) (.lf 11434798 18176788))) (.lf 15512931 24678817)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p3 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9363452 14912556) (.lf 11414494 18122883)) (.spT (.lf 9354344 14882368) (.lf 11403391 18089572))) (.lf 15482662 24588009)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p4 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9340725 14834320) (.lf 11386789 18036854)) (.spT (.lf 9322553 14796244) (.lf 11364636 17992547))) (.lf 15445082 24475211)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p5 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9299826 14755092) (.lf 11336930 17943603)) (.spT (.lf 9290762 14714001) (.lf 11325881 17899405))) (.lf 15407430 24377315)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p6 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9281680 14679673) (.lf 11314810 17861963)) (.spT (.lf 9263587 14641764) (.lf 11292753 17817851))) (.lf 15377366 24272093)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p7 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9254540 14556396) (.lf 11281725 17773450)) (.spT (.lf 9192499 14518647) (.lf 11259712 17729424))) (.lf 15347362 24182079)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p8 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9227187 14476306) (.lf 11248380 17683852)) (.spT (.lf 9165312 14438632) (.lf 11226411 17639913))) (.lf 15316943 24090764)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p9 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9191196 14396715) (.lf 11204505 17591750)) (.spT (.lf 9138478 14366952) (.lf 11193542 17558860))) (.lf 15287056 23986160)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p10 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9085897 14293230) (.lf 11182643 17525713)) (.spT (.lf 9068117 14244846) (.lf 11160759 17471003))) (.lf 15257228 23896704)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p11 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9054859 14211012) (.lf 11144442 17432452)) (.spT (.lf 9041550 14177525) (.lf 11128061 17394230))) (.lf 15227458 23807394)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p12 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9028335 14138300) (.lf 11111797 17350304)) (.spT (.lf 9015052 14099429) (.lf 11095449 17306707))) (.lf 15197745 23718256)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p13 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8997462 14072747) (.lf 11073799 17273767)) (.spT (.lf 8988623 14032379) (.lf 11062921 17230255))) (.lf 15168091 23629293)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p14 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8979906 14002634) (.lf 11052191 17197408)) (.spT (.lf 8966674 13963914) (.lf 11035906 17153981))) (.lf 15138495 23540533)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_50_p15 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8953580 13928859) (.lf 11019791 17114267)) (.spT (.lf 8944776 13899484) (.lf 11008955 17081760))) (.lf 15108956 23466687)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_50 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9463117 15184880) (.lf 11535991 18429378)) (.spT (.lf 9453849 15142863) (.lf 11524692 18384183))) (.lf 15588900 24906754)) (.spT (.spC (.spT (.lf 9426152 15092455) (.lf 11490928 18324279)) (.spT (.lf 9416902 15050520) (.lf 11479652 18279172))) (.lf 15558483 24800293))) (.spC (.spT (.spC (.spT (.lf 9407778 15007482) (.lf 11468529 18233006)) (.spT (.lf 9380108 14960751) (.lf 11434798 18176788))) (.lf 15512931 24678817)) (.spT (.spC (.spT (.lf 9363452 14912556) (.lf 11414494 18122883)) (.spT (.lf 9354344 14882368) (.lf 11403391 18089572))) (.lf 15482662 24588009)))) (.spC (.spC (.spT (.spC (.spT (.lf 9340725 14834320) (.lf 11386789 18036854)) (.spT (.lf 9322553 14796244) (.lf 11364636 17992547))) (.lf 15445082 24475211)) (.spT (.spC (.spT (.lf 9299826 14755092) (.lf 11336930 17943603)) (.spT (.lf 9290762 14714001) (.lf 11325881 17899405))) (.lf 15407430 24377315))) (.spC (.spT (.spC (.spT (.lf 9281680 14679673) (.lf 11314810 17861963)) (.spT (.lf 9263587 14641764) (.lf 11292753 17817851))) (.lf 15377366 24272093)) (.spT (.spC (.spT (.lf 9254540 14556396) (.lf 11281725 17773450)) (.spT (.lf 9192499 14518647) (.lf 11259712 17729424))) (.lf 15347362 24182079))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9227187 14476306) (.lf 11248380 17683852)) (.spT (.lf 9165312 14438632) (.lf 11226411 17639913))) (.lf 15316943 24090764)) (.spT (.spC (.spT (.lf 9191196 14396715) (.lf 11204505 17591750)) (.spT (.lf 9138478 14366952) (.lf 11193542 17558860))) (.lf 15287056 23986160))) (.spC (.spT (.spC (.spT (.lf 9085897 14293230) (.lf 11182643 17525713)) (.spT (.lf 9068117 14244846) (.lf 11160759 17471003))) (.lf 15257228 23896704)) (.spT (.spC (.spT (.lf 9054859 14211012) (.lf 11144442 17432452)) (.spT (.lf 9041550 14177525) (.lf 11128061 17394230))) (.lf 15227458 23807394)))) (.spC (.spC (.spT (.spC (.spT (.lf 9028335 14138300) (.lf 11111797 17350304)) (.spT (.lf 9015052 14099429) (.lf 11095449 17306707))) (.lf 15197745 23718256)) (.spT (.spC (.spT (.lf 8997462 14072747) (.lf 11073799 17273767)) (.spT (.lf 8988623 14032379) (.lf 11062921 17230255))) (.lf 15168091 23629293))) (.spC (.spT (.spC (.spT (.lf 8979906 14002634) (.lf 11052191 17197408)) (.spT (.lf 8966674 13963914) (.lf 11035906 17153981))) (.lf 15138495 23540533)) (.spT (.spC (.spT (.lf 8953580 13928859) (.lf 11019791 17114267)) (.spT (.lf 8944776 13899484) (.lf 11008955 17081760))) (.lf 15108956 23466687)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B11_sub_50_p0 c4_B11_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B11_sub_50_p2 c4_B11_sub_50_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B11_sub_50_p4 c4_B11_sub_50_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B11_sub_50_p6 c4_B11_sub_50_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B11_sub_50_p8 c4_B11_sub_50_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B11_sub_50_p10 c4_B11_sub_50_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B11_sub_50_p12 c4_B11_sub_50_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B11_sub_50_p14 c4_B11_sub_50_p15))))

private theorem c4_B11_sub_51_p0 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36807034 64071994) (.lf 36807034 64071994)) (.spC (.lf 36095099 62149770) (.lf 36095099 62149770))) (.spC (.spC (.lf 35176676 60467585) (.lf 35176676 60467585)) (.spC (.lf 34229612 59114636) (.lf 34229612 59114636)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_51_p1 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33781011 57766530) (.lf 33781011 57766530)) (.spC (.lf 33419893 56584687) (.lf 33419893 56584687))) (.spC (.spC (.lf 33095786 55483966) (.lf 33095786 55483966)) (.spC (.lf 32774467 54487879) (.lf 32774467 54487879)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_51_p2 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32484326 53577788) (.lf 32484326 53577788)) (.spC (.lf 32294359 52754598) (.lf 32294359 52754598))) (.spC (.spC (.lf 32107332 52005754) (.lf 32107332 52005754)) (.spC (.lf 31950863 51348587) (.lf 31950863 51348587)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_51_p3 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31795118 50696985) (.lf 31795118 50696985)) (.spC (.lf 31686656 50123681) (.lf 31655712 49999905))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_51_p4 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31578735 49584080) (.spC (.lf 31563316 49476145) (.lf 31563316 49476145))) (.spC (.spC (.lf 31517118 49229676) (.lf 31517118 49229676)) (.spC (.lf 31486340 48998838) (.lf 31486340 48998838)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_51 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36807034 64071994) (.lf 36807034 64071994)) (.spC (.lf 36095099 62149770) (.lf 36095099 62149770))) (.spC (.spC (.lf 35176676 60467585) (.lf 35176676 60467585)) (.spC (.lf 34229612 59114636) (.lf 34229612 59114636)))) (.spC (.spC (.spC (.lf 33781011 57766530) (.lf 33781011 57766530)) (.spC (.lf 33419893 56584687) (.lf 33419893 56584687))) (.spC (.spC (.lf 33095786 55483966) (.lf 33095786 55483966)) (.spC (.lf 32774467 54487879) (.lf 32774467 54487879))))) (.spC (.spC (.spC (.spC (.lf 32484326 53577788) (.lf 32484326 53577788)) (.spC (.lf 32294359 52754598) (.lf 32294359 52754598))) (.spC (.spC (.lf 32107332 52005754) (.lf 32107332 52005754)) (.spC (.lf 31950863 51348587) (.lf 31950863 51348587)))) (.spC (.spC (.spC (.lf 31795118 50696985) (.lf 31795118 50696985)) (.spC (.lf 31686656 50123681) (.lf 31655712 49999905))) (.spC (.spC (.lf 31578735 49584080) (.spC (.lf 31563316 49476145) (.lf 31563316 49476145))) (.spC (.spC (.lf 31517118 49229676) (.lf 31517118 49229676)) (.spC (.lf 31486340 48998838) (.lf 31486340 48998838))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B11_sub_51_p0 c4_B11_sub_51_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B11_sub_51_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B11_sub_51_p3 c4_B11_sub_51_p4)))

private theorem c4_B11_sub_52_p0 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 62692126 109443435) (.lf 62692126 109443435)) (.spC (.lf 61720155 106649019) (.lf 61479061 105986009))) (.spC (.spC (.lf 60505192 104275984) (.lf 60032495 103596483)) (.spC (.lf 58934384 102036129) (.lf 58819278 101575704)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_52_p1 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 58384962 100007697) (.spT (.lf 50027581 85452883) (.lf 58213912 99551565))) (.spC (.spT (.lf 49833299 84602179) (.lf 57987839 98646109)) (.spT (.lf 49639017 83809156) (.lf 57761765 97798333)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_52_p2 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49444729 83073500) (.lf 57535684 97007923)) (.spT (.lf 49300012 82552521) (.lf 57367287 96222070))) (.spC (.spT (.lf 49156141 81866405) (.lf 57199873 95496062)) (.spT (.lf 49012269 81236640) (.lf 57032459 94826405)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_52_p3 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 48712645 80611820) (.lf 56942635 94180182)) (.spT (.lf 48744297 80220288) (.lf 56720636 93514187))) (.spC (.spT (.lf 48475808 79681602) (.lf 56665785 92962646)) (.spT (.lf 48381221 79154680) (.lf 56555217 92409809)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_52_p4 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 48287002 78631850) (.lf 56445080 91861165)) (.spT (.lf 48192783 78106979) (.lf 56334943 91310482))) (.spC (.spT (.lf 48145812 77625521) (.lf 56280036 90816154)) (.spT (.lf 47879211 77171677) (.lf 56225128 90349442)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_52_p5 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 47832818 76720669) (.lf 56170649 89885665)) (.spT (.lf 47786152 76322508) (.lf 56115848 89474660))) (.spC (.spT (.lf 47739520 75924819) (.lf 56061087 89064136)) (.spT (.lf 47716221 75548189) (.lf 56033727 88681093)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_52_p6 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 47692819 75170329) (.lf 56006247 88296794)) (.spT (.lf 47692819 75252370) (.lf 56006247 87941285))) (.spC (.spT (.lf 47646290 74909748) (.lf 55951606 87586284)) (.spT (.lf 47646290 74581906) (.lf 55951606 87258442)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_52 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 62692126 109443435) (.lf 62692126 109443435)) (.spC (.lf 61720155 106649019) (.lf 61479061 105986009))) (.spC (.spC (.lf 60505192 104275984) (.lf 60032495 103596483)) (.spC (.lf 58934384 102036129) (.lf 58819278 101575704)))) (.spC (.spC (.spC (.lf 58384962 100007697) (.spT (.lf 50027581 85452883) (.lf 58213912 99551565))) (.spC (.spT (.lf 49833299 84602179) (.lf 57987839 98646109)) (.spT (.lf 49639017 83809156) (.lf 57761765 97798333)))) (.spC (.spC (.spT (.lf 49444729 83073500) (.lf 57535684 97007923)) (.spT (.lf 49300012 82552521) (.lf 57367287 96222070))) (.spC (.spT (.lf 49156141 81866405) (.lf 57199873 95496062)) (.spT (.lf 49012269 81236640) (.lf 57032459 94826405)))))) (.spC (.spC (.spC (.spC (.spT (.lf 48712645 80611820) (.lf 56942635 94180182)) (.spT (.lf 48744297 80220288) (.lf 56720636 93514187))) (.spC (.spT (.lf 48475808 79681602) (.lf 56665785 92962646)) (.spT (.lf 48381221 79154680) (.lf 56555217 92409809)))) (.spC (.spC (.spT (.lf 48287002 78631850) (.lf 56445080 91861165)) (.spT (.lf 48192783 78106979) (.lf 56334943 91310482))) (.spC (.spT (.lf 48145812 77625521) (.lf 56280036 90816154)) (.spT (.lf 47879211 77171677) (.lf 56225128 90349442))))) (.spC (.spC (.spC (.spT (.lf 47832818 76720669) (.lf 56170649 89885665)) (.spT (.lf 47786152 76322508) (.lf 56115848 89474660))) (.spC (.spT (.lf 47739520 75924819) (.lf 56061087 89064136)) (.spT (.lf 47716221 75548189) (.lf 56033727 88681093)))) (.spC (.spC (.spT (.lf 47692819 75170329) (.lf 56006247 88296794)) (.spT (.lf 47692819 75252370) (.lf 56006247 87941285))) (.spC (.spT (.lf 47646290 74909748) (.lf 55951606 87586284)) (.spT (.lf 47646290 74581906) (.lf 55951606 87258442))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B11_sub_52_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B11_sub_52_p1 c4_B11_sub_52_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B11_sub_52_p3 c4_B11_sub_52_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B11_sub_52_p5 c4_B11_sub_52_p6)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9463117 15184880) (.lf 11535991 18429378)) (.spT (.lf 9453849 15142863) (.lf 11524692 18384183))) (.lf 15588900 24906754)) (.spT (.spC (.spT (.lf 9426152 15092455) (.lf 11490928 18324279)) (.spT (.lf 9416902 15050520) (.lf 11479652 18279172))) (.lf 15558483 24800293))) (.spC (.spT (.spC (.spT (.lf 9407778 15007482) (.lf 11468529 18233006)) (.spT (.lf 9380108 14960751) (.lf 11434798 18176788))) (.lf 15512931 24678817)) (.spT (.spC (.spT (.lf 9363452 14912556) (.lf 11414494 18122883)) (.spT (.lf 9354344 14882368) (.lf 11403391 18089572))) (.lf 15482662 24588009)))) (.spC (.spC (.spT (.spC (.spT (.lf 9340725 14834320) (.lf 11386789 18036854)) (.spT (.lf 9322553 14796244) (.lf 11364636 17992547))) (.lf 15445082 24475211)) (.spT (.spC (.spT (.lf 9299826 14755092) (.lf 11336930 17943603)) (.spT (.lf 9290762 14714001) (.lf 11325881 17899405))) (.lf 15407430 24377315))) (.spC (.spT (.spC (.spT (.lf 9281680 14679673) (.lf 11314810 17861963)) (.spT (.lf 9263587 14641764) (.lf 11292753 17817851))) (.lf 15377366 24272093)) (.spT (.spC (.spT (.lf 9254540 14556396) (.lf 11281725 17773450)) (.spT (.lf 9192499 14518647) (.lf 11259712 17729424))) (.lf 15347362 24182079))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9227187 14476306) (.lf 11248380 17683852)) (.spT (.lf 9165312 14438632) (.lf 11226411 17639913))) (.lf 15316943 24090764)) (.spT (.spC (.spT (.lf 9191196 14396715) (.lf 11204505 17591750)) (.spT (.lf 9138478 14366952) (.lf 11193542 17558860))) (.lf 15287056 23986160))) (.spC (.spT (.spC (.spT (.lf 9085897 14293230) (.lf 11182643 17525713)) (.spT (.lf 9068117 14244846) (.lf 11160759 17471003))) (.lf 15257228 23896704)) (.spT (.spC (.spT (.lf 9054859 14211012) (.lf 11144442 17432452)) (.spT (.lf 9041550 14177525) (.lf 11128061 17394230))) (.lf 15227458 23807394)))) (.spC (.spC (.spT (.spC (.spT (.lf 9028335 14138300) (.lf 11111797 17350304)) (.spT (.lf 9015052 14099429) (.lf 11095449 17306707))) (.lf 15197745 23718256)) (.spT (.spC (.spT (.lf 8997462 14072747) (.lf 11073799 17273767)) (.spT (.lf 8988623 14032379) (.lf 11062921 17230255))) (.lf 15168091 23629293))) (.spC (.spT (.spC (.spT (.lf 8979906 14002634) (.lf 11052191 17197408)) (.spT (.lf 8966674 13963914) (.lf 11035906 17153981))) (.lf 15138495 23540533)) (.spT (.spC (.spT (.lf 8953580 13928859) (.lf 11019791 17114267)) (.spT (.lf 8944776 13899484) (.lf 11008955 17081760))) (.lf 15108956 23466687)))))) = true) ∧
    (evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36807034 64071994) (.lf 36807034 64071994)) (.spC (.lf 36095099 62149770) (.lf 36095099 62149770))) (.spC (.spC (.lf 35176676 60467585) (.lf 35176676 60467585)) (.spC (.lf 34229612 59114636) (.lf 34229612 59114636)))) (.spC (.spC (.spC (.lf 33781011 57766530) (.lf 33781011 57766530)) (.spC (.lf 33419893 56584687) (.lf 33419893 56584687))) (.spC (.spC (.lf 33095786 55483966) (.lf 33095786 55483966)) (.spC (.lf 32774467 54487879) (.lf 32774467 54487879))))) (.spC (.spC (.spC (.spC (.lf 32484326 53577788) (.lf 32484326 53577788)) (.spC (.lf 32294359 52754598) (.lf 32294359 52754598))) (.spC (.spC (.lf 32107332 52005754) (.lf 32107332 52005754)) (.spC (.lf 31950863 51348587) (.lf 31950863 51348587)))) (.spC (.spC (.spC (.lf 31795118 50696985) (.lf 31795118 50696985)) (.spC (.lf 31686656 50123681) (.lf 31655712 49999905))) (.spC (.spC (.lf 31578735 49584080) (.spC (.lf 31563316 49476145) (.lf 31563316 49476145))) (.spC (.spC (.lf 31517118 49229676) (.lf 31517118 49229676)) (.spC (.lf 31486340 48998838) (.lf 31486340 48998838))))))) = true) ∧
    (evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 62692126 109443435) (.lf 62692126 109443435)) (.spC (.lf 61720155 106649019) (.lf 61479061 105986009))) (.spC (.spC (.lf 60505192 104275984) (.lf 60032495 103596483)) (.spC (.lf 58934384 102036129) (.lf 58819278 101575704)))) (.spC (.spC (.spC (.lf 58384962 100007697) (.spT (.lf 50027581 85452883) (.lf 58213912 99551565))) (.spC (.spT (.lf 49833299 84602179) (.lf 57987839 98646109)) (.spT (.lf 49639017 83809156) (.lf 57761765 97798333)))) (.spC (.spC (.spT (.lf 49444729 83073500) (.lf 57535684 97007923)) (.spT (.lf 49300012 82552521) (.lf 57367287 96222070))) (.spC (.spT (.lf 49156141 81866405) (.lf 57199873 95496062)) (.spT (.lf 49012269 81236640) (.lf 57032459 94826405)))))) (.spC (.spC (.spC (.spC (.spT (.lf 48712645 80611820) (.lf 56942635 94180182)) (.spT (.lf 48744297 80220288) (.lf 56720636 93514187))) (.spC (.spT (.lf 48475808 79681602) (.lf 56665785 92962646)) (.spT (.lf 48381221 79154680) (.lf 56555217 92409809)))) (.spC (.spC (.spT (.lf 48287002 78631850) (.lf 56445080 91861165)) (.spT (.lf 48192783 78106979) (.lf 56334943 91310482))) (.spC (.spT (.lf 48145812 77625521) (.lf 56280036 90816154)) (.spT (.lf 47879211 77171677) (.lf 56225128 90349442))))) (.spC (.spC (.spC (.spT (.lf 47832818 76720669) (.lf 56170649 89885665)) (.spT (.lf 47786152 76322508) (.lf 56115848 89474660))) (.spC (.spT (.lf 47739520 75924819) (.lf 56061087 89064136)) (.spT (.lf 47716221 75548189) (.lf 56033727 88681093)))) (.spC (.spC (.spT (.lf 47692819 75170329) (.lf 56006247 88296794)) (.spT (.lf 47692819 75252370) (.lf 56006247 87941285))) (.spC (.spT (.lf 47646290 74909748) (.lf 55951606 87586284)) (.spT (.lf 47646290 74581906) (.lf 55951606 87258442))))))) = true) :=
  ⟨c4_B11_sub_50, c4_B11_sub_51, c4_B11_sub_52⟩
