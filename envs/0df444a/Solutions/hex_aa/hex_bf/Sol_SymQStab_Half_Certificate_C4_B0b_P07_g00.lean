-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P07_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:21:55.724133+00:00
-- url     : https://prove2.me/submissions/ccb3114c-29fd-43ed-b98c-897deb4c7f6a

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_109_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35312258 35312258) (.lf 37601786 38250436)) (.spT (.lf 35226876 35226876) (.lf 37510074 38158724))) (.lf 48358127 48358127)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35142689 35142689) (.lf 37436866 38085985)) (.spT (.lf 35059674 35059674) (.lf 37345556 37994675))) (.lf 48157181 48157181)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34977811 34977811) (.lf 37254565 37885969)) (.spT (.lf 34897079 34897079) (.lf 37181838 37813242))) (.lf 47962057 47962057)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34817460 34817460) (.lf 37086182 37718069)) (.spT (.lf 34738932 34738932) (.lf 37013818 37645706))) (.lf 47772550 47772550)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34661478 34661478) (.lf 36923925 37556353)) (.spT (.lf 34585079 34585079) (.lf 36851878 37484307))) (.lf 47588465 47588465)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34509716 34509716) (.lf 36779972 37412880)) (.spT (.lf 34435373 34435373) (.lf 36690265 37323173))) (.lf 47409619 47409619)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34362032 34362032) (.lf 36618708 37252094)) (.spT (.lf 34289675 34289675) (.lf 36547222 37180608))) (.lf 47235832 47235832)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34218288 34218288) (.lf 36470935 37104797)) (.spT (.lf 34147853 34147853) (.lf 36399807 37033669))) (.lf 47066937 47066937)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34078354 34078354) (.lf 36329693 36966422)) (.spT (.lf 34009777 34009777) (.lf 36258806 36895535))) (.lf 46902771 46902771)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33942106 33942106) (.lf 36188057 36825170)) (.spT (.lf 33875327 33875327) (.lf 36117446 36754559))) (.lf 46743180 46743180)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33809425 33809425) (.lf 36047015 36684463)) (.spT (.lf 33744386 33744386) (.lf 35994238 36631685))) (.lf 46588016 46588016)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33680196 33680196) (.lf 35901496 36556810)) (.spT (.lf 33616842 33616842) (.lf 35848957 36486759))) (.lf 46437139 46437139)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p12 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33554311 33554311) (.lf 35784200 36422440)) (.spT (.lf 33492589 33492589) (.lf 35714309 36352549))) (.lf 46290412 46290412)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p13 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33431665 33431665) (.lf 35662069 36300641)) (.spT (.lf 33371525 33371525) (.lf 35592417 36213576))) (.lf 46147706 46147706)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p14 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33312158 33312158) (.lf 35535489 36169520)) (.spT (.lf 33253551 33253551) (.lf 35483460 36117492))) (.lf 46008898 46008898)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_109_p15 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33195694 33195694) (.lf 35414266 36051120)) (.spT (.lf 33138574 33138574) (.lf 35362415 35999269))) (.lf 45873868 45873868)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_109 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35312258 35312258) (.lf 37601786 38250436)) (.spT (.lf 35226876 35226876) (.lf 37510074 38158724))) (.lf 48358127 48358127)) (.spT (.spC (.spT (.lf 35142689 35142689) (.lf 37436866 38085985)) (.spT (.lf 35059674 35059674) (.lf 37345556 37994675))) (.lf 48157181 48157181))) (.spC (.spT (.spC (.spT (.lf 34977811 34977811) (.lf 37254565 37885969)) (.spT (.lf 34897079 34897079) (.lf 37181838 37813242))) (.lf 47962057 47962057)) (.spT (.spC (.spT (.lf 34817460 34817460) (.lf 37086182 37718069)) (.spT (.lf 34738932 34738932) (.lf 37013818 37645706))) (.lf 47772550 47772550)))) (.spC (.spC (.spT (.spC (.spT (.lf 34661478 34661478) (.lf 36923925 37556353)) (.spT (.lf 34585079 34585079) (.lf 36851878 37484307))) (.lf 47588465 47588465)) (.spT (.spC (.spT (.lf 34509716 34509716) (.lf 36779972 37412880)) (.spT (.lf 34435373 34435373) (.lf 36690265 37323173))) (.lf 47409619 47409619))) (.spC (.spT (.spC (.spT (.lf 34362032 34362032) (.lf 36618708 37252094)) (.spT (.lf 34289675 34289675) (.lf 36547222 37180608))) (.lf 47235832 47235832)) (.spT (.spC (.spT (.lf 34218288 34218288) (.lf 36470935 37104797)) (.spT (.lf 34147853 34147853) (.lf 36399807 37033669))) (.lf 47066937 47066937))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34078354 34078354) (.lf 36329693 36966422)) (.spT (.lf 34009777 34009777) (.lf 36258806 36895535))) (.lf 46902771 46902771)) (.spT (.spC (.spT (.lf 33942106 33942106) (.lf 36188057 36825170)) (.spT (.lf 33875327 33875327) (.lf 36117446 36754559))) (.lf 46743180 46743180))) (.spC (.spT (.spC (.spT (.lf 33809425 33809425) (.lf 36047015 36684463)) (.spT (.lf 33744386 33744386) (.lf 35994238 36631685))) (.lf 46588016 46588016)) (.spT (.spC (.spT (.lf 33680196 33680196) (.lf 35901496 36556810)) (.spT (.lf 33616842 33616842) (.lf 35848957 36486759))) (.lf 46437139 46437139)))) (.spC (.spC (.spT (.spC (.spT (.lf 33554311 33554311) (.lf 35784200 36422440)) (.spT (.lf 33492589 33492589) (.lf 35714309 36352549))) (.lf 46290412 46290412)) (.spT (.spC (.spT (.lf 33431665 33431665) (.lf 35662069 36300641)) (.spT (.lf 33371525 33371525) (.lf 35592417 36213576))) (.lf 46147706 46147706))) (.spC (.spT (.spC (.spT (.lf 33312158 33312158) (.lf 35535489 36169520)) (.spT (.lf 33253551 33253551) (.lf 35483460 36117492))) (.lf 46008898 46008898)) (.spT (.spC (.spT (.lf 33195694 33195694) (.lf 35414266 36051120)) (.spT (.lf 33138574 33138574) (.lf 35362415 35999269))) (.lf 45873868 45873868)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B0b_sub_109_p0 c4_B0b_sub_109_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B0b_sub_109_p2 c4_B0b_sub_109_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B0b_sub_109_p4 c4_B0b_sub_109_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B0b_sub_109_p6 c4_B0b_sub_109_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B0b_sub_109_p8 c4_B0b_sub_109_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B0b_sub_109_p10 c4_B0b_sub_109_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B0b_sub_109_p12 c4_B0b_sub_109_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B0b_sub_109_p14 c4_B0b_sub_109_p15))))

private theorem c4_B0b_sub_110_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33082181 33082181) (.lf 35305613 35943041)) (.spT (.lf 33026504 33026504) (.lf 35236757 35874186))) (.lf 45742502 45742502)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32971531 32971531) (.lf 35185166 35822940)) (.spT (.lf 32917253 32917253) (.lf 35133676 35771450))) (.lf 45614690 45614690)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32863659 32863659) (.lf 35082235 35720296)) (.spT (.lf 32810739 32810739) (.lf 35013782 35651843))) (.lf 45490329 45490329)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32758484 32758484) (.lf 34962542 35600946)) (.spT (.lf 32706883 32706883) (.lf 34911352 35549757))) (.lf 45369316 45369316)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32655927 32655927) (.lf 34860259 35498777)) (.spT (.lf 32605607 32605607) (.lf 34809219 35447737))) (.lf 45251554 45251554)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32555914 32555914) (.lf 34753416 35392219)) (.spT (.lf 32506838 32506838) (.lf 34702558 35341360))) (.lf 45136951 45136951)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32458372 32458372) (.lf 34651831 35290974)) (.spT (.lf 32410506 32410506) (.lf 34601121 35240264))) (.lf 45025418 45025418)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32363232 32363232) (.lf 34550452 35189878)) (.spT (.lf 32316541 32316541) (.lf 34499866 35139292))) (.lf 44916867 44916867)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32270426 32270426) (.lf 34449826 35089401)) (.spT (.lf 32224879 32224879) (.lf 34416183 35055758))) (.lf 44811217 44811217)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32179892 32179892) (.lf 34360927 34995909)) (.spT (.lf 32135457 32135457) (.lf 34327404 34962386))) (.lf 44708387 44708387)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32091566 32091566) (.lf 34277185 34912403)) (.spT (.lf 32048213 32048213) (.lf 34227023 34862241))) (.lf 44608301 44608301)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32005390 32005390) (.lf 34176910 34812479)) (.spT (.lf 31963089 31963089) (.lf 34143567 34779136))) (.lf 44510884 44510884)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p12 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31921305 31921305) (.lf 34110336 34746044)) (.spT (.lf 31880029 31880029) (.lf 34060418 34696126))) (.lf 44416066 44416066)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p13 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31839256 31839256) (.lf 34027180 34663179)) (.spT (.lf 31798979 31798979) (.lf 33977384 34613383))) (.lf 44323778 44323778)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p14 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31759191 31759191) (.lf 33927613 34563901)) (.spT (.lf 31719886 31719886) (.lf 33894496 34530785))) (.lf 44233953 44233953)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_110_p15 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31681057 31681057) (.lf 33861412 34497933)) (.spT (.lf 31642699 31642699) (.lf 33811835 34448355))) (.lf 44146529 44146529)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_110 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33082181 33082181) (.lf 35305613 35943041)) (.spT (.lf 33026504 33026504) (.lf 35236757 35874186))) (.lf 45742502 45742502)) (.spT (.spC (.spT (.lf 32971531 32971531) (.lf 35185166 35822940)) (.spT (.lf 32917253 32917253) (.lf 35133676 35771450))) (.lf 45614690 45614690))) (.spC (.spT (.spC (.spT (.lf 32863659 32863659) (.lf 35082235 35720296)) (.spT (.lf 32810739 32810739) (.lf 35013782 35651843))) (.lf 45490329 45490329)) (.spT (.spC (.spT (.lf 32758484 32758484) (.lf 34962542 35600946)) (.spT (.lf 32706883 32706883) (.lf 34911352 35549757))) (.lf 45369316 45369316)))) (.spC (.spC (.spT (.spC (.spT (.lf 32655927 32655927) (.lf 34860259 35498777)) (.spT (.lf 32605607 32605607) (.lf 34809219 35447737))) (.lf 45251554 45251554)) (.spT (.spC (.spT (.lf 32555914 32555914) (.lf 34753416 35392219)) (.spT (.lf 32506838 32506838) (.lf 34702558 35341360))) (.lf 45136951 45136951))) (.spC (.spT (.spC (.spT (.lf 32458372 32458372) (.lf 34651831 35290974)) (.spT (.lf 32410506 32410506) (.lf 34601121 35240264))) (.lf 45025418 45025418)) (.spT (.spC (.spT (.lf 32363232 32363232) (.lf 34550452 35189878)) (.spT (.lf 32316541 32316541) (.lf 34499866 35139292))) (.lf 44916867 44916867))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32270426 32270426) (.lf 34449826 35089401)) (.spT (.lf 32224879 32224879) (.lf 34416183 35055758))) (.lf 44811217 44811217)) (.spT (.spC (.spT (.lf 32179892 32179892) (.lf 34360927 34995909)) (.spT (.lf 32135457 32135457) (.lf 34327404 34962386))) (.lf 44708387 44708387))) (.spC (.spT (.spC (.spT (.lf 32091566 32091566) (.lf 34277185 34912403)) (.spT (.lf 32048213 32048213) (.lf 34227023 34862241))) (.lf 44608301 44608301)) (.spT (.spC (.spT (.lf 32005390 32005390) (.lf 34176910 34812479)) (.spT (.lf 31963089 31963089) (.lf 34143567 34779136))) (.lf 44510884 44510884)))) (.spC (.spC (.spT (.spC (.spT (.lf 31921305 31921305) (.lf 34110336 34746044)) (.spT (.lf 31880029 31880029) (.lf 34060418 34696126))) (.lf 44416066 44416066)) (.spT (.spC (.spT (.lf 31839256 31839256) (.lf 34027180 34663179)) (.spT (.lf 31798979 31798979) (.lf 33977384 34613383))) (.lf 44323778 44323778))) (.spC (.spT (.spC (.spT (.lf 31759191 31759191) (.lf 33927613 34563901)) (.spT (.lf 31719886 31719886) (.lf 33894496 34530785))) (.lf 44233953 44233953)) (.spT (.spC (.spT (.lf 31681057 31681057) (.lf 33861412 34497933)) (.spT (.lf 31642699 31642699) (.lf 33811835 34448355))) (.lf 44146529 44146529)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B0b_sub_110_p0 c4_B0b_sub_110_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B0b_sub_110_p2 c4_B0b_sub_110_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B0b_sub_110_p4 c4_B0b_sub_110_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B0b_sub_110_p6 c4_B0b_sub_110_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B0b_sub_110_p8 c4_B0b_sub_110_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B0b_sub_110_p10 c4_B0b_sub_110_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B0b_sub_110_p12 c4_B0b_sub_110_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B0b_sub_110_p14 c4_B0b_sub_110_p15))))

private theorem c4_B0b_sub_111_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31604805 31604805) (.lf 33780089 34417006)) (.spT (.lf 31567369 31567369) (.lf 33730607 34367523))) (.lf 44061442 44061442)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31530387 31530387) (.lf 33697699 34334903)) (.spT (.lf 31493851 31493851) (.lf 33664791 34301995))) (.lf 43978635 43978635)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31457756 31457756) (.lf 33615581 34269437)) (.spT (.lf 31422097 31422097) (.lf 33582737 34236594))) (.lf 43898049 43898049)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31386868 31386868) (.lf 33549990 34204044)) (.spT (.lf 31352064 31352064) (.lf 33517210 34171264))) (.lf 43819629 43819629)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31317680 31317680) (.lf 33484597 34138848)) (.spT (.lf 31283710 31283710) (.lf 33435524 34089774))) (.lf 43743321 43743321)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31250150 31250150) (.lf 33409664 34052479)) (.spT (.lf 31216994 31216994) (.lf 33377069 34019884))) (.lf 43669075 43669075)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31184238 31184238) (.lf 33344474 33987544)) (.spT (.lf 31151876 31151876) (.lf 33311943 33955013))) (.lf 43596839 43596839)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31119904 31119904) (.lf 33279412 33925121)) (.spT (.lf 31088317 31088317) (.lf 33246944 33892653))) (.lf 43526566 43526566)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31057111 31057111) (.lf 33214596 33860483)) (.spT (.lf 31026282 31026282) (.lf 33182192 33828078))) (.lf 43458209 43458209)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30995823 30995823) (.lf 33149787 33795861)) (.spT (.lf 30965733 30965733) (.lf 33117430 33763504))) (.lf 43391722 43391722)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30936005 30936005) (.lf 33085144 33731467)) (.spT (.lf 30906636 30906636) (.lf 33052850 33699173))) (.lf 43327063 43327063)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30877621 30877621) (.lf 33020580 33683212)) (.spT (.lf 30848957 30848957) (.lf 32988333 33650965))) (.lf 43264188 43264188)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p12 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30820640 30820640) (.lf 32967495 33630289)) (.spT (.lf 30792665 30792665) (.lf 32935331 33598126))) (.lf 43203057 43203057)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p13 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30765028 30765028) (.lf 32919249 33566148)) (.spT (.lf 30737727 30737727) (.lf 32887133 33534032))) (.lf 43143630 43143630)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p14 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30710756 30710756) (.lf 32855048 33502132)) (.spT (.lf 30684113 30684113) (.lf 32839013 33486098))) (.lf 43085868 43085868)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_111_p15 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30657793 30657793) (.lf 32806944 33451806)) (.spT (.lf 30631793 30631793) (.lf 32774922 33419783))) (.lf 43029735 43029735)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_111 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 31604805 31604805) (.lf 33780089 34417006)) (.spT (.lf 31567369 31567369) (.lf 33730607 34367523))) (.lf 44061442 44061442)) (.spT (.spC (.spT (.lf 31530387 31530387) (.lf 33697699 34334903)) (.spT (.lf 31493851 31493851) (.lf 33664791 34301995))) (.lf 43978635 43978635))) (.spC (.spT (.spC (.spT (.lf 31457756 31457756) (.lf 33615581 34269437)) (.spT (.lf 31422097 31422097) (.lf 33582737 34236594))) (.lf 43898049 43898049)) (.spT (.spC (.spT (.lf 31386868 31386868) (.lf 33549990 34204044)) (.spT (.lf 31352064 31352064) (.lf 33517210 34171264))) (.lf 43819629 43819629)))) (.spC (.spC (.spT (.spC (.spT (.lf 31317680 31317680) (.lf 33484597 34138848)) (.spT (.lf 31283710 31283710) (.lf 33435524 34089774))) (.lf 43743321 43743321)) (.spT (.spC (.spT (.lf 31250150 31250150) (.lf 33409664 34052479)) (.spT (.lf 31216994 31216994) (.lf 33377069 34019884))) (.lf 43669075 43669075))) (.spC (.spT (.spC (.spT (.lf 31184238 31184238) (.lf 33344474 33987544)) (.spT (.lf 31151876 31151876) (.lf 33311943 33955013))) (.lf 43596839 43596839)) (.spT (.spC (.spT (.lf 31119904 31119904) (.lf 33279412 33925121)) (.spT (.lf 31088317 31088317) (.lf 33246944 33892653))) (.lf 43526566 43526566))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 31057111 31057111) (.lf 33214596 33860483)) (.spT (.lf 31026282 31026282) (.lf 33182192 33828078))) (.lf 43458209 43458209)) (.spT (.spC (.spT (.lf 30995823 30995823) (.lf 33149787 33795861)) (.spT (.lf 30965733 30965733) (.lf 33117430 33763504))) (.lf 43391722 43391722))) (.spC (.spT (.spC (.spT (.lf 30936005 30936005) (.lf 33085144 33731467)) (.spT (.lf 30906636 30906636) (.lf 33052850 33699173))) (.lf 43327063 43327063)) (.spT (.spC (.spT (.lf 30877621 30877621) (.lf 33020580 33683212)) (.spT (.lf 30848957 30848957) (.lf 32988333 33650965))) (.lf 43264188 43264188)))) (.spC (.spC (.spT (.spC (.spT (.lf 30820640 30820640) (.lf 32967495 33630289)) (.spT (.lf 30792665 30792665) (.lf 32935331 33598126))) (.lf 43203057 43203057)) (.spT (.spC (.spT (.lf 30765028 30765028) (.lf 32919249 33566148)) (.spT (.lf 30737727 30737727) (.lf 32887133 33534032))) (.lf 43143630 43143630))) (.spC (.spT (.spC (.spT (.lf 30710756 30710756) (.lf 32855048 33502132)) (.spT (.lf 30684113 30684113) (.lf 32839013 33486098))) (.lf 43085868 43085868)) (.spT (.spC (.spT (.lf 30657793 30657793) (.lf 32806944 33451806)) (.spT (.lf 30631793 30631793) (.lf 32774922 33419783))) (.lf 43029735 43029735)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B0b_sub_111_p0 c4_B0b_sub_111_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B0b_sub_111_p2 c4_B0b_sub_111_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B0b_sub_111_p4 c4_B0b_sub_111_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B0b_sub_111_p6 c4_B0b_sub_111_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B0b_sub_111_p8 c4_B0b_sub_111_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B0b_sub_111_p10 c4_B0b_sub_111_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B0b_sub_111_p12 c4_B0b_sub_111_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B0b_sub_111_p14 c4_B0b_sub_111_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35312258 35312258) (.lf 37601786 38250436)) (.spT (.lf 35226876 35226876) (.lf 37510074 38158724))) (.lf 48358127 48358127)) (.spT (.spC (.spT (.lf 35142689 35142689) (.lf 37436866 38085985)) (.spT (.lf 35059674 35059674) (.lf 37345556 37994675))) (.lf 48157181 48157181))) (.spC (.spT (.spC (.spT (.lf 34977811 34977811) (.lf 37254565 37885969)) (.spT (.lf 34897079 34897079) (.lf 37181838 37813242))) (.lf 47962057 47962057)) (.spT (.spC (.spT (.lf 34817460 34817460) (.lf 37086182 37718069)) (.spT (.lf 34738932 34738932) (.lf 37013818 37645706))) (.lf 47772550 47772550)))) (.spC (.spC (.spT (.spC (.spT (.lf 34661478 34661478) (.lf 36923925 37556353)) (.spT (.lf 34585079 34585079) (.lf 36851878 37484307))) (.lf 47588465 47588465)) (.spT (.spC (.spT (.lf 34509716 34509716) (.lf 36779972 37412880)) (.spT (.lf 34435373 34435373) (.lf 36690265 37323173))) (.lf 47409619 47409619))) (.spC (.spT (.spC (.spT (.lf 34362032 34362032) (.lf 36618708 37252094)) (.spT (.lf 34289675 34289675) (.lf 36547222 37180608))) (.lf 47235832 47235832)) (.spT (.spC (.spT (.lf 34218288 34218288) (.lf 36470935 37104797)) (.spT (.lf 34147853 34147853) (.lf 36399807 37033669))) (.lf 47066937 47066937))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34078354 34078354) (.lf 36329693 36966422)) (.spT (.lf 34009777 34009777) (.lf 36258806 36895535))) (.lf 46902771 46902771)) (.spT (.spC (.spT (.lf 33942106 33942106) (.lf 36188057 36825170)) (.spT (.lf 33875327 33875327) (.lf 36117446 36754559))) (.lf 46743180 46743180))) (.spC (.spT (.spC (.spT (.lf 33809425 33809425) (.lf 36047015 36684463)) (.spT (.lf 33744386 33744386) (.lf 35994238 36631685))) (.lf 46588016 46588016)) (.spT (.spC (.spT (.lf 33680196 33680196) (.lf 35901496 36556810)) (.spT (.lf 33616842 33616842) (.lf 35848957 36486759))) (.lf 46437139 46437139)))) (.spC (.spC (.spT (.spC (.spT (.lf 33554311 33554311) (.lf 35784200 36422440)) (.spT (.lf 33492589 33492589) (.lf 35714309 36352549))) (.lf 46290412 46290412)) (.spT (.spC (.spT (.lf 33431665 33431665) (.lf 35662069 36300641)) (.spT (.lf 33371525 33371525) (.lf 35592417 36213576))) (.lf 46147706 46147706))) (.spC (.spT (.spC (.spT (.lf 33312158 33312158) (.lf 35535489 36169520)) (.spT (.lf 33253551 33253551) (.lf 35483460 36117492))) (.lf 46008898 46008898)) (.spT (.spC (.spT (.lf 33195694 33195694) (.lf 35414266 36051120)) (.spT (.lf 33138574 33138574) (.lf 35362415 35999269))) (.lf 45873868 45873868)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33082181 33082181) (.lf 35305613 35943041)) (.spT (.lf 33026504 33026504) (.lf 35236757 35874186))) (.lf 45742502 45742502)) (.spT (.spC (.spT (.lf 32971531 32971531) (.lf 35185166 35822940)) (.spT (.lf 32917253 32917253) (.lf 35133676 35771450))) (.lf 45614690 45614690))) (.spC (.spT (.spC (.spT (.lf 32863659 32863659) (.lf 35082235 35720296)) (.spT (.lf 32810739 32810739) (.lf 35013782 35651843))) (.lf 45490329 45490329)) (.spT (.spC (.spT (.lf 32758484 32758484) (.lf 34962542 35600946)) (.spT (.lf 32706883 32706883) (.lf 34911352 35549757))) (.lf 45369316 45369316)))) (.spC (.spC (.spT (.spC (.spT (.lf 32655927 32655927) (.lf 34860259 35498777)) (.spT (.lf 32605607 32605607) (.lf 34809219 35447737))) (.lf 45251554 45251554)) (.spT (.spC (.spT (.lf 32555914 32555914) (.lf 34753416 35392219)) (.spT (.lf 32506838 32506838) (.lf 34702558 35341360))) (.lf 45136951 45136951))) (.spC (.spT (.spC (.spT (.lf 32458372 32458372) (.lf 34651831 35290974)) (.spT (.lf 32410506 32410506) (.lf 34601121 35240264))) (.lf 45025418 45025418)) (.spT (.spC (.spT (.lf 32363232 32363232) (.lf 34550452 35189878)) (.spT (.lf 32316541 32316541) (.lf 34499866 35139292))) (.lf 44916867 44916867))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32270426 32270426) (.lf 34449826 35089401)) (.spT (.lf 32224879 32224879) (.lf 34416183 35055758))) (.lf 44811217 44811217)) (.spT (.spC (.spT (.lf 32179892 32179892) (.lf 34360927 34995909)) (.spT (.lf 32135457 32135457) (.lf 34327404 34962386))) (.lf 44708387 44708387))) (.spC (.spT (.spC (.spT (.lf 32091566 32091566) (.lf 34277185 34912403)) (.spT (.lf 32048213 32048213) (.lf 34227023 34862241))) (.lf 44608301 44608301)) (.spT (.spC (.spT (.lf 32005390 32005390) (.lf 34176910 34812479)) (.spT (.lf 31963089 31963089) (.lf 34143567 34779136))) (.lf 44510884 44510884)))) (.spC (.spC (.spT (.spC (.spT (.lf 31921305 31921305) (.lf 34110336 34746044)) (.spT (.lf 31880029 31880029) (.lf 34060418 34696126))) (.lf 44416066 44416066)) (.spT (.spC (.spT (.lf 31839256 31839256) (.lf 34027180 34663179)) (.spT (.lf 31798979 31798979) (.lf 33977384 34613383))) (.lf 44323778 44323778))) (.spC (.spT (.spC (.spT (.lf 31759191 31759191) (.lf 33927613 34563901)) (.spT (.lf 31719886 31719886) (.lf 33894496 34530785))) (.lf 44233953 44233953)) (.spT (.spC (.spT (.lf 31681057 31681057) (.lf 33861412 34497933)) (.spT (.lf 31642699 31642699) (.lf 33811835 34448355))) (.lf 44146529 44146529)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 31604805 31604805) (.lf 33780089 34417006)) (.spT (.lf 31567369 31567369) (.lf 33730607 34367523))) (.lf 44061442 44061442)) (.spT (.spC (.spT (.lf 31530387 31530387) (.lf 33697699 34334903)) (.spT (.lf 31493851 31493851) (.lf 33664791 34301995))) (.lf 43978635 43978635))) (.spC (.spT (.spC (.spT (.lf 31457756 31457756) (.lf 33615581 34269437)) (.spT (.lf 31422097 31422097) (.lf 33582737 34236594))) (.lf 43898049 43898049)) (.spT (.spC (.spT (.lf 31386868 31386868) (.lf 33549990 34204044)) (.spT (.lf 31352064 31352064) (.lf 33517210 34171264))) (.lf 43819629 43819629)))) (.spC (.spC (.spT (.spC (.spT (.lf 31317680 31317680) (.lf 33484597 34138848)) (.spT (.lf 31283710 31283710) (.lf 33435524 34089774))) (.lf 43743321 43743321)) (.spT (.spC (.spT (.lf 31250150 31250150) (.lf 33409664 34052479)) (.spT (.lf 31216994 31216994) (.lf 33377069 34019884))) (.lf 43669075 43669075))) (.spC (.spT (.spC (.spT (.lf 31184238 31184238) (.lf 33344474 33987544)) (.spT (.lf 31151876 31151876) (.lf 33311943 33955013))) (.lf 43596839 43596839)) (.spT (.spC (.spT (.lf 31119904 31119904) (.lf 33279412 33925121)) (.spT (.lf 31088317 31088317) (.lf 33246944 33892653))) (.lf 43526566 43526566))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 31057111 31057111) (.lf 33214596 33860483)) (.spT (.lf 31026282 31026282) (.lf 33182192 33828078))) (.lf 43458209 43458209)) (.spT (.spC (.spT (.lf 30995823 30995823) (.lf 33149787 33795861)) (.spT (.lf 30965733 30965733) (.lf 33117430 33763504))) (.lf 43391722 43391722))) (.spC (.spT (.spC (.spT (.lf 30936005 30936005) (.lf 33085144 33731467)) (.spT (.lf 30906636 30906636) (.lf 33052850 33699173))) (.lf 43327063 43327063)) (.spT (.spC (.spT (.lf 30877621 30877621) (.lf 33020580 33683212)) (.spT (.lf 30848957 30848957) (.lf 32988333 33650965))) (.lf 43264188 43264188)))) (.spC (.spC (.spT (.spC (.spT (.lf 30820640 30820640) (.lf 32967495 33630289)) (.spT (.lf 30792665 30792665) (.lf 32935331 33598126))) (.lf 43203057 43203057)) (.spT (.spC (.spT (.lf 30765028 30765028) (.lf 32919249 33566148)) (.spT (.lf 30737727 30737727) (.lf 32887133 33534032))) (.lf 43143630 43143630))) (.spC (.spT (.spC (.spT (.lf 30710756 30710756) (.lf 32855048 33502132)) (.spT (.lf 30684113 30684113) (.lf 32839013 33486098))) (.lf 43085868 43085868)) (.spT (.spC (.spT (.lf 30657793 30657793) (.lf 32806944 33451806)) (.spT (.lf 30631793 30631793) (.lf 32774922 33419783))) (.lf 43029735 43029735)))))) = true) :=
  ⟨c4_B0b_sub_109, c4_B0b_sub_110, c4_B0b_sub_111⟩
