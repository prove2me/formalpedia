-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P01_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:53.043551+00:00
-- url     : https://prove2.me/submissions/e966e957-3552-4a82-beb9-f0ac38c847ca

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

private theorem c4_B11_sub_60_p0 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12850973 19401693) (.lf 14953859 22556023)) (.spT (.lf 12838460 19361083) (.lf 14939298 22512341))) (.lf 19085027 28789176)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p1 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12825898 19326913) (.lf 14924681 22475088)) (.spT (.lf 12800920 19274914) (.lf 14895616 22416958))) (.lf 19047787 28696078)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p2 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12788444 19234789) (.lf 14881098 22373771)) (.spT (.lf 12775967 19194297) (.lf 14866580 22330217))) (.lf 19029222 28603216)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p3 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12757265 19152489) (.lf 14844817 22283818)) (.spT (.lf 12744812 19112076) (.lf 14830327 22240349))) (.lf 18992092 28501108)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p4 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12726073 19072090) (.lf 14808522 22195762)) (.spT (.lf 12713645 19024525) (.lf 14794060 22145147))) (.lf 18954908 28408110)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p5 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12695022 18988033) (.lf 14772389 22104084)) (.spT (.lf 12688814 18953438) (.lf 14765165 22067965))) (.lf 18936397 28324813)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p6 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12664055 18908225) (.lf 14736355 22016675)) (.spT (.lf 12651664 18868010) (.lf 14721936 21973418))) (.lf 18899448 28232476)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p7 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12643852 18828072) (.lf 14712846 21931563)) (.spT (.lf 12619229 18791138) (.lf 14684194 21888585))) (.lf 18871790 28140283)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p8 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12607271 18757840) (.lf 14670279 21852352)) (.spT (.lf 12594983 18710812) (.lf 14655980 21802307))) (.lf 18835530 28049143)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p9 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12576542 18668253) (.lf 14634522 21755222)) (.spT (.lf 12564272 18635570) (.lf 14620244 21719528))) (.lf 18807952 27957217)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p10 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12552026 18599840) (.lf 14605994 21680792)) (.spT (.lf 12539769 18560058) (.lf 14591731 21638001))) (.lf 18789621 27883874)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p11 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12537617 18528295) (.lf 14589227 21605710)) (.spT (.lf 12513272 18491777) (.lf 14560898 21563217))) (.lf 18752958 27792217)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p12 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12492124 18443792) (.lf 14536290 21510040)) (.spT (.lf 12479841 18418220) (.lf 14521997 21481454))) (.lf 18734519 27700184)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p13 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12366554 18277405) (.lf 14522192 21454135)) (.spT (.lf 12455490 18339817) (.lf 14493661 21397073))) (.lf 18697964 27617935)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p14 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12330194 18196324) (.lf 14479494 21363713)) (.spT (.lf 12318058 18156687) (.lf 14465242 21320959))) (.lf 18679687 27535740)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_60_p15 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12306090 18117305) (.lf 14451189 21278503)) (.spT (.lf 12287913 18086398) (.lf 14429843 21242926))) (.lf 18652351 27462843)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_60 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12850973 19401693) (.lf 14953859 22556023)) (.spT (.lf 12838460 19361083) (.lf 14939298 22512341))) (.lf 19085027 28789176)) (.spT (.spC (.spT (.lf 12825898 19326913) (.lf 14924681 22475088)) (.spT (.lf 12800920 19274914) (.lf 14895616 22416958))) (.lf 19047787 28696078))) (.spC (.spT (.spC (.spT (.lf 12788444 19234789) (.lf 14881098 22373771)) (.spT (.lf 12775967 19194297) (.lf 14866580 22330217))) (.lf 19029222 28603216)) (.spT (.spC (.spT (.lf 12757265 19152489) (.lf 14844817 22283818)) (.spT (.lf 12744812 19112076) (.lf 14830327 22240349))) (.lf 18992092 28501108)))) (.spC (.spC (.spT (.spC (.spT (.lf 12726073 19072090) (.lf 14808522 22195762)) (.spT (.lf 12713645 19024525) (.lf 14794060 22145147))) (.lf 18954908 28408110)) (.spT (.spC (.spT (.lf 12695022 18988033) (.lf 14772389 22104084)) (.spT (.lf 12688814 18953438) (.lf 14765165 22067965))) (.lf 18936397 28324813))) (.spC (.spT (.spC (.spT (.lf 12664055 18908225) (.lf 14736355 22016675)) (.spT (.lf 12651664 18868010) (.lf 14721936 21973418))) (.lf 18899448 28232476)) (.spT (.spC (.spT (.lf 12643852 18828072) (.lf 14712846 21931563)) (.spT (.lf 12619229 18791138) (.lf 14684194 21888585))) (.lf 18871790 28140283))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12607271 18757840) (.lf 14670279 21852352)) (.spT (.lf 12594983 18710812) (.lf 14655980 21802307))) (.lf 18835530 28049143)) (.spT (.spC (.spT (.lf 12576542 18668253) (.lf 14634522 21755222)) (.spT (.lf 12564272 18635570) (.lf 14620244 21719528))) (.lf 18807952 27957217))) (.spC (.spT (.spC (.spT (.lf 12552026 18599840) (.lf 14605994 21680792)) (.spT (.lf 12539769 18560058) (.lf 14591731 21638001))) (.lf 18789621 27883874)) (.spT (.spC (.spT (.lf 12537617 18528295) (.lf 14589227 21605710)) (.spT (.lf 12513272 18491777) (.lf 14560898 21563217))) (.lf 18752958 27792217)))) (.spC (.spC (.spT (.spC (.spT (.lf 12492124 18443792) (.lf 14536290 21510040)) (.spT (.lf 12479841 18418220) (.lf 14521997 21481454))) (.lf 18734519 27700184)) (.spT (.spC (.spT (.lf 12366554 18277405) (.lf 14522192 21454135)) (.spT (.lf 12455490 18339817) (.lf 14493661 21397073))) (.lf 18697964 27617935))) (.spC (.spT (.spC (.spT (.lf 12330194 18196324) (.lf 14479494 21363713)) (.spT (.lf 12318058 18156687) (.lf 14465242 21320959))) (.lf 18679687 27535740)) (.spT (.spC (.spT (.lf 12306090 18117305) (.lf 14451189 21278503)) (.spT (.lf 12287913 18086398) (.lf 14429843 21242926))) (.lf 18652351 27462843)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B11_sub_60_p0 c4_B11_sub_60_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B11_sub_60_p2 c4_B11_sub_60_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B11_sub_60_p4 c4_B11_sub_60_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B11_sub_60_p6 c4_B11_sub_60_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B11_sub_60_p8 c4_B11_sub_60_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B11_sub_60_p10 c4_B11_sub_60_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B11_sub_60_p12 c4_B11_sub_60_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B11_sub_60_p14 c4_B11_sub_60_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12850973 19401693) (.lf 14953859 22556023)) (.spT (.lf 12838460 19361083) (.lf 14939298 22512341))) (.lf 19085027 28789176)) (.spT (.spC (.spT (.lf 12825898 19326913) (.lf 14924681 22475088)) (.spT (.lf 12800920 19274914) (.lf 14895616 22416958))) (.lf 19047787 28696078))) (.spC (.spT (.spC (.spT (.lf 12788444 19234789) (.lf 14881098 22373771)) (.spT (.lf 12775967 19194297) (.lf 14866580 22330217))) (.lf 19029222 28603216)) (.spT (.spC (.spT (.lf 12757265 19152489) (.lf 14844817 22283818)) (.spT (.lf 12744812 19112076) (.lf 14830327 22240349))) (.lf 18992092 28501108)))) (.spC (.spC (.spT (.spC (.spT (.lf 12726073 19072090) (.lf 14808522 22195762)) (.spT (.lf 12713645 19024525) (.lf 14794060 22145147))) (.lf 18954908 28408110)) (.spT (.spC (.spT (.lf 12695022 18988033) (.lf 14772389 22104084)) (.spT (.lf 12688814 18953438) (.lf 14765165 22067965))) (.lf 18936397 28324813))) (.spC (.spT (.spC (.spT (.lf 12664055 18908225) (.lf 14736355 22016675)) (.spT (.lf 12651664 18868010) (.lf 14721936 21973418))) (.lf 18899448 28232476)) (.spT (.spC (.spT (.lf 12643852 18828072) (.lf 14712846 21931563)) (.spT (.lf 12619229 18791138) (.lf 14684194 21888585))) (.lf 18871790 28140283))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12607271 18757840) (.lf 14670279 21852352)) (.spT (.lf 12594983 18710812) (.lf 14655980 21802307))) (.lf 18835530 28049143)) (.spT (.spC (.spT (.lf 12576542 18668253) (.lf 14634522 21755222)) (.spT (.lf 12564272 18635570) (.lf 14620244 21719528))) (.lf 18807952 27957217))) (.spC (.spT (.spC (.spT (.lf 12552026 18599840) (.lf 14605994 21680792)) (.spT (.lf 12539769 18560058) (.lf 14591731 21638001))) (.lf 18789621 27883874)) (.spT (.spC (.spT (.lf 12537617 18528295) (.lf 14589227 21605710)) (.spT (.lf 12513272 18491777) (.lf 14560898 21563217))) (.lf 18752958 27792217)))) (.spC (.spC (.spT (.spC (.spT (.lf 12492124 18443792) (.lf 14536290 21510040)) (.spT (.lf 12479841 18418220) (.lf 14521997 21481454))) (.lf 18734519 27700184)) (.spT (.spC (.spT (.lf 12366554 18277405) (.lf 14522192 21454135)) (.spT (.lf 12455490 18339817) (.lf 14493661 21397073))) (.lf 18697964 27617935))) (.spC (.spT (.spC (.spT (.lf 12330194 18196324) (.lf 14479494 21363713)) (.spT (.lf 12318058 18156687) (.lf 14465242 21320959))) (.lf 18679687 27535740)) (.spT (.spC (.spT (.lf 12306090 18117305) (.lf 14451189 21278503)) (.spT (.lf 12287913 18086398) (.lf 14429843 21242926))) (.lf 18652351 27462843)))))) = true) :=
  c4_B11_sub_60
