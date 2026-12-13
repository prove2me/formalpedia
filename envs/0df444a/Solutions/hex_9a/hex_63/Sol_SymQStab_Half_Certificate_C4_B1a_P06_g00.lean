-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P06_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:28:38.109343+00:00
-- url     : https://prove2.me/submissions/ec88cd7a-724d-41ee-8449-ac7ed88538b5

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

private theorem c4_B1a_sub_105_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14349268 14349268) (.lf 15184252 15967310)) (.spT (.lf 14333855 14333855) (.lf 15162074 15952525))) (.lf 20612956 20612956)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_105_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14318495 14318495) (.lf 15149334 15937808)) (.spT (.lf 14303189 14303189) (.lf 15134511 15922984))) (.lf 20582582 20582582)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_105_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25630078 25630078) (.lf 27359676 28814318)) (.spT (.lf 25599980 25599980) (.lf 27332944 28787586))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_105_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14287936 14287936) (.lf 15123449 15910305)) (.spT (.lf 14272736 14272736) (.lf 15108723 15888217))) (.lf 20552449 20552449)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_105_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14257588 14257588) (.lf 15093997 15878597)) (.spT (.lf 14242492 14242492) (.lf 15079285 15849174))) (.lf 20522555 20522555)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_105_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25570145 25570145) (.lf 27311849 28751847)) (.spT (.lf 25540572 25540572) (.lf 27285256 28725253))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_105_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14227448 14227448) (.lf 15064563 15842764)) (.spT (.lf 14212456 14212456) (.lf 15049880 15828081))) (.lf 20492896 20492896)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_105_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14197515 14197515) (.lf 15035197 15805057)) (.spT (.lf 14182626 14182626) (.lf 15020536 15790396))) (.lf 20463472 20463472)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_105_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25511257 25511257) (.lf 27245300 28684703)) (.spT (.lf 25482198 25482198) (.lf 27218771 28658174))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_105_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14167787 14167787) (.lf 15005871 15783899)) (.spT (.lf 14152999 14152999) (.lf 14991231 15761940))) (.lf 20434279 20434279)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_105_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14138262 14138262) (.lf 14976591 15740246)) (.spT (.lf 14123575 14123575) (.lf 14969286 15732940))) (.lf 20405315 20405315)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_105_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25453392 25453392) (.lf 27186624 28630900)) (.spT (.lf 25424838 25424838) (.lf 27160074 28591076))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_105 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14349268 14349268) (.lf 15184252 15967310)) (.spT (.lf 14333855 14333855) (.lf 15162074 15952525))) (.lf 20612956 20612956)) (.spT (.spC (.spT (.lf 14318495 14318495) (.lf 15149334 15937808)) (.spT (.lf 14303189 14303189) (.lf 15134511 15922984))) (.lf 20582582 20582582))) (.spC (.spT (.lf 25630078 25630078) (.lf 27359676 28814318)) (.spT (.lf 25599980 25599980) (.lf 27332944 28787586)))) (.spT (.spC (.spT (.spC (.spT (.lf 14287936 14287936) (.lf 15123449 15910305)) (.spT (.lf 14272736 14272736) (.lf 15108723 15888217))) (.lf 20552449 20552449)) (.spT (.spC (.spT (.lf 14257588 14257588) (.lf 15093997 15878597)) (.spT (.lf 14242492 14242492) (.lf 15079285 15849174))) (.lf 20522555 20522555))) (.spC (.spT (.lf 25570145 25570145) (.lf 27311849 28751847)) (.spT (.lf 25540572 25540572) (.lf 27285256 28725253))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14227448 14227448) (.lf 15064563 15842764)) (.spT (.lf 14212456 14212456) (.lf 15049880 15828081))) (.lf 20492896 20492896)) (.spT (.spC (.spT (.lf 14197515 14197515) (.lf 15035197 15805057)) (.spT (.lf 14182626 14182626) (.lf 15020536 15790396))) (.lf 20463472 20463472))) (.spC (.spT (.lf 25511257 25511257) (.lf 27245300 28684703)) (.spT (.lf 25482198 25482198) (.lf 27218771 28658174)))) (.spT (.spC (.spT (.spC (.spT (.lf 14167787 14167787) (.lf 15005871 15783899)) (.spT (.lf 14152999 14152999) (.lf 14991231 15761940))) (.lf 20434279 20434279)) (.spT (.spC (.spT (.lf 14138262 14138262) (.lf 14976591 15740246)) (.spT (.lf 14123575 14123575) (.lf 14969286 15732940))) (.lf 20405315 20405315))) (.spC (.spT (.lf 25453392 25453392) (.lf 27186624 28630900)) (.spT (.lf 25424838 25424838) (.lf 27160074 28591076)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩) (by decide +kernel) c4_B1a_sub_105_p0 c4_B1a_sub_105_p1) c4_B1a_sub_105_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩) (by decide +kernel) c4_B1a_sub_105_p3 c4_B1a_sub_105_p4) c4_B1a_sub_105_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩) (by decide +kernel) c4_B1a_sub_105_p6 c4_B1a_sub_105_p7) c4_B1a_sub_105_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩) (by decide +kernel) c4_B1a_sub_105_p9 c4_B1a_sub_105_p10) c4_B1a_sub_105_p11)))

private theorem c4_B1a_sub_106_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14108937 14108937) (.lf 14954495 15722872)) (.spT (.lf 14094350 14094350) (.lf 14939905 15700988))) (.lf 20376579 20376579)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_106_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14079812 14079812) (.lf 14925316 15685386)) (.spT (.lf 14065323 14065323) (.lf 14910747 15670818))) (.lf 20348067 20348067)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_106_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25396532 25396532) (.lf 27133238 28552612)) (.spT (.lf 25368472 25368472) (.lf 27120003 28539376))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_106_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14050883 14050883) (.lf 14896200 15653420)) (.spT (.lf 14036493 14036493) (.lf 14881653 15638873))) (.lf 20319779 20319779)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_106_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14022150 14022150) (.lf 14874369 15623309)) (.spT (.lf 14007856 14007856) (.lf 14859843 15608783))) (.lf 20291712 20291712)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_106_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25340657 25340657) (.lf 27080295 28503881)) (.spT (.lf 25313083 25313083) (.lf 27067086 28477461))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_106_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13993610 13993610) (.lf 14845427 15595240)) (.spT (.lf 13979412 13979412) (.lf 14838175 15580735))) (.lf 20263863 20263863)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_106_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13965262 13965262) (.lf 14816404 15566466)) (.spT (.lf 13951159 13951159) (.lf 14809166 15551990))) (.lf 20236230 20236230)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_106_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25285749 25285749) (.lf 27040730 28450493)) (.spT (.lf 25258652 25258652) (.lf 27014375 28424138))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_106_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13937103 13937103) (.lf 14792820 15535178)) (.spT (.lf 13923094 13923094) (.lf 14778374 15527955))) (.lf 20208813 20208813)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_106_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13909132 13909132) (.lf 14763970 15505294)) (.spT (.lf 13895216 13895216) (.lf 14749538 15490862))) (.lf 20181608 20181608)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_106_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25231789 25231789) (.lf 26995277 28393742)) (.spT (.lf 25205160 25205160) (.lf 26968888 28367354))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_106 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14108937 14108937) (.lf 14954495 15722872)) (.spT (.lf 14094350 14094350) (.lf 14939905 15700988))) (.lf 20376579 20376579)) (.spT (.spC (.spT (.lf 14079812 14079812) (.lf 14925316 15685386)) (.spT (.lf 14065323 14065323) (.lf 14910747 15670818))) (.lf 20348067 20348067))) (.spC (.spT (.lf 25396532 25396532) (.lf 27133238 28552612)) (.spT (.lf 25368472 25368472) (.lf 27120003 28539376)))) (.spT (.spC (.spT (.spC (.spT (.lf 14050883 14050883) (.lf 14896200 15653420)) (.spT (.lf 14036493 14036493) (.lf 14881653 15638873))) (.lf 20319779 20319779)) (.spT (.spC (.spT (.lf 14022150 14022150) (.lf 14874369 15623309)) (.spT (.lf 14007856 14007856) (.lf 14859843 15608783))) (.lf 20291712 20291712))) (.spC (.spT (.lf 25340657 25340657) (.lf 27080295 28503881)) (.spT (.lf 25313083 25313083) (.lf 27067086 28477461))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13993610 13993610) (.lf 14845427 15595240)) (.spT (.lf 13979412 13979412) (.lf 14838175 15580735))) (.lf 20263863 20263863)) (.spT (.spC (.spT (.lf 13965262 13965262) (.lf 14816404 15566466)) (.spT (.lf 13951159 13951159) (.lf 14809166 15551990))) (.lf 20236230 20236230))) (.spC (.spT (.lf 25285749 25285749) (.lf 27040730 28450493)) (.spT (.lf 25258652 25258652) (.lf 27014375 28424138)))) (.spT (.spC (.spT (.spC (.spT (.lf 13937103 13937103) (.lf 14792820 15535178)) (.spT (.lf 13923094 13923094) (.lf 14778374 15527955))) (.lf 20208813 20208813)) (.spT (.spC (.spT (.lf 13909132 13909132) (.lf 14763970 15505294)) (.spT (.lf 13895216 13895216) (.lf 14749538 15490862))) (.lf 20181608 20181608))) (.spC (.spT (.lf 25231789 25231789) (.lf 26995277 28393742)) (.spT (.lf 25205160 25205160) (.lf 26968888 28367354)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩) (by decide +kernel) c4_B1a_sub_106_p0 c4_B1a_sub_106_p1) c4_B1a_sub_106_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩) (by decide +kernel) c4_B1a_sub_106_p3 c4_B1a_sub_106_p4) c4_B1a_sub_106_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩) (by decide +kernel) c4_B1a_sub_106_p6 c4_B1a_sub_106_p7) c4_B1a_sub_106_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩) (by decide +kernel) c4_B1a_sub_106_p9 c4_B1a_sub_106_p10) c4_B1a_sub_106_p11)))

private theorem c4_B1a_sub_107_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13881347 13881347) (.lf 14743218 15476914)) (.spT (.lf 13867523 13867523) (.lf 14728806 15462502))) (.lf 20154614 20154614)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_107_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13853746 13853746) (.lf 14714468 15448360)) (.spT (.lf 13840014 13840014) (.lf 14707273 15441165))) (.lf 20127828 20127828)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_107_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25178761 25178761) (.lf 26944221 28328832)) (.spT (.lf 25152591 25152591) (.lf 26917895 28302507))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_107_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13826328 13826328) (.lf 14685739 15422711)) (.spT (.lf 13812687 13812687) (.lf 14671370 15401156))) (.lf 20101249 20101249)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_107_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13799091 13799091) (.lf 14664248 15393052)) (.spT (.lf 13785540 13785540) (.lf 14649899 15371530))) (.lf 20074875 20074875)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_107_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25126647 25126647) (.lf 26891647 28280518)) (.spT (.lf 25100928 25100928) (.lf 26878510 28254244))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_107_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13772033 13772033) (.lf 14633231 15369970)) (.spT (.lf 13758571 13758571) (.lf 14618968 15341446))) (.lf 20048704 20048704)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_107_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13745153 13745153) (.lf 14611806 15334478)) (.spT (.lf 13731779 13731779) (.lf 14597564 15320237))) (.lf 20022735 20022735)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_107_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25075431 25075431) (.lf 26852203 28227318)) (.spT (.lf 25050154 25050154) (.lf 26825993 28201108))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_107_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13718449 13718449) (.lf 14583323 15305596)) (.spT (.lf 13705162 13705162) (.lf 14569102 15291375))) (.lf 19996964 19996964)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_107_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13691919 13691919) (.lf 14561978 15277270)) (.spT (.lf 13678719 13678719) (.lf 14547771 15263063))) (.lf 19971391 19971391)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_107_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25025095 25025095) (.lf 26799815 28161197)) (.spT (.lf 25000253 25000253) (.lf 26773669 28135051))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_107 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13881347 13881347) (.lf 14743218 15476914)) (.spT (.lf 13867523 13867523) (.lf 14728806 15462502))) (.lf 20154614 20154614)) (.spT (.spC (.spT (.lf 13853746 13853746) (.lf 14714468 15448360)) (.spT (.lf 13840014 13840014) (.lf 14707273 15441165))) (.lf 20127828 20127828))) (.spC (.spT (.lf 25178761 25178761) (.lf 26944221 28328832)) (.spT (.lf 25152591 25152591) (.lf 26917895 28302507)))) (.spT (.spC (.spT (.spC (.spT (.lf 13826328 13826328) (.lf 14685739 15422711)) (.spT (.lf 13812687 13812687) (.lf 14671370 15401156))) (.lf 20101249 20101249)) (.spT (.spC (.spT (.lf 13799091 13799091) (.lf 14664248 15393052)) (.spT (.lf 13785540 13785540) (.lf 14649899 15371530))) (.lf 20074875 20074875))) (.spC (.spT (.lf 25126647 25126647) (.lf 26891647 28280518)) (.spT (.lf 25100928 25100928) (.lf 26878510 28254244))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13772033 13772033) (.lf 14633231 15369970)) (.spT (.lf 13758571 13758571) (.lf 14618968 15341446))) (.lf 20048704 20048704)) (.spT (.spC (.spT (.lf 13745153 13745153) (.lf 14611806 15334478)) (.spT (.lf 13731779 13731779) (.lf 14597564 15320237))) (.lf 20022735 20022735))) (.spC (.spT (.lf 25075431 25075431) (.lf 26852203 28227318)) (.spT (.lf 25050154 25050154) (.lf 26825993 28201108)))) (.spT (.spC (.spT (.spC (.spT (.lf 13718449 13718449) (.lf 14583323 15305596)) (.spT (.lf 13705162 13705162) (.lf 14569102 15291375))) (.lf 19996964 19996964)) (.spT (.spC (.spT (.lf 13691919 13691919) (.lf 14561978 15277270)) (.spT (.lf 13678719 13678719) (.lf 14547771 15263063))) (.lf 19971391 19971391))) (.spC (.spT (.lf 25025095 25025095) (.lf 26799815 28161197)) (.spT (.lf 25000253 25000253) (.lf 26773669 28135051)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩) (by decide +kernel) c4_B1a_sub_107_p0 c4_B1a_sub_107_p1) c4_B1a_sub_107_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩) (by decide +kernel) c4_B1a_sub_107_p3 c4_B1a_sub_107_p4) c4_B1a_sub_107_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩) (by decide +kernel) c4_B1a_sub_107_p6 c4_B1a_sub_107_p7) c4_B1a_sub_107_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩) (by decide +kernel) c4_B1a_sub_107_p9 c4_B1a_sub_107_p10) c4_B1a_sub_107_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14349268 14349268) (.lf 15184252 15967310)) (.spT (.lf 14333855 14333855) (.lf 15162074 15952525))) (.lf 20612956 20612956)) (.spT (.spC (.spT (.lf 14318495 14318495) (.lf 15149334 15937808)) (.spT (.lf 14303189 14303189) (.lf 15134511 15922984))) (.lf 20582582 20582582))) (.spC (.spT (.lf 25630078 25630078) (.lf 27359676 28814318)) (.spT (.lf 25599980 25599980) (.lf 27332944 28787586)))) (.spT (.spC (.spT (.spC (.spT (.lf 14287936 14287936) (.lf 15123449 15910305)) (.spT (.lf 14272736 14272736) (.lf 15108723 15888217))) (.lf 20552449 20552449)) (.spT (.spC (.spT (.lf 14257588 14257588) (.lf 15093997 15878597)) (.spT (.lf 14242492 14242492) (.lf 15079285 15849174))) (.lf 20522555 20522555))) (.spC (.spT (.lf 25570145 25570145) (.lf 27311849 28751847)) (.spT (.lf 25540572 25540572) (.lf 27285256 28725253))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14227448 14227448) (.lf 15064563 15842764)) (.spT (.lf 14212456 14212456) (.lf 15049880 15828081))) (.lf 20492896 20492896)) (.spT (.spC (.spT (.lf 14197515 14197515) (.lf 15035197 15805057)) (.spT (.lf 14182626 14182626) (.lf 15020536 15790396))) (.lf 20463472 20463472))) (.spC (.spT (.lf 25511257 25511257) (.lf 27245300 28684703)) (.spT (.lf 25482198 25482198) (.lf 27218771 28658174)))) (.spT (.spC (.spT (.spC (.spT (.lf 14167787 14167787) (.lf 15005871 15783899)) (.spT (.lf 14152999 14152999) (.lf 14991231 15761940))) (.lf 20434279 20434279)) (.spT (.spC (.spT (.lf 14138262 14138262) (.lf 14976591 15740246)) (.spT (.lf 14123575 14123575) (.lf 14969286 15732940))) (.lf 20405315 20405315))) (.spC (.spT (.lf 25453392 25453392) (.lf 27186624 28630900)) (.spT (.lf 25424838 25424838) (.lf 27160074 28591076)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14108937 14108937) (.lf 14954495 15722872)) (.spT (.lf 14094350 14094350) (.lf 14939905 15700988))) (.lf 20376579 20376579)) (.spT (.spC (.spT (.lf 14079812 14079812) (.lf 14925316 15685386)) (.spT (.lf 14065323 14065323) (.lf 14910747 15670818))) (.lf 20348067 20348067))) (.spC (.spT (.lf 25396532 25396532) (.lf 27133238 28552612)) (.spT (.lf 25368472 25368472) (.lf 27120003 28539376)))) (.spT (.spC (.spT (.spC (.spT (.lf 14050883 14050883) (.lf 14896200 15653420)) (.spT (.lf 14036493 14036493) (.lf 14881653 15638873))) (.lf 20319779 20319779)) (.spT (.spC (.spT (.lf 14022150 14022150) (.lf 14874369 15623309)) (.spT (.lf 14007856 14007856) (.lf 14859843 15608783))) (.lf 20291712 20291712))) (.spC (.spT (.lf 25340657 25340657) (.lf 27080295 28503881)) (.spT (.lf 25313083 25313083) (.lf 27067086 28477461))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13993610 13993610) (.lf 14845427 15595240)) (.spT (.lf 13979412 13979412) (.lf 14838175 15580735))) (.lf 20263863 20263863)) (.spT (.spC (.spT (.lf 13965262 13965262) (.lf 14816404 15566466)) (.spT (.lf 13951159 13951159) (.lf 14809166 15551990))) (.lf 20236230 20236230))) (.spC (.spT (.lf 25285749 25285749) (.lf 27040730 28450493)) (.spT (.lf 25258652 25258652) (.lf 27014375 28424138)))) (.spT (.spC (.spT (.spC (.spT (.lf 13937103 13937103) (.lf 14792820 15535178)) (.spT (.lf 13923094 13923094) (.lf 14778374 15527955))) (.lf 20208813 20208813)) (.spT (.spC (.spT (.lf 13909132 13909132) (.lf 14763970 15505294)) (.spT (.lf 13895216 13895216) (.lf 14749538 15490862))) (.lf 20181608 20181608))) (.spC (.spT (.lf 25231789 25231789) (.lf 26995277 28393742)) (.spT (.lf 25205160 25205160) (.lf 26968888 28367354)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13881347 13881347) (.lf 14743218 15476914)) (.spT (.lf 13867523 13867523) (.lf 14728806 15462502))) (.lf 20154614 20154614)) (.spT (.spC (.spT (.lf 13853746 13853746) (.lf 14714468 15448360)) (.spT (.lf 13840014 13840014) (.lf 14707273 15441165))) (.lf 20127828 20127828))) (.spC (.spT (.lf 25178761 25178761) (.lf 26944221 28328832)) (.spT (.lf 25152591 25152591) (.lf 26917895 28302507)))) (.spT (.spC (.spT (.spC (.spT (.lf 13826328 13826328) (.lf 14685739 15422711)) (.spT (.lf 13812687 13812687) (.lf 14671370 15401156))) (.lf 20101249 20101249)) (.spT (.spC (.spT (.lf 13799091 13799091) (.lf 14664248 15393052)) (.spT (.lf 13785540 13785540) (.lf 14649899 15371530))) (.lf 20074875 20074875))) (.spC (.spT (.lf 25126647 25126647) (.lf 26891647 28280518)) (.spT (.lf 25100928 25100928) (.lf 26878510 28254244))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13772033 13772033) (.lf 14633231 15369970)) (.spT (.lf 13758571 13758571) (.lf 14618968 15341446))) (.lf 20048704 20048704)) (.spT (.spC (.spT (.lf 13745153 13745153) (.lf 14611806 15334478)) (.spT (.lf 13731779 13731779) (.lf 14597564 15320237))) (.lf 20022735 20022735))) (.spC (.spT (.lf 25075431 25075431) (.lf 26852203 28227318)) (.spT (.lf 25050154 25050154) (.lf 26825993 28201108)))) (.spT (.spC (.spT (.spC (.spT (.lf 13718449 13718449) (.lf 14583323 15305596)) (.spT (.lf 13705162 13705162) (.lf 14569102 15291375))) (.lf 19996964 19996964)) (.spT (.spC (.spT (.lf 13691919 13691919) (.lf 14561978 15277270)) (.spT (.lf 13678719 13678719) (.lf 14547771 15263063))) (.lf 19971391 19971391))) (.spC (.spT (.lf 25025095 25025095) (.lf 26799815 28161197)) (.spT (.lf 25000253 25000253) (.lf 26773669 28135051)))))) = true) :=
  ⟨c4_B1a_sub_105, c4_B1a_sub_106, c4_B1a_sub_107⟩
