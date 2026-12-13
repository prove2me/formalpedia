-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:51.05823+00:00
-- url     : https://prove2.me/submissions/e900f525-0e63-4db0-9056-be88400d8e33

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_80_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10348008 10348008) (.lf 10963446 12162794)) (.spT (.lf 10334468 10334468) (.lf 10952719 12146703))) (.lf 16796646 16796646)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_80_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10320985 10320985) (.lf 10942033 12135361)) (.spT (.lf 10307557 10307557) (.lf 10931327 12119301))) (.lf 16768183 16768183)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_80_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21960978 21960978) (.lf 23100846 25668021)) (.spT (.lf 21931319 21931319) (.lf 23078309 25634215))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_80_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10294184 10294184) (.lf 10915348 12104491)) (.spT (.lf 10280866 10280866) (.lf 10904657 12093800))) (.lf 16739990 16739990)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_80_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10267603 10267603) (.lf 10894008 12072988)) (.spT (.lf 10254394 10254394) (.lf 10878003 12056983))) (.lf 16712064 16712064)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_80_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21901968 21901968) (.lf 23044530 25592562)) (.spT (.lf 21872922 21872922) (.lf 23022048 25558838))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_80_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10241239 10241239) (.lf 10872803 12045063)) (.spT (.lf 10228138 10228138) (.lf 10856829 12029090))) (.lf 16684402 16684402)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_80_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10215090 10215090) (.lf 10846212 12017809)) (.spT (.lf 10202095 10202095) (.lf 10830269 11996552))) (.lf 16657000 16657000)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_80_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21844178 21844178) (.lf 22999587 25525952)) (.spT (.lf 21815732 21815732) (.lf 22977170 25492327))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_80_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10189153 10189153) (.lf 10820152 11988517)) (.spT (.lf 10176263 10176263) (.lf 10814845 11977904))) (.lf 16629857 16629857)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_80_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10163425 10163425) (.lf 10800367 11960328)) (.spT (.lf 10150639 10150639) (.lf 10784553 11944515))) (.lf 16602968 16602968)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_80_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21787581 21787581) (.lf 22947000 25465217)) (.spT (.lf 21759721 21759721) (.lf 22935789 25442797))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_80 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10348008 10348008) (.lf 10963446 12162794)) (.spT (.lf 10334468 10334468) (.lf 10952719 12146703))) (.lf 16796646 16796646)) (.spT (.spC (.spT (.lf 10320985 10320985) (.lf 10942033 12135361)) (.spT (.lf 10307557 10307557) (.lf 10931327 12119301))) (.lf 16768183 16768183))) (.spC (.spT (.lf 21960978 21960978) (.lf 23100846 25668021)) (.spT (.lf 21931319 21931319) (.lf 23078309 25634215)))) (.spT (.spC (.spT (.spC (.spT (.lf 10294184 10294184) (.lf 10915348 12104491)) (.spT (.lf 10280866 10280866) (.lf 10904657 12093800))) (.lf 16739990 16739990)) (.spT (.spC (.spT (.lf 10267603 10267603) (.lf 10894008 12072988)) (.spT (.lf 10254394 10254394) (.lf 10878003 12056983))) (.lf 16712064 16712064))) (.spC (.spT (.lf 21901968 21901968) (.lf 23044530 25592562)) (.spT (.lf 21872922 21872922) (.lf 23022048 25558838))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10241239 10241239) (.lf 10872803 12045063)) (.spT (.lf 10228138 10228138) (.lf 10856829 12029090))) (.lf 16684402 16684402)) (.spT (.spC (.spT (.lf 10215090 10215090) (.lf 10846212 12017809)) (.spT (.lf 10202095 10202095) (.lf 10830269 11996552))) (.lf 16657000 16657000))) (.spC (.spT (.lf 21844178 21844178) (.lf 22999587 25525952)) (.spT (.lf 21815732 21815732) (.lf 22977170 25492327)))) (.spT (.spC (.spT (.spC (.spT (.lf 10189153 10189153) (.lf 10820152 11988517)) (.spT (.lf 10176263 10176263) (.lf 10814845 11977904))) (.lf 16629857 16629857)) (.spT (.spC (.spT (.lf 10163425 10163425) (.lf 10800367 11960328)) (.spT (.lf 10150639 10150639) (.lf 10784553 11944515))) (.lf 16602968 16602968))) (.spC (.spT (.lf 21787581 21787581) (.lf 22947000 25465217)) (.spT (.lf 21759721 21759721) (.lf 22935789 25442797)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩) (by decide +kernel) c4_B2a_sub_80_p0 c4_B2a_sub_80_p1) c4_B2a_sub_80_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩) (by decide +kernel) c4_B2a_sub_80_p3 c4_B2a_sub_80_p4) c4_B2a_sub_80_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩) (by decide +kernel) c4_B2a_sub_80_p6 c4_B2a_sub_80_p7) c4_B2a_sub_80_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩) (by decide +kernel) c4_B2a_sub_80_p9 c4_B2a_sub_80_p10) c4_B2a_sub_80_p11)))

private theorem c4_B2a_sub_81_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10137905 10137905) (.lf 10772278 11929479)) (.spT (.lf 10125222 10125222) (.lf 10761707 11918907))) (.lf 16576330 16576330)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_81_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10112589 10112589) (.lf 10752462 11902462)) (.spT (.lf 10100008 10100008) (.lf 10741962 11891961))) (.lf 16549942 16549942)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_81_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21732149 21732149) (.lf 22902310 25399304)) (.spT (.lf 21704862 21704862) (.lf 22879945 25376938))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_81_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10087476 10087476) (.lf 10724946 11877588)) (.spT (.lf 10074995 10074995) (.lf 10714421 11856538))) (.lf 16523800 16523800)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_81_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10062563 10062563) (.lf 10705248 11843993)) (.spT (.lf 10050181 10050181) (.lf 10694784 11833528))) (.lf 16497900 16497900)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_81_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21677856 21677856) (.lf 22857634 25338076)) (.spT (.lf 21651128 21651128) (.lf 22824167 25304609))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_81_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10037848 10037848) (.lf 10684452 11822839)) (.spT (.lf 10025564 10025564) (.lf 10674008 11807172))) (.lf 16472242 16472242)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_81_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10013329 10013329) (.lf 10663523 11792775)) (.spT (.lf 10001141 10001141) (.lf 10653089 11782341))) (.lf 16446821 16446821)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_81_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21624675 21624675) (.lf 22805160 25272817)) (.spT (.lf 21598494 21598494) (.lf 22782846 25250502))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_81_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9989002 9989002) (.lf 10639058 11766766)) (.spT (.lf 9976911 9976911) (.lf 10628688 11751212))) (.lf 16421635 16421635)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_81_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9964868 9964868) (.lf 10617485 11738913)) (.spT (.lf 9952871 9952871) (.lf 10607096 11728524))) (.lf 16396682 16396682)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_81_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21572582 21572582) (.lf 22771797 25220635)) (.spT (.lf 21546936 21546936) (.lf 22749538 25176116))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_81 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10137905 10137905) (.lf 10772278 11929479)) (.spT (.lf 10125222 10125222) (.lf 10761707 11918907))) (.lf 16576330 16576330)) (.spT (.spC (.spT (.lf 10112589 10112589) (.lf 10752462 11902462)) (.spT (.lf 10100008 10100008) (.lf 10741962 11891961))) (.lf 16549942 16549942))) (.spC (.spT (.lf 21732149 21732149) (.lf 22902310 25399304)) (.spT (.lf 21704862 21704862) (.lf 22879945 25376938)))) (.spT (.spC (.spT (.spC (.spT (.lf 10087476 10087476) (.lf 10724946 11877588)) (.spT (.lf 10074995 10074995) (.lf 10714421 11856538))) (.lf 16523800 16523800)) (.spT (.spC (.spT (.lf 10062563 10062563) (.lf 10705248 11843993)) (.spT (.lf 10050181 10050181) (.lf 10694784 11833528))) (.lf 16497900 16497900))) (.spC (.spT (.lf 21677856 21677856) (.lf 22857634 25338076)) (.spT (.lf 21651128 21651128) (.lf 22824167 25304609))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10037848 10037848) (.lf 10684452 11822839)) (.spT (.lf 10025564 10025564) (.lf 10674008 11807172))) (.lf 16472242 16472242)) (.spT (.spC (.spT (.lf 10013329 10013329) (.lf 10663523 11792775)) (.spT (.lf 10001141 10001141) (.lf 10653089 11782341))) (.lf 16446821 16446821))) (.spC (.spT (.lf 21624675 21624675) (.lf 22805160 25272817)) (.spT (.lf 21598494 21598494) (.lf 22782846 25250502)))) (.spT (.spC (.spT (.spC (.spT (.lf 9989002 9989002) (.lf 10639058 11766766)) (.spT (.lf 9976911 9976911) (.lf 10628688 11751212))) (.lf 16421635 16421635)) (.spT (.spC (.spT (.lf 9964868 9964868) (.lf 10617485 11738913)) (.spT (.lf 9952871 9952871) (.lf 10607096 11728524))) (.lf 16396682 16396682))) (.spC (.spT (.lf 21572582 21572582) (.lf 22771797 25220635)) (.spT (.lf 21546936 21546936) (.lf 22749538 25176116)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩) (by decide +kernel) c4_B2a_sub_81_p0 c4_B2a_sub_81_p1) c4_B2a_sub_81_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩) (by decide +kernel) c4_B2a_sub_81_p3 c4_B2a_sub_81_p4) c4_B2a_sub_81_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩) (by decide +kernel) c4_B2a_sub_81_p6 c4_B2a_sub_81_p7) c4_B2a_sub_81_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩) (by decide +kernel) c4_B2a_sub_81_p9 c4_B2a_sub_81_p10) c4_B2a_sub_81_p11)))

private theorem c4_B2a_sub_82_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43253507 43253507) (.lf 46267302 51452897)) (.spT (.lf 43102718 43102718) (.lf 46109471 51295065))) (.spT (.lf 42881187 42881187) (.lf 45884995 51070589))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_82_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 42594209 42594209) (.lf 45572237 50735666)) (.spT (.lf 42316443 42316443) (.lf 45261920 50425349))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_82_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42047495 42047495) (.lf 44956019 50097622)) (.spT (.lf 41786993 41786993) (.lf 44715261 49856864))) (.spC (.spT (.lf 41534586 41534586) (.lf 44432260 49573863)) (.spT (.lf 41289942 41289942) (.lf 44172675 49314278)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_82_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41052746 41052746) (.lf 43831217 48932858)) (.spT (.lf 40822702 40822702) (.lf 43596483 48698124))) (.spC (.spT (.lf 40599528 40599528) (.lf 43362662 48464303)) (.spT (.lf 40382958 40382958) (.lf 43151548 48253189)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_82_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40172739 40172739) (.lf 42941028 48042669)) (.spT (.lf 39968630 39968630) (.lf 42690155 47791796))) (.spC (.spT (.lf 39770405 39770405) (.lf 42503017 47604658)) (.spT (.lf 39577846 39577846) (.lf 42275285 47376926)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_82_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39390747 39390747) (.lf 42082966 47184607)) (.spT (.lf 39208912 39208912) (.lf 41877883 46979525))) (.spC (.spT (.lf 39032156 39032156) (.lf 41714615 46816256)) (.spT (.lf 38860299 38860299) (.lf 41511525 46613166)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_82_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38693172 38693172) (.lf 41309948 46411590)) (.spT (.lf 38530615 38530615) (.lf 41128764 46230406))) (.spC (.spT (.lf 38372471 38372471) (.lf 40948461 46050102)) (.spT (.lf 38218595 38218595) (.lf 40768863 45870504)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_82_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38068845 38068845) (.lf 40592487 45694128)) (.spT (.lf 37923087 37923087) (.lf 40434231 45535872))) (.spC (.spT (.lf 37781191 37781191) (.lf 40296335 45397976)) (.spT (.lf 37643036 37643036) (.lf 40139235 45240876)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_82_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37508503 37508503) (.lf 40002329 45123407)) (.spT (.lf 37377479 37377479) (.lf 39865868 44967453))) (.spC (.spT (.lf 37249856 37249856) (.lf 39749244 44812011)) (.spT (.lf 37125530 37125530) (.lf 39652342 44676348)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_82 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43253507 43253507) (.lf 46267302 51452897)) (.spT (.lf 43102718 43102718) (.lf 46109471 51295065))) (.spT (.lf 42881187 42881187) (.lf 45884995 51070589))) (.spC (.spT (.lf 42594209 42594209) (.lf 45572237 50735666)) (.spT (.lf 42316443 42316443) (.lf 45261920 50425349)))) (.spC (.spC (.spT (.lf 42047495 42047495) (.lf 44956019 50097622)) (.spT (.lf 41786993 41786993) (.lf 44715261 49856864))) (.spC (.spT (.lf 41534586 41534586) (.lf 44432260 49573863)) (.spT (.lf 41289942 41289942) (.lf 44172675 49314278))))) (.spC (.spC (.spC (.spT (.lf 41052746 41052746) (.lf 43831217 48932858)) (.spT (.lf 40822702 40822702) (.lf 43596483 48698124))) (.spC (.spT (.lf 40599528 40599528) (.lf 43362662 48464303)) (.spT (.lf 40382958 40382958) (.lf 43151548 48253189)))) (.spC (.spC (.spT (.lf 40172739 40172739) (.lf 42941028 48042669)) (.spT (.lf 39968630 39968630) (.lf 42690155 47791796))) (.spC (.spT (.lf 39770405 39770405) (.lf 42503017 47604658)) (.spT (.lf 39577846 39577846) (.lf 42275285 47376926)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39390747 39390747) (.lf 42082966 47184607)) (.spT (.lf 39208912 39208912) (.lf 41877883 46979525))) (.spC (.spT (.lf 39032156 39032156) (.lf 41714615 46816256)) (.spT (.lf 38860299 38860299) (.lf 41511525 46613166)))) (.spC (.spC (.spT (.lf 38693172 38693172) (.lf 41309948 46411590)) (.spT (.lf 38530615 38530615) (.lf 41128764 46230406))) (.spC (.spT (.lf 38372471 38372471) (.lf 40948461 46050102)) (.spT (.lf 38218595 38218595) (.lf 40768863 45870504))))) (.spC (.spC (.spC (.spT (.lf 38068845 38068845) (.lf 40592487 45694128)) (.spT (.lf 37923087 37923087) (.lf 40434231 45535872))) (.spC (.spT (.lf 37781191 37781191) (.lf 40296335 45397976)) (.spT (.lf 37643036 37643036) (.lf 40139235 45240876)))) (.spC (.spC (.spT (.lf 37508503 37508503) (.lf 40002329 45123407)) (.spT (.lf 37377479 37377479) (.lf 39865868 44967453))) (.spC (.spT (.lf 37249856 37249856) (.lf 39749244 44812011)) (.spT (.lf 37125530 37125530) (.lf 39652342 44676348))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B2a_sub_82_p0 c4_B2a_sub_82_p1) c4_B2a_sub_82_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B2a_sub_82_p3 c4_B2a_sub_82_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B2a_sub_82_p5 c4_B2a_sub_82_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B2a_sub_82_p7 c4_B2a_sub_82_p8)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10348008 10348008) (.lf 10963446 12162794)) (.spT (.lf 10334468 10334468) (.lf 10952719 12146703))) (.lf 16796646 16796646)) (.spT (.spC (.spT (.lf 10320985 10320985) (.lf 10942033 12135361)) (.spT (.lf 10307557 10307557) (.lf 10931327 12119301))) (.lf 16768183 16768183))) (.spC (.spT (.lf 21960978 21960978) (.lf 23100846 25668021)) (.spT (.lf 21931319 21931319) (.lf 23078309 25634215)))) (.spT (.spC (.spT (.spC (.spT (.lf 10294184 10294184) (.lf 10915348 12104491)) (.spT (.lf 10280866 10280866) (.lf 10904657 12093800))) (.lf 16739990 16739990)) (.spT (.spC (.spT (.lf 10267603 10267603) (.lf 10894008 12072988)) (.spT (.lf 10254394 10254394) (.lf 10878003 12056983))) (.lf 16712064 16712064))) (.spC (.spT (.lf 21901968 21901968) (.lf 23044530 25592562)) (.spT (.lf 21872922 21872922) (.lf 23022048 25558838))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10241239 10241239) (.lf 10872803 12045063)) (.spT (.lf 10228138 10228138) (.lf 10856829 12029090))) (.lf 16684402 16684402)) (.spT (.spC (.spT (.lf 10215090 10215090) (.lf 10846212 12017809)) (.spT (.lf 10202095 10202095) (.lf 10830269 11996552))) (.lf 16657000 16657000))) (.spC (.spT (.lf 21844178 21844178) (.lf 22999587 25525952)) (.spT (.lf 21815732 21815732) (.lf 22977170 25492327)))) (.spT (.spC (.spT (.spC (.spT (.lf 10189153 10189153) (.lf 10820152 11988517)) (.spT (.lf 10176263 10176263) (.lf 10814845 11977904))) (.lf 16629857 16629857)) (.spT (.spC (.spT (.lf 10163425 10163425) (.lf 10800367 11960328)) (.spT (.lf 10150639 10150639) (.lf 10784553 11944515))) (.lf 16602968 16602968))) (.spC (.spT (.lf 21787581 21787581) (.lf 22947000 25465217)) (.spT (.lf 21759721 21759721) (.lf 22935789 25442797)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10137905 10137905) (.lf 10772278 11929479)) (.spT (.lf 10125222 10125222) (.lf 10761707 11918907))) (.lf 16576330 16576330)) (.spT (.spC (.spT (.lf 10112589 10112589) (.lf 10752462 11902462)) (.spT (.lf 10100008 10100008) (.lf 10741962 11891961))) (.lf 16549942 16549942))) (.spC (.spT (.lf 21732149 21732149) (.lf 22902310 25399304)) (.spT (.lf 21704862 21704862) (.lf 22879945 25376938)))) (.spT (.spC (.spT (.spC (.spT (.lf 10087476 10087476) (.lf 10724946 11877588)) (.spT (.lf 10074995 10074995) (.lf 10714421 11856538))) (.lf 16523800 16523800)) (.spT (.spC (.spT (.lf 10062563 10062563) (.lf 10705248 11843993)) (.spT (.lf 10050181 10050181) (.lf 10694784 11833528))) (.lf 16497900 16497900))) (.spC (.spT (.lf 21677856 21677856) (.lf 22857634 25338076)) (.spT (.lf 21651128 21651128) (.lf 22824167 25304609))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10037848 10037848) (.lf 10684452 11822839)) (.spT (.lf 10025564 10025564) (.lf 10674008 11807172))) (.lf 16472242 16472242)) (.spT (.spC (.spT (.lf 10013329 10013329) (.lf 10663523 11792775)) (.spT (.lf 10001141 10001141) (.lf 10653089 11782341))) (.lf 16446821 16446821))) (.spC (.spT (.lf 21624675 21624675) (.lf 22805160 25272817)) (.spT (.lf 21598494 21598494) (.lf 22782846 25250502)))) (.spT (.spC (.spT (.spC (.spT (.lf 9989002 9989002) (.lf 10639058 11766766)) (.spT (.lf 9976911 9976911) (.lf 10628688 11751212))) (.lf 16421635 16421635)) (.spT (.spC (.spT (.lf 9964868 9964868) (.lf 10617485 11738913)) (.spT (.lf 9952871 9952871) (.lf 10607096 11728524))) (.lf 16396682 16396682))) (.spC (.spT (.lf 21572582 21572582) (.lf 22771797 25220635)) (.spT (.lf 21546936 21546936) (.lf 22749538 25176116)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43253507 43253507) (.lf 46267302 51452897)) (.spT (.lf 43102718 43102718) (.lf 46109471 51295065))) (.spT (.lf 42881187 42881187) (.lf 45884995 51070589))) (.spC (.spT (.lf 42594209 42594209) (.lf 45572237 50735666)) (.spT (.lf 42316443 42316443) (.lf 45261920 50425349)))) (.spC (.spC (.spT (.lf 42047495 42047495) (.lf 44956019 50097622)) (.spT (.lf 41786993 41786993) (.lf 44715261 49856864))) (.spC (.spT (.lf 41534586 41534586) (.lf 44432260 49573863)) (.spT (.lf 41289942 41289942) (.lf 44172675 49314278))))) (.spC (.spC (.spC (.spT (.lf 41052746 41052746) (.lf 43831217 48932858)) (.spT (.lf 40822702 40822702) (.lf 43596483 48698124))) (.spC (.spT (.lf 40599528 40599528) (.lf 43362662 48464303)) (.spT (.lf 40382958 40382958) (.lf 43151548 48253189)))) (.spC (.spC (.spT (.lf 40172739 40172739) (.lf 42941028 48042669)) (.spT (.lf 39968630 39968630) (.lf 42690155 47791796))) (.spC (.spT (.lf 39770405 39770405) (.lf 42503017 47604658)) (.spT (.lf 39577846 39577846) (.lf 42275285 47376926)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39390747 39390747) (.lf 42082966 47184607)) (.spT (.lf 39208912 39208912) (.lf 41877883 46979525))) (.spC (.spT (.lf 39032156 39032156) (.lf 41714615 46816256)) (.spT (.lf 38860299 38860299) (.lf 41511525 46613166)))) (.spC (.spC (.spT (.lf 38693172 38693172) (.lf 41309948 46411590)) (.spT (.lf 38530615 38530615) (.lf 41128764 46230406))) (.spC (.spT (.lf 38372471 38372471) (.lf 40948461 46050102)) (.spT (.lf 38218595 38218595) (.lf 40768863 45870504))))) (.spC (.spC (.spC (.spT (.lf 38068845 38068845) (.lf 40592487 45694128)) (.spT (.lf 37923087 37923087) (.lf 40434231 45535872))) (.spC (.spT (.lf 37781191 37781191) (.lf 40296335 45397976)) (.spT (.lf 37643036 37643036) (.lf 40139235 45240876)))) (.spC (.spC (.spT (.lf 37508503 37508503) (.lf 40002329 45123407)) (.spT (.lf 37377479 37377479) (.lf 39865868 44967453))) (.spC (.spT (.lf 37249856 37249856) (.lf 39749244 44812011)) (.spT (.lf 37125530 37125530) (.lf 39652342 44676348))))))) = true) :=
  ⟨c4_B2a_sub_80, c4_B2a_sub_81, c4_B2a_sub_82⟩
