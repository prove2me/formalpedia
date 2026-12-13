-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P06_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:45:17.477144+00:00
-- url     : https://prove2.me/submissions/d8702398-b732-4838-8db3-19a9648928fd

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_108_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12540685 12540685) (.lf 13358285 14182467)) (.spT (.lf 12531278 12531278) (.lf 13351759 14169415))) (.lf 18967530 18967530)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_108_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12521899 12521899) (.lf 13345237 14168278)) (.spT (.lf 12512546 12512546) (.lf 13332192 14155233))) (.lf 18950800 18950800)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_108_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24112771 24112771) (.lf 25774948 27394540)) (.spT (.lf 24097665 24097665) (.lf 25749790 27369381))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_108_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12503219 12503219) (.lf 13325707 14144853)) (.spT (.lf 12493920 12493920) (.lf 13325707 14138340))) (.lf 18934192 18934192)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_108_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12484647 12484647) (.lf 13312681 14121119)) (.spT (.lf 12475400 12475400) (.lf 13306174 14114613))) (.lf 18917707 18917707)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_108_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24082693 24082693) (.lf 25749790 27358757)) (.spT (.lf 24067856 24067856) (.lf 25737229 27346196))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_108_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12466180 12466180) (.lf 13293202 14104116)) (.spT (.lf 12456986 12456986) (.lf 13280195 14091109))) (.lf 18901342 18901342)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_108_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12447818 12447818) (.lf 13280208 14091268)) (.spT (.lf 12438676 12438676) (.lf 13280208 14078273))) (.lf 18885097 18885097)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_108_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24053152 24053152) (.lf 25712113 27320620)) (.spT (.lf 24038580 24038580) (.lf 25712113 27308077))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_108_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12429561 12429561) (.lf 13260764 14066029)) (.spT (.lf 12420471 12420471) (.lf 13260764 14059541))) (.lf 18868972 18868972)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_108_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12411406 12411406) (.lf 13247789 14059687)) (.spT (.lf 12402368 12402368) (.lf 13234826 14033762))) (.lf 18852965 18852965)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_108_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24024140 24024140) (.lf 25699516 27295024)) (.spT (.lf 24009829 24009829) (.lf 25686991 27282500))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_108 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12540685 12540685) (.lf 13358285 14182467)) (.spT (.lf 12531278 12531278) (.lf 13351759 14169415))) (.lf 18967530 18967530)) (.spT (.spC (.spT (.lf 12521899 12521899) (.lf 13345237 14168278)) (.spT (.lf 12512546 12512546) (.lf 13332192 14155233))) (.lf 18950800 18950800))) (.spC (.spT (.lf 24112771 24112771) (.lf 25774948 27394540)) (.spT (.lf 24097665 24097665) (.lf 25749790 27369381)))) (.spT (.spC (.spT (.spC (.spT (.lf 12503219 12503219) (.lf 13325707 14144853)) (.spT (.lf 12493920 12493920) (.lf 13325707 14138340))) (.lf 18934192 18934192)) (.spT (.spC (.spT (.lf 12484647 12484647) (.lf 13312681 14121119)) (.spT (.lf 12475400 12475400) (.lf 13306174 14114613))) (.lf 18917707 18917707))) (.spC (.spT (.lf 24082693 24082693) (.lf 25749790 27358757)) (.spT (.lf 24067856 24067856) (.lf 25737229 27346196))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12466180 12466180) (.lf 13293202 14104116)) (.spT (.lf 12456986 12456986) (.lf 13280195 14091109))) (.lf 18901342 18901342)) (.spT (.spC (.spT (.lf 12447818 12447818) (.lf 13280208 14091268)) (.spT (.lf 12438676 12438676) (.lf 13280208 14078273))) (.lf 18885097 18885097))) (.spC (.spT (.lf 24053152 24053152) (.lf 25712113 27320620)) (.spT (.lf 24038580 24038580) (.lf 25712113 27308077)))) (.spT (.spC (.spT (.spC (.spT (.lf 12429561 12429561) (.lf 13260764 14066029)) (.spT (.lf 12420471 12420471) (.lf 13260764 14059541))) (.lf 18868972 18868972)) (.spT (.spC (.spT (.lf 12411406 12411406) (.lf 13247789 14059687)) (.spT (.lf 12402368 12402368) (.lf 13234826 14033762))) (.lf 18852965 18852965))) (.spC (.spT (.lf 24024140 24024140) (.lf 25699516 27295024)) (.spT (.lf 24009829 24009829) (.lf 25686991 27282500)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩) (by decide +kernel) c4_B1b_sub_108_p0 c4_B1b_sub_108_p1) c4_B1b_sub_108_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩) (by decide +kernel) c4_B1b_sub_108_p3 c4_B1b_sub_108_p4) c4_B1b_sub_108_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩) (by decide +kernel) c4_B1b_sub_108_p6 c4_B1b_sub_108_p7) c4_B1b_sub_108_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩) (by decide +kernel) c4_B1b_sub_108_p9 c4_B1b_sub_108_p10) c4_B1b_sub_108_p11)))

private theorem c4_B1b_sub_109_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12393355 12393355) (.lf 13231499 14041103)) (.spT (.lf 12384368 12384368) (.lf 13218552 14015210))) (.lf 18837075 18837075)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_109_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12375406 12375406) (.lf 13208902 14005897)) (.spT (.lf 12366469 12366469) (.lf 13208902 14005897))) (.lf 18821302 18821302)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_109_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23995648 23995648) (.lf 25677393 27264872)) (.spT (.lf 23981596 23981596) (.lf 25664861 27252340))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_109_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12357557 12357557) (.lf 13194533 13995100)) (.spT (.lf 12348671 12348671) (.lf 13181610 13982177))) (.lf 18805644 18805644)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_109_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12339810 12339810) (.lf 13178437 13972844)) (.spT (.lf 12330973 12330973) (.lf 13172012 13959993))) (.lf 18790101 18790101)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_109_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23967670 23967670) (.lf 25655127 27239374)) (.spT (.lf 23953872 23953872) (.lf 25642594 27214308))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_109_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12322161 12322161) (.lf 13166543 13957799)) (.spT (.lf 12313375 12313375) (.lf 13166543 13957799))) (.lf 18774673 18774673)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_109_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12304612 12304612) (.lf 13153698 13945098)) (.spT (.lf 12295875 12295875) (.lf 13128157 13919557))) (.lf 18759357 18759357)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_109_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23940199 23940199) (.lf 25627290 27203906)) (.spT (.lf 23926651 23926651) (.lf 25627290 27191405))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_109_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12287161 12287161) (.lf 13140852 13920100)) (.spT (.lf 12278472 12278472) (.lf 13128094 13907342))) (.lf 18744155 18744155)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_109_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12269808 12269808) (.lf 13128026 13899803)) (.spT (.lf 12261167 12261167) (.lf 13115280 13887057))) (.lf 18729063 18729063)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_109_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23913227 23913227) (.lf 25605063 27168704)) (.spT (.lf 23899926 23899926) (.lf 25592560 27156201))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_109 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12393355 12393355) (.lf 13231499 14041103)) (.spT (.lf 12384368 12384368) (.lf 13218552 14015210))) (.lf 18837075 18837075)) (.spT (.spC (.spT (.lf 12375406 12375406) (.lf 13208902 14005897)) (.spT (.lf 12366469 12366469) (.lf 13208902 14005897))) (.lf 18821302 18821302))) (.spC (.spT (.lf 23995648 23995648) (.lf 25677393 27264872)) (.spT (.lf 23981596 23981596) (.lf 25664861 27252340)))) (.spT (.spC (.spT (.spC (.spT (.lf 12357557 12357557) (.lf 13194533 13995100)) (.spT (.lf 12348671 12348671) (.lf 13181610 13982177))) (.lf 18805644 18805644)) (.spT (.spC (.spT (.lf 12339810 12339810) (.lf 13178437 13972844)) (.spT (.lf 12330973 12330973) (.lf 13172012 13959993))) (.lf 18790101 18790101))) (.spC (.spT (.lf 23967670 23967670) (.lf 25655127 27239374)) (.spT (.lf 23953872 23953872) (.lf 25642594 27214308))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12322161 12322161) (.lf 13166543 13957799)) (.spT (.lf 12313375 12313375) (.lf 13166543 13957799))) (.lf 18774673 18774673)) (.spT (.spC (.spT (.lf 12304612 12304612) (.lf 13153698 13945098)) (.spT (.lf 12295875 12295875) (.lf 13128157 13919557))) (.lf 18759357 18759357))) (.spC (.spT (.lf 23940199 23940199) (.lf 25627290 27203906)) (.spT (.lf 23926651 23926651) (.lf 25627290 27191405)))) (.spT (.spC (.spT (.spC (.spT (.lf 12287161 12287161) (.lf 13140852 13920100)) (.spT (.lf 12278472 12278472) (.lf 13128094 13907342))) (.lf 18744155 18744155)) (.spT (.spC (.spT (.lf 12269808 12269808) (.lf 13128026 13899803)) (.spT (.lf 12261167 12261167) (.lf 13115280 13887057))) (.lf 18729063 18729063))) (.spC (.spT (.lf 23913227 23913227) (.lf 25605063 27168704)) (.spT (.lf 23899926 23899926) (.lf 25592560 27156201)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩) (by decide +kernel) c4_B1b_sub_109_p0 c4_B1b_sub_109_p1) c4_B1b_sub_109_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩) (by decide +kernel) c4_B1b_sub_109_p3 c4_B1b_sub_109_p4) c4_B1b_sub_109_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩) (by decide +kernel) c4_B1b_sub_109_p6 c4_B1b_sub_109_p7) c4_B1b_sub_109_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩) (by decide +kernel) c4_B1b_sub_109_p9 c4_B1b_sub_109_p10) c4_B1b_sub_109_p11)))

private theorem c4_B1b_sub_110_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39652406 39652406) (.lf 42800775 46298483)) (.spT (.lf 39569366 39569366) (.lf 42717261 46214969))) (.spC (.spT (.lf 39488097 39488097) (.lf 42633992 46110862)) (.spT (.lf 39408562 39408562) (.lf 42592357 46027592)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_110_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39330723 39330723) (.lf 42509249 45944485)) (.spT (.lf 39254545 39254545) (.lf 42467777 45861540))) (.spC (.spT (.lf 39179992 39179992) (.lf 42384832 45778595)) (.spT (.lf 39107030 39107030) (.lf 42322805 45675217)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_110_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39035626 39035626) (.lf 42260895 45613265)) (.spT (.lf 38965748 38965748) (.lf 42219665 45530805))) (.spC (.spT (.lf 38897365 38897365) (.lf 42137255 45448405)) (.spT (.lf 38830446 38830446) (.lf 42075560 45366146)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_110_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38764963 38764963) (.lf 42034491 45304481)) (.spT (.lf 38700885 38700885) (.lf 41972977 45222462))) (.spC (.spT (.lf 38638186 38638186) (.lf 41911563 45140604)) (.spT (.lf 38576838 38576838) (.lf 41870653 45079240)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_110_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38516816 38516816) (.lf 41811408 44999850)) (.spT (.lf 38458092 38458092) (.lf 41770597 44938633))) (.spC (.spT (.lf 38400644 38400644) (.lf 41709479 44877525)) (.spT (.lf 38344445 38344445) (.lf 41668767 44816457)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_110_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38289474 38289474) (.lf 41628094 44755468)) (.spT (.lf 38235706 38235706) (.lf 41587462 44694519))) (.spC (.spT (.lf 38183119 38183119) (.lf 41546829 44633590)) (.spT (.lf 38131692 38131692) (.lf 41486029 44572790)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_110_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38081404 38081404) (.lf 41445573 44511918)) (.spT (.lf 38032233 38032233) (.lf 41405119 44451237))) (.spC (.spT (.lf 37984159 37984159) (.lf 41384891 44410782)) (.spT (.lf 37937164 37937164) (.lf 41344496 44350189)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_110_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37891228 37891228) (.lf 41304140 44309853)) (.spT (.lf 37846331 37846331) (.lf 41263824 44249378))) (.spC (.spT (.lf 37802457 37802457) (.lf 41223566 44188973)) (.spT (.lf 37759587 37759587) (.lf 41203438 44148715)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_110 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39652406 39652406) (.lf 42800775 46298483)) (.spT (.lf 39569366 39569366) (.lf 42717261 46214969))) (.spC (.spT (.lf 39488097 39488097) (.lf 42633992 46110862)) (.spT (.lf 39408562 39408562) (.lf 42592357 46027592)))) (.spC (.spC (.spT (.lf 39330723 39330723) (.lf 42509249 45944485)) (.spT (.lf 39254545 39254545) (.lf 42467777 45861540))) (.spC (.spT (.lf 39179992 39179992) (.lf 42384832 45778595)) (.spT (.lf 39107030 39107030) (.lf 42322805 45675217))))) (.spC (.spC (.spC (.spT (.lf 39035626 39035626) (.lf 42260895 45613265)) (.spT (.lf 38965748 38965748) (.lf 42219665 45530805))) (.spC (.spT (.lf 38897365 38897365) (.lf 42137255 45448405)) (.spT (.lf 38830446 38830446) (.lf 42075560 45366146)))) (.spC (.spC (.spT (.lf 38764963 38764963) (.lf 42034491 45304481)) (.spT (.lf 38700885 38700885) (.lf 41972977 45222462))) (.spC (.spT (.lf 38638186 38638186) (.lf 41911563 45140604)) (.spT (.lf 38576838 38576838) (.lf 41870653 45079240)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38516816 38516816) (.lf 41811408 44999850)) (.spT (.lf 38458092 38458092) (.lf 41770597 44938633))) (.spC (.spT (.lf 38400644 38400644) (.lf 41709479 44877525)) (.spT (.lf 38344445 38344445) (.lf 41668767 44816457)))) (.spC (.spC (.spT (.lf 38289474 38289474) (.lf 41628094 44755468)) (.spT (.lf 38235706 38235706) (.lf 41587462 44694519))) (.spC (.spT (.lf 38183119 38183119) (.lf 41546829 44633590)) (.spT (.lf 38131692 38131692) (.lf 41486029 44572790))))) (.spC (.spC (.spC (.spT (.lf 38081404 38081404) (.lf 41445573 44511918)) (.spT (.lf 38032233 38032233) (.lf 41405119 44451237))) (.spC (.spT (.lf 37984159 37984159) (.lf 41384891 44410782)) (.spT (.lf 37937164 37937164) (.lf 41344496 44350189)))) (.spC (.spC (.spT (.lf 37891228 37891228) (.lf 41304140 44309853)) (.spT (.lf 37846331 37846331) (.lf 41263824 44249378))) (.spC (.spT (.lf 37802457 37802457) (.lf 41223566 44188973)) (.spT (.lf 37759587 37759587) (.lf 41203438 44148715))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B1b_sub_110_p0 c4_B1b_sub_110_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B1b_sub_110_p2 c4_B1b_sub_110_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B1b_sub_110_p4 c4_B1b_sub_110_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B1b_sub_110_p6 c4_B1b_sub_110_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12540685 12540685) (.lf 13358285 14182467)) (.spT (.lf 12531278 12531278) (.lf 13351759 14169415))) (.lf 18967530 18967530)) (.spT (.spC (.spT (.lf 12521899 12521899) (.lf 13345237 14168278)) (.spT (.lf 12512546 12512546) (.lf 13332192 14155233))) (.lf 18950800 18950800))) (.spC (.spT (.lf 24112771 24112771) (.lf 25774948 27394540)) (.spT (.lf 24097665 24097665) (.lf 25749790 27369381)))) (.spT (.spC (.spT (.spC (.spT (.lf 12503219 12503219) (.lf 13325707 14144853)) (.spT (.lf 12493920 12493920) (.lf 13325707 14138340))) (.lf 18934192 18934192)) (.spT (.spC (.spT (.lf 12484647 12484647) (.lf 13312681 14121119)) (.spT (.lf 12475400 12475400) (.lf 13306174 14114613))) (.lf 18917707 18917707))) (.spC (.spT (.lf 24082693 24082693) (.lf 25749790 27358757)) (.spT (.lf 24067856 24067856) (.lf 25737229 27346196))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12466180 12466180) (.lf 13293202 14104116)) (.spT (.lf 12456986 12456986) (.lf 13280195 14091109))) (.lf 18901342 18901342)) (.spT (.spC (.spT (.lf 12447818 12447818) (.lf 13280208 14091268)) (.spT (.lf 12438676 12438676) (.lf 13280208 14078273))) (.lf 18885097 18885097))) (.spC (.spT (.lf 24053152 24053152) (.lf 25712113 27320620)) (.spT (.lf 24038580 24038580) (.lf 25712113 27308077)))) (.spT (.spC (.spT (.spC (.spT (.lf 12429561 12429561) (.lf 13260764 14066029)) (.spT (.lf 12420471 12420471) (.lf 13260764 14059541))) (.lf 18868972 18868972)) (.spT (.spC (.spT (.lf 12411406 12411406) (.lf 13247789 14059687)) (.spT (.lf 12402368 12402368) (.lf 13234826 14033762))) (.lf 18852965 18852965))) (.spC (.spT (.lf 24024140 24024140) (.lf 25699516 27295024)) (.spT (.lf 24009829 24009829) (.lf 25686991 27282500)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12393355 12393355) (.lf 13231499 14041103)) (.spT (.lf 12384368 12384368) (.lf 13218552 14015210))) (.lf 18837075 18837075)) (.spT (.spC (.spT (.lf 12375406 12375406) (.lf 13208902 14005897)) (.spT (.lf 12366469 12366469) (.lf 13208902 14005897))) (.lf 18821302 18821302))) (.spC (.spT (.lf 23995648 23995648) (.lf 25677393 27264872)) (.spT (.lf 23981596 23981596) (.lf 25664861 27252340)))) (.spT (.spC (.spT (.spC (.spT (.lf 12357557 12357557) (.lf 13194533 13995100)) (.spT (.lf 12348671 12348671) (.lf 13181610 13982177))) (.lf 18805644 18805644)) (.spT (.spC (.spT (.lf 12339810 12339810) (.lf 13178437 13972844)) (.spT (.lf 12330973 12330973) (.lf 13172012 13959993))) (.lf 18790101 18790101))) (.spC (.spT (.lf 23967670 23967670) (.lf 25655127 27239374)) (.spT (.lf 23953872 23953872) (.lf 25642594 27214308))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12322161 12322161) (.lf 13166543 13957799)) (.spT (.lf 12313375 12313375) (.lf 13166543 13957799))) (.lf 18774673 18774673)) (.spT (.spC (.spT (.lf 12304612 12304612) (.lf 13153698 13945098)) (.spT (.lf 12295875 12295875) (.lf 13128157 13919557))) (.lf 18759357 18759357))) (.spC (.spT (.lf 23940199 23940199) (.lf 25627290 27203906)) (.spT (.lf 23926651 23926651) (.lf 25627290 27191405)))) (.spT (.spC (.spT (.spC (.spT (.lf 12287161 12287161) (.lf 13140852 13920100)) (.spT (.lf 12278472 12278472) (.lf 13128094 13907342))) (.lf 18744155 18744155)) (.spT (.spC (.spT (.lf 12269808 12269808) (.lf 13128026 13899803)) (.spT (.lf 12261167 12261167) (.lf 13115280 13887057))) (.lf 18729063 18729063))) (.spC (.spT (.lf 23913227 23913227) (.lf 25605063 27168704)) (.spT (.lf 23899926 23899926) (.lf 25592560 27156201)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39652406 39652406) (.lf 42800775 46298483)) (.spT (.lf 39569366 39569366) (.lf 42717261 46214969))) (.spC (.spT (.lf 39488097 39488097) (.lf 42633992 46110862)) (.spT (.lf 39408562 39408562) (.lf 42592357 46027592)))) (.spC (.spC (.spT (.lf 39330723 39330723) (.lf 42509249 45944485)) (.spT (.lf 39254545 39254545) (.lf 42467777 45861540))) (.spC (.spT (.lf 39179992 39179992) (.lf 42384832 45778595)) (.spT (.lf 39107030 39107030) (.lf 42322805 45675217))))) (.spC (.spC (.spC (.spT (.lf 39035626 39035626) (.lf 42260895 45613265)) (.spT (.lf 38965748 38965748) (.lf 42219665 45530805))) (.spC (.spT (.lf 38897365 38897365) (.lf 42137255 45448405)) (.spT (.lf 38830446 38830446) (.lf 42075560 45366146)))) (.spC (.spC (.spT (.lf 38764963 38764963) (.lf 42034491 45304481)) (.spT (.lf 38700885 38700885) (.lf 41972977 45222462))) (.spC (.spT (.lf 38638186 38638186) (.lf 41911563 45140604)) (.spT (.lf 38576838 38576838) (.lf 41870653 45079240)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38516816 38516816) (.lf 41811408 44999850)) (.spT (.lf 38458092 38458092) (.lf 41770597 44938633))) (.spC (.spT (.lf 38400644 38400644) (.lf 41709479 44877525)) (.spT (.lf 38344445 38344445) (.lf 41668767 44816457)))) (.spC (.spC (.spT (.lf 38289474 38289474) (.lf 41628094 44755468)) (.spT (.lf 38235706 38235706) (.lf 41587462 44694519))) (.spC (.spT (.lf 38183119 38183119) (.lf 41546829 44633590)) (.spT (.lf 38131692 38131692) (.lf 41486029 44572790))))) (.spC (.spC (.spC (.spT (.lf 38081404 38081404) (.lf 41445573 44511918)) (.spT (.lf 38032233 38032233) (.lf 41405119 44451237))) (.spC (.spT (.lf 37984159 37984159) (.lf 41384891 44410782)) (.spT (.lf 37937164 37937164) (.lf 41344496 44350189)))) (.spC (.spC (.spT (.lf 37891228 37891228) (.lf 41304140 44309853)) (.spT (.lf 37846331 37846331) (.lf 41263824 44249378))) (.spC (.spT (.lf 37802457 37802457) (.lf 41223566 44188973)) (.spT (.lf 37759587 37759587) (.lf 41203438 44148715))))))) = true) :=
  ⟨c4_B1b_sub_108, c4_B1b_sub_109, c4_B1b_sub_110⟩
