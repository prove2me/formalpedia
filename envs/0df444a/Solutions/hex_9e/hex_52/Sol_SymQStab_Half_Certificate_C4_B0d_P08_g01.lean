-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P08_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:29:19.547698+00:00
-- url     : https://prove2.me/submissions/af919114-ce5d-4fdc-9c57-6afd43a369b9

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_139_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13944685 13944685) (.lf 15049355 15433356)) (.spT (.lf 13930002 13930002) (.lf 15034687 15426022))) (.lf 20519697 20519697)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_139_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13915391 13915391) (.lf 15027299 15410119)) (.spT (.lf 13900852 13900852) (.lf 15012653 15395473))) (.lf 20496823 20496823)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_139_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25785588 25785588) (.lf 28012665 28753940)) (.spT (.lf 25767792 25767792) (.lf 27999000 28740276))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_139_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13886384 13886384) (.lf 14998006 15378585)) (.spT (.lf 13871988 13871988) (.lf 14983374 15363953))) (.lf 20474274 20474274)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_139_p4 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13857662 13857662) (.lf 14968699 15349379)) (.spT (.lf 13843406 13843406) (.lf 14961394 15334768))) (.lf 20452047 20452047)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_139_p5 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25750352 25750352) (.lf 27985296 28728879)) (.spT (.lf 25733264 25733264) (.lf 27971651 28715235))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_139_p6 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13829220 13829220) (.lf 14946815 15323975)) (.spT (.lf 13815104 13815104) (.lf 14932226 15309386))) (.lf 20430138 20430138)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_139_p7 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13801057 13801057) (.lf 14917600 15294821)) (.spT (.lf 13787078 13787078) (.lf 14910313 15280246))) (.lf 20408544 20408544)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_139_p8 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25716526 25716526) (.lf 27958006 28690245)) (.spT (.lf 25700132 25700132) (.lf 27958006 28676621))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_139_p9 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13773167 13773167) (.lf 14895759 15264780)) (.spT (.lf 13759324 13759324) (.lf 14888482 15250226))) (.lf 20387261 20387261)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_139_p10 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13745549 13745549) (.lf 14866552 15235721)) (.spT (.lf 13731841 13731841) (.lf 14859289 15221196))) (.lf 20366287 20366287)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_139_p11 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25684081 25684081) (.lf 27944282 28665198)) (.spT (.lf 25668367 25668367) (.lf 27917072 28651593))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_139 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13944685 13944685) (.lf 15049355 15433356)) (.spT (.lf 13930002 13930002) (.lf 15034687 15426022))) (.lf 20519697 20519697)) (.spT (.spC (.spT (.lf 13915391 13915391) (.lf 15027299 15410119)) (.spT (.lf 13900852 13900852) (.lf 15012653 15395473))) (.lf 20496823 20496823))) (.spC (.spT (.lf 25785588 25785588) (.lf 28012665 28753940)) (.spT (.lf 25767792 25767792) (.lf 27999000 28740276)))) (.spT (.spC (.spT (.spC (.spT (.lf 13886384 13886384) (.lf 14998006 15378585)) (.spT (.lf 13871988 13871988) (.lf 14983374 15363953))) (.lf 20474274 20474274)) (.spT (.spC (.spT (.lf 13857662 13857662) (.lf 14968699 15349379)) (.spT (.lf 13843406 13843406) (.lf 14961394 15334768))) (.lf 20452047 20452047))) (.spC (.spT (.lf 25750352 25750352) (.lf 27985296 28728879)) (.spT (.lf 25733264 25733264) (.lf 27971651 28715235))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13829220 13829220) (.lf 14946815 15323975)) (.spT (.lf 13815104 13815104) (.lf 14932226 15309386))) (.lf 20430138 20430138)) (.spT (.spC (.spT (.lf 13801057 13801057) (.lf 14917600 15294821)) (.spT (.lf 13787078 13787078) (.lf 14910313 15280246))) (.lf 20408544 20408544))) (.spC (.spT (.lf 25716526 25716526) (.lf 27958006 28690245)) (.spT (.lf 25700132 25700132) (.lf 27958006 28676621)))) (.spT (.spC (.spT (.spC (.spT (.lf 13773167 13773167) (.lf 14895759 15264780)) (.spT (.lf 13759324 13759324) (.lf 14888482 15250226))) (.lf 20387261 20387261)) (.spT (.spC (.spT (.lf 13745549 13745549) (.lf 14866552 15235721)) (.spT (.lf 13731841 13731841) (.lf 14859289 15221196))) (.lf 20366287 20366287))) (.spC (.spT (.lf 25684081 25684081) (.lf 27944282 28665198)) (.spT (.lf 25668367 25668367) (.lf 27917072 28651593)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩) (by decide +kernel) c4_B0d_sub_139_p0 c4_B0d_sub_139_p1) c4_B0d_sub_139_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩) (by decide +kernel) c4_B0d_sub_139_p3 c4_B0d_sub_139_p4) c4_B0d_sub_139_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩) (by decide +kernel) c4_B0d_sub_139_p6 c4_B0d_sub_139_p7) c4_B0d_sub_139_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩) (by decide +kernel) c4_B0d_sub_139_p9 c4_B0d_sub_139_p10) c4_B0d_sub_139_p11)))

private theorem c4_B0d_sub_140_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13718199 13718199) (.lf 14847309 15206832)) (.spT (.lf 13704624 13704624) (.lf 14832824 15199590))) (.lf 20345617 20345617)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_140_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13691115 13691115) (.lf 14818268 15185093)) (.spT (.lf 13677671 13677671) (.lf 14811033 15170622))) (.lf 20325249 20325249)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_140_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25652988 25652988) (.lf 27903924 28624633)) (.spT (.lf 25637940 25637940) (.lf 27903924 28624633))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_140_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13664293 13664293) (.lf 14794160 15159854)) (.spT (.lf 13650979 13650979) (.lf 14786937 15145406))) (.lf 20305180 20305180)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_140_p4 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13637730 13637730) (.lf 14772482 15129731)) (.spT (.lf 13624545 13624545) (.lf 14765265 15122515))) (.lf 20285405 20285405)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_140_p5 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25623221 25623221) (.lf 27897391 28606729)) (.spT (.lf 25608826 25608826) (.lf 27883782 28593121))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_140_p6 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13611424 13611424) (.lf 14750885 15108452)) (.spT (.lf 13598366 13598366) (.lf 14736473 15094039))) (.lf 20265924 20265924)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_140_p7 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13585372 13585372) (.lf 14724122 15073257)) (.spT (.lf 13572440 13572440) (.lf 14709757 15066074))) (.lf 20246731 20246731)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_140_p8 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25594753 25594753) (.lf 27883782 28579335)) (.spT (.lf 25580997 25580997) (.lf 27870194 28565746))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_140_p9 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13559570 13559570) (.lf 14699567 15052642)) (.spT (.lf 13546763 13546763) (.lf 14692397 15045472))) (.lf 20227825 20227825)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_140_p10 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13534017 13534017) (.lf 14678077 15031218)) (.spT (.lf 13521333 13521333) (.lf 14663749 15016891))) (.lf 20209202 20209202)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_140_p11 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25567558 25567558) (.lf 27849676 28551965)) (.spT (.lf 25554430 25554430) (.lf 27849676 28538353))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_140 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13718199 13718199) (.lf 14847309 15206832)) (.spT (.lf 13704624 13704624) (.lf 14832824 15199590))) (.lf 20345617 20345617)) (.spT (.spC (.spT (.lf 13691115 13691115) (.lf 14818268 15185093)) (.spT (.lf 13677671 13677671) (.lf 14811033 15170622))) (.lf 20325249 20325249))) (.spC (.spT (.lf 25652988 25652988) (.lf 27903924 28624633)) (.spT (.lf 25637940 25637940) (.lf 27903924 28624633)))) (.spT (.spC (.spT (.spC (.spT (.lf 13664293 13664293) (.lf 14794160 15159854)) (.spT (.lf 13650979 13650979) (.lf 14786937 15145406))) (.lf 20305180 20305180)) (.spT (.spC (.spT (.lf 13637730 13637730) (.lf 14772482 15129731)) (.spT (.lf 13624545 13624545) (.lf 14765265 15122515))) (.lf 20285405 20285405))) (.spC (.spT (.lf 25623221 25623221) (.lf 27897391 28606729)) (.spT (.lf 25608826 25608826) (.lf 27883782 28593121))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13611424 13611424) (.lf 14750885 15108452)) (.spT (.lf 13598366 13598366) (.lf 14736473 15094039))) (.lf 20265924 20265924)) (.spT (.spC (.spT (.lf 13585372 13585372) (.lf 14724122 15073257)) (.spT (.lf 13572440 13572440) (.lf 14709757 15066074))) (.lf 20246731 20246731))) (.spC (.spT (.lf 25594753 25594753) (.lf 27883782 28579335)) (.spT (.lf 25580997 25580997) (.lf 27870194 28565746)))) (.spT (.spC (.spT (.spC (.spT (.lf 13559570 13559570) (.lf 14699567 15052642)) (.spT (.lf 13546763 13546763) (.lf 14692397 15045472))) (.lf 20227825 20227825)) (.spT (.spC (.spT (.lf 13534017 13534017) (.lf 14678077 15031218)) (.spT (.lf 13521333 13521333) (.lf 14663749 15016891))) (.lf 20209202 20209202))) (.spC (.spT (.lf 25567558 25567558) (.lf 27849676 28551965)) (.spT (.lf 25554430 25554430) (.lf 27849676 28538353)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩) (by decide +kernel) c4_B0d_sub_140_p0 c4_B0d_sub_140_p1) c4_B0d_sub_140_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩) (by decide +kernel) c4_B0d_sub_140_p3 c4_B0d_sub_140_p4) c4_B0d_sub_140_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩) (by decide +kernel) c4_B0d_sub_140_p6 c4_B0d_sub_140_p7) c4_B0d_sub_140_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩) (by decide +kernel) c4_B0d_sub_140_p9 c4_B0d_sub_140_p10) c4_B0d_sub_140_p11)))

private theorem c4_B0d_sub_141_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13508710 13508710) (.lf 14656509 15005950)) (.spT (.lf 13496147 13496147) (.lf 14642196 14991637))) (.lf 20190860 20190860)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_141_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13483645 13483645) (.lf 14632482 14981974)) (.spT (.lf 13471203 13471203) (.lf 14625341 14967691))) (.lf 20172796 20172796)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_141_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25541612 25541612) (.lf 27835932 28527021)) (.spT (.lf 25529100 25529100) (.lf 27822333 28513422))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_141_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13458820 13458820) (.lf 14611069 14958961)) (.spT (.lf 13446497 13446497) (.lf 14596807 14944699))) (.lf 20155007 20155007)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_141_p4 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13434233 13434233) (.lf 14587080 14933716)) (.spT (.lf 13422028 13422028) (.lf 14579964 14919485))) (.lf 20137490 20137490)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_141_p5 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25516891 25516891) (.lf 27822353 28502921)) (.spT (.lf 25504983 25504983) (.lf 27822353 28502921))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_141_p6 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13409882 13409882) (.lf 14571188 14909655)) (.spT (.lf 13397794 13397794) (.lf 14556972 14895440))) (.lf 20120243 20120243)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_141_p7 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13385763 13385763) (.lf 14542777 14880019)) (.spT (.lf 13373790 13373790) (.lf 14535676 14872918))) (.lf 20103262 20103262)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_141_p8 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25493372 25493372) (.lf 27812002 28481457)) (.spT (.lf 25482057 25482057) (.lf 27798416 28481457))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_141_p9 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13361874 13361874) (.lf 14519694 14857909)) (.spT (.lf 13350016 13350016) (.lf 14512601 14850816))) (.lf 20086547 20086547)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_141_p10 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13338214 13338214) (.lf 14500335 14834197)) (.spT (.lf 13326468 13326468) (.lf 14493265 14827127))) (.lf 20070093 20070093)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_141_p11 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25471033 25471033) (.lf 27798429 28470344)) (.spT (.lf 25460300 25460300) (.lf 27784855 28456771))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_141 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13508710 13508710) (.lf 14656509 15005950)) (.spT (.lf 13496147 13496147) (.lf 14642196 14991637))) (.lf 20190860 20190860)) (.spT (.spC (.spT (.lf 13483645 13483645) (.lf 14632482 14981974)) (.spT (.lf 13471203 13471203) (.lf 14625341 14967691))) (.lf 20172796 20172796))) (.spC (.spT (.lf 25541612 25541612) (.lf 27835932 28527021)) (.spT (.lf 25529100 25529100) (.lf 27822333 28513422)))) (.spT (.spC (.spT (.spC (.spT (.lf 13458820 13458820) (.lf 14611069 14958961)) (.spT (.lf 13446497 13446497) (.lf 14596807 14944699))) (.lf 20155007 20155007)) (.spT (.spC (.spT (.lf 13434233 13434233) (.lf 14587080 14933716)) (.spT (.lf 13422028 13422028) (.lf 14579964 14919485))) (.lf 20137490 20137490))) (.spC (.spT (.lf 25516891 25516891) (.lf 27822353 28502921)) (.spT (.lf 25504983 25504983) (.lf 27822353 28502921))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13409882 13409882) (.lf 14571188 14909655)) (.spT (.lf 13397794 13397794) (.lf 14556972 14895440))) (.lf 20120243 20120243)) (.spT (.spC (.spT (.lf 13385763 13385763) (.lf 14542777 14880019)) (.spT (.lf 13373790 13373790) (.lf 14535676 14872918))) (.lf 20103262 20103262))) (.spC (.spT (.lf 25493372 25493372) (.lf 27812002 28481457)) (.spT (.lf 25482057 25482057) (.lf 27798416 28481457)))) (.spT (.spC (.spT (.spC (.spT (.lf 13361874 13361874) (.lf 14519694 14857909)) (.spT (.lf 13350016 13350016) (.lf 14512601 14850816))) (.lf 20086547 20086547)) (.spT (.spC (.spT (.lf 13338214 13338214) (.lf 14500335 14834197)) (.spT (.lf 13326468 13326468) (.lf 14493265 14827127))) (.lf 20070093 20070093))) (.spC (.spT (.lf 25471033 25471033) (.lf 27798429 28470344)) (.spT (.lf 25460300 25460300) (.lf 27784855 28456771)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩) (by decide +kernel) c4_B0d_sub_141_p0 c4_B0d_sub_141_p1) c4_B0d_sub_141_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩) (by decide +kernel) c4_B0d_sub_141_p3 c4_B0d_sub_141_p4) c4_B0d_sub_141_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩) (by decide +kernel) c4_B0d_sub_141_p6 c4_B0d_sub_141_p7) c4_B0d_sub_141_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩) (by decide +kernel) c4_B0d_sub_141_p9 c4_B0d_sub_141_p10) c4_B0d_sub_141_p11)))

private theorem c4_B0d_sub_142_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39570115 39570115) (.lf 49752196 49752196)) (.spT (.lf 39543068 39543068) (.lf 49732381 49732381))) (.spT (.lf 39503790 39503790) (.lf 49704113 49704113))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_142_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 39453780 39453780) (.lf 49669086 49669086)) (.spT (.lf 39406407 39406407) (.lf 49637031 49637031))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_142_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39361601 39361601) (.lf 49607875 49607875)) (.spT (.lf 39319297 39319297) (.lf 49581543 49581543))) (.spC (.spT (.lf 39279433 39279433) (.lf 49557968 49557968)) (.spT (.lf 39241949 39241949) (.lf 49537084 49537084)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_142_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39206786 39206786) (.lf 49518826 49518826)) (.spT (.lf 39173890 39173890) (.lf 49503134 49503134))) (.spC (.spT (.lf 39143207 39143207) (.lf 49489949 49489949)) (.spT (.lf 39114686 39114686) (.lf 49479214 49479214)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_142_p4 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39088277 39088277) (.lf 49470875 49470875)) (.spT (.lf 39063934 39063934) (.lf 49464880 49464880))) (.spC (.spT (.lf 39041609 39041609) (.lf 49461179 49461179)) (.spT (.lf 39021259 39021259) (.lf 49459723 49459723)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_142_p5 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39002842 39002842) (.lf 49460467 49460467)) (.spT (.lf 38986318 38986318) (.lf 49463364 49463364))) (.spC (.spT (.lf 38971646 38971646) (.lf 49468373 49468373)) (.spT (.lf 38958788 38958788) (.lf 49475452 49475452)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_142_p6 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38947709 38947709) (.lf 49484561 49484561)) (.spT (.lf 38938374 38938374) (.lf 49495661 49495661))) (.spC (.spT (.lf 38930747 38930747) (.lf 49508715 49508715)) (.spT (.lf 38924797 38924797) (.lf 49523689 49523689)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_142_p7 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38920492 38920492) (.lf 49540546 49540546)) (.spT (.lf 38917801 38917801) (.lf 49559255 49559255))) (.spC (.spT (.lf 38916696 38916696) (.lf 49579784 49579784)) (.spT (.lf 38917147 38917147) (.lf 49602100 49602100)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_142_p8 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38919128 38919128) (.lf 49626176 49626176)) (.spT (.lf 38922612 38922612) (.lf 49651982 49651982))) (.spC (.spT (.lf 38927574 38927574) (.lf 49679491 49679491)) (.spT (.lf 38400013 39354768) (.lf 49708676 49708676)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_142 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39570115 39570115) (.lf 49752196 49752196)) (.spT (.lf 39543068 39543068) (.lf 49732381 49732381))) (.spT (.lf 39503790 39503790) (.lf 49704113 49704113))) (.spC (.spT (.lf 39453780 39453780) (.lf 49669086 49669086)) (.spT (.lf 39406407 39406407) (.lf 49637031 49637031)))) (.spC (.spC (.spT (.lf 39361601 39361601) (.lf 49607875 49607875)) (.spT (.lf 39319297 39319297) (.lf 49581543 49581543))) (.spC (.spT (.lf 39279433 39279433) (.lf 49557968 49557968)) (.spT (.lf 39241949 39241949) (.lf 49537084 49537084))))) (.spC (.spC (.spC (.spT (.lf 39206786 39206786) (.lf 49518826 49518826)) (.spT (.lf 39173890 39173890) (.lf 49503134 49503134))) (.spC (.spT (.lf 39143207 39143207) (.lf 49489949 49489949)) (.spT (.lf 39114686 39114686) (.lf 49479214 49479214)))) (.spC (.spC (.spT (.lf 39088277 39088277) (.lf 49470875 49470875)) (.spT (.lf 39063934 39063934) (.lf 49464880 49464880))) (.spC (.spT (.lf 39041609 39041609) (.lf 49461179 49461179)) (.spT (.lf 39021259 39021259) (.lf 49459723 49459723)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39002842 39002842) (.lf 49460467 49460467)) (.spT (.lf 38986318 38986318) (.lf 49463364 49463364))) (.spC (.spT (.lf 38971646 38971646) (.lf 49468373 49468373)) (.spT (.lf 38958788 38958788) (.lf 49475452 49475452)))) (.spC (.spC (.spT (.lf 38947709 38947709) (.lf 49484561 49484561)) (.spT (.lf 38938374 38938374) (.lf 49495661 49495661))) (.spC (.spT (.lf 38930747 38930747) (.lf 49508715 49508715)) (.spT (.lf 38924797 38924797) (.lf 49523689 49523689))))) (.spC (.spC (.spC (.spT (.lf 38920492 38920492) (.lf 49540546 49540546)) (.spT (.lf 38917801 38917801) (.lf 49559255 49559255))) (.spC (.spT (.lf 38916696 38916696) (.lf 49579784 49579784)) (.spT (.lf 38917147 38917147) (.lf 49602100 49602100)))) (.spC (.spC (.spT (.lf 38919128 38919128) (.lf 49626176 49626176)) (.spT (.lf 38922612 38922612) (.lf 49651982 49651982))) (.spC (.spT (.lf 38927574 38927574) (.lf 49679491 49679491)) (.spT (.lf 38400013 39354768) (.lf 49708676 49708676))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B0d_sub_142_p0 c4_B0d_sub_142_p1) c4_B0d_sub_142_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B0d_sub_142_p3 c4_B0d_sub_142_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B0d_sub_142_p5 c4_B0d_sub_142_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B0d_sub_142_p7 c4_B0d_sub_142_p8)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13944685 13944685) (.lf 15049355 15433356)) (.spT (.lf 13930002 13930002) (.lf 15034687 15426022))) (.lf 20519697 20519697)) (.spT (.spC (.spT (.lf 13915391 13915391) (.lf 15027299 15410119)) (.spT (.lf 13900852 13900852) (.lf 15012653 15395473))) (.lf 20496823 20496823))) (.spC (.spT (.lf 25785588 25785588) (.lf 28012665 28753940)) (.spT (.lf 25767792 25767792) (.lf 27999000 28740276)))) (.spT (.spC (.spT (.spC (.spT (.lf 13886384 13886384) (.lf 14998006 15378585)) (.spT (.lf 13871988 13871988) (.lf 14983374 15363953))) (.lf 20474274 20474274)) (.spT (.spC (.spT (.lf 13857662 13857662) (.lf 14968699 15349379)) (.spT (.lf 13843406 13843406) (.lf 14961394 15334768))) (.lf 20452047 20452047))) (.spC (.spT (.lf 25750352 25750352) (.lf 27985296 28728879)) (.spT (.lf 25733264 25733264) (.lf 27971651 28715235))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13829220 13829220) (.lf 14946815 15323975)) (.spT (.lf 13815104 13815104) (.lf 14932226 15309386))) (.lf 20430138 20430138)) (.spT (.spC (.spT (.lf 13801057 13801057) (.lf 14917600 15294821)) (.spT (.lf 13787078 13787078) (.lf 14910313 15280246))) (.lf 20408544 20408544))) (.spC (.spT (.lf 25716526 25716526) (.lf 27958006 28690245)) (.spT (.lf 25700132 25700132) (.lf 27958006 28676621)))) (.spT (.spC (.spT (.spC (.spT (.lf 13773167 13773167) (.lf 14895759 15264780)) (.spT (.lf 13759324 13759324) (.lf 14888482 15250226))) (.lf 20387261 20387261)) (.spT (.spC (.spT (.lf 13745549 13745549) (.lf 14866552 15235721)) (.spT (.lf 13731841 13731841) (.lf 14859289 15221196))) (.lf 20366287 20366287))) (.spC (.spT (.lf 25684081 25684081) (.lf 27944282 28665198)) (.spT (.lf 25668367 25668367) (.lf 27917072 28651593)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13718199 13718199) (.lf 14847309 15206832)) (.spT (.lf 13704624 13704624) (.lf 14832824 15199590))) (.lf 20345617 20345617)) (.spT (.spC (.spT (.lf 13691115 13691115) (.lf 14818268 15185093)) (.spT (.lf 13677671 13677671) (.lf 14811033 15170622))) (.lf 20325249 20325249))) (.spC (.spT (.lf 25652988 25652988) (.lf 27903924 28624633)) (.spT (.lf 25637940 25637940) (.lf 27903924 28624633)))) (.spT (.spC (.spT (.spC (.spT (.lf 13664293 13664293) (.lf 14794160 15159854)) (.spT (.lf 13650979 13650979) (.lf 14786937 15145406))) (.lf 20305180 20305180)) (.spT (.spC (.spT (.lf 13637730 13637730) (.lf 14772482 15129731)) (.spT (.lf 13624545 13624545) (.lf 14765265 15122515))) (.lf 20285405 20285405))) (.spC (.spT (.lf 25623221 25623221) (.lf 27897391 28606729)) (.spT (.lf 25608826 25608826) (.lf 27883782 28593121))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13611424 13611424) (.lf 14750885 15108452)) (.spT (.lf 13598366 13598366) (.lf 14736473 15094039))) (.lf 20265924 20265924)) (.spT (.spC (.spT (.lf 13585372 13585372) (.lf 14724122 15073257)) (.spT (.lf 13572440 13572440) (.lf 14709757 15066074))) (.lf 20246731 20246731))) (.spC (.spT (.lf 25594753 25594753) (.lf 27883782 28579335)) (.spT (.lf 25580997 25580997) (.lf 27870194 28565746)))) (.spT (.spC (.spT (.spC (.spT (.lf 13559570 13559570) (.lf 14699567 15052642)) (.spT (.lf 13546763 13546763) (.lf 14692397 15045472))) (.lf 20227825 20227825)) (.spT (.spC (.spT (.lf 13534017 13534017) (.lf 14678077 15031218)) (.spT (.lf 13521333 13521333) (.lf 14663749 15016891))) (.lf 20209202 20209202))) (.spC (.spT (.lf 25567558 25567558) (.lf 27849676 28551965)) (.spT (.lf 25554430 25554430) (.lf 27849676 28538353)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13508710 13508710) (.lf 14656509 15005950)) (.spT (.lf 13496147 13496147) (.lf 14642196 14991637))) (.lf 20190860 20190860)) (.spT (.spC (.spT (.lf 13483645 13483645) (.lf 14632482 14981974)) (.spT (.lf 13471203 13471203) (.lf 14625341 14967691))) (.lf 20172796 20172796))) (.spC (.spT (.lf 25541612 25541612) (.lf 27835932 28527021)) (.spT (.lf 25529100 25529100) (.lf 27822333 28513422)))) (.spT (.spC (.spT (.spC (.spT (.lf 13458820 13458820) (.lf 14611069 14958961)) (.spT (.lf 13446497 13446497) (.lf 14596807 14944699))) (.lf 20155007 20155007)) (.spT (.spC (.spT (.lf 13434233 13434233) (.lf 14587080 14933716)) (.spT (.lf 13422028 13422028) (.lf 14579964 14919485))) (.lf 20137490 20137490))) (.spC (.spT (.lf 25516891 25516891) (.lf 27822353 28502921)) (.spT (.lf 25504983 25504983) (.lf 27822353 28502921))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13409882 13409882) (.lf 14571188 14909655)) (.spT (.lf 13397794 13397794) (.lf 14556972 14895440))) (.lf 20120243 20120243)) (.spT (.spC (.spT (.lf 13385763 13385763) (.lf 14542777 14880019)) (.spT (.lf 13373790 13373790) (.lf 14535676 14872918))) (.lf 20103262 20103262))) (.spC (.spT (.lf 25493372 25493372) (.lf 27812002 28481457)) (.spT (.lf 25482057 25482057) (.lf 27798416 28481457)))) (.spT (.spC (.spT (.spC (.spT (.lf 13361874 13361874) (.lf 14519694 14857909)) (.spT (.lf 13350016 13350016) (.lf 14512601 14850816))) (.lf 20086547 20086547)) (.spT (.spC (.spT (.lf 13338214 13338214) (.lf 14500335 14834197)) (.spT (.lf 13326468 13326468) (.lf 14493265 14827127))) (.lf 20070093 20070093))) (.spC (.spT (.lf 25471033 25471033) (.lf 27798429 28470344)) (.spT (.lf 25460300 25460300) (.lf 27784855 28456771)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39570115 39570115) (.lf 49752196 49752196)) (.spT (.lf 39543068 39543068) (.lf 49732381 49732381))) (.spT (.lf 39503790 39503790) (.lf 49704113 49704113))) (.spC (.spT (.lf 39453780 39453780) (.lf 49669086 49669086)) (.spT (.lf 39406407 39406407) (.lf 49637031 49637031)))) (.spC (.spC (.spT (.lf 39361601 39361601) (.lf 49607875 49607875)) (.spT (.lf 39319297 39319297) (.lf 49581543 49581543))) (.spC (.spT (.lf 39279433 39279433) (.lf 49557968 49557968)) (.spT (.lf 39241949 39241949) (.lf 49537084 49537084))))) (.spC (.spC (.spC (.spT (.lf 39206786 39206786) (.lf 49518826 49518826)) (.spT (.lf 39173890 39173890) (.lf 49503134 49503134))) (.spC (.spT (.lf 39143207 39143207) (.lf 49489949 49489949)) (.spT (.lf 39114686 39114686) (.lf 49479214 49479214)))) (.spC (.spC (.spT (.lf 39088277 39088277) (.lf 49470875 49470875)) (.spT (.lf 39063934 39063934) (.lf 49464880 49464880))) (.spC (.spT (.lf 39041609 39041609) (.lf 49461179 49461179)) (.spT (.lf 39021259 39021259) (.lf 49459723 49459723)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39002842 39002842) (.lf 49460467 49460467)) (.spT (.lf 38986318 38986318) (.lf 49463364 49463364))) (.spC (.spT (.lf 38971646 38971646) (.lf 49468373 49468373)) (.spT (.lf 38958788 38958788) (.lf 49475452 49475452)))) (.spC (.spC (.spT (.lf 38947709 38947709) (.lf 49484561 49484561)) (.spT (.lf 38938374 38938374) (.lf 49495661 49495661))) (.spC (.spT (.lf 38930747 38930747) (.lf 49508715 49508715)) (.spT (.lf 38924797 38924797) (.lf 49523689 49523689))))) (.spC (.spC (.spC (.spT (.lf 38920492 38920492) (.lf 49540546 49540546)) (.spT (.lf 38917801 38917801) (.lf 49559255 49559255))) (.spC (.spT (.lf 38916696 38916696) (.lf 49579784 49579784)) (.spT (.lf 38917147 38917147) (.lf 49602100 49602100)))) (.spC (.spC (.spT (.lf 38919128 38919128) (.lf 49626176 49626176)) (.spT (.lf 38922612 38922612) (.lf 49651982 49651982))) (.spC (.spT (.lf 38927574 38927574) (.lf 49679491 49679491)) (.spT (.lf 38400013 39354768) (.lf 49708676 49708676))))))) = true) :=
  ⟨c4_B0d_sub_139, c4_B0d_sub_140, c4_B0d_sub_141, c4_B0d_sub_142⟩
