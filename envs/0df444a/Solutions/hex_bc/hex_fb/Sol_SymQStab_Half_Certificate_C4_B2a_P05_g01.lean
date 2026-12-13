-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P05_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:08:44.991923+00:00
-- url     : https://prove2.me/submissions/6f41551f-8843-42fe-91b2-b01d0ab571d2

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

private theorem c4_B2a_sub_97_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13032112 13032112) (.lf 13641383 14812260)) (.spT (.lf 13021643 13021643) (.lf 13628113 14798990))) (.lf 19515528 19515528)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_97_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13011206 13011206) (.lf 13628061 14791288)) (.spT (.lf 13000799 13000799) (.lf 13601547 14778031))) (.lf 19496446 19496446)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_97_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24706452 24706452) (.lf 25977328 28250202)) (.spT (.lf 24688804 24688804) (.lf 25951972 28224846))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_97_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12990423 12990423) (.lf 13614769 14789691)) (.spT (.lf 12980078 12980078) (.lf 13588281 14763203))) (.lf 19477504 19477504)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_97_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12969763 12969763) (.lf 13588203 14754870)) (.spT (.lf 12959479 12959479) (.lf 13581591 14741646))) (.lf 19458701 19458701)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_97_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24671310 24671310) (.lf 25951972 28207358)) (.spT (.lf 24653969 24653969) (.lf 25926653 28182039))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_97_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12949224 12949224) (.lf 13568386 14732171)) (.spT (.lf 12939000 12939000) (.lf 13561777 14712344))) (.lf 19440037 19440037)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_97_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12928806 12928806) (.lf 13548520 14703436)) (.spT (.lf 12918642 12918642) (.lf 13541917 14696834))) (.lf 19421511 19421511)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_97_p8 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24636780 24636780) (.lf 25914011 28171172)) (.spT (.lf 24619743 24619743) (.lf 25901371 28145890))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_97_p9 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12908508 12908508) (.lf 13532110 14686940)) (.spT (.lf 12898403 12898403) (.lf 13525519 14673758))) (.lf 19403120 19403120)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_97_p10 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12888328 12888328) (.lf 13512349 14659598)) (.spT (.lf 12878282 12878282) (.lf 13505764 14653013))) (.lf 19384865 19384865)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_97_p11 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24602855 24602855) (.lf 25888711 28134977)) (.spT (.lf 24586115 24586115) (.lf 25876089 28109732))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_97 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13032112 13032112) (.lf 13641383 14812260)) (.spT (.lf 13021643 13021643) (.lf 13628113 14798990))) (.lf 19515528 19515528)) (.spT (.spC (.spT (.lf 13011206 13011206) (.lf 13628061 14791288)) (.spT (.lf 13000799 13000799) (.lf 13601547 14778031))) (.lf 19496446 19496446))) (.spC (.spT (.lf 24706452 24706452) (.lf 25977328 28250202)) (.spT (.lf 24688804 24688804) (.lf 25951972 28224846)))) (.spT (.spC (.spT (.spC (.spT (.lf 12990423 12990423) (.lf 13614769 14789691)) (.spT (.lf 12980078 12980078) (.lf 13588281 14763203))) (.lf 19477504 19477504)) (.spT (.spC (.spT (.lf 12969763 12969763) (.lf 13588203 14754870)) (.spT (.lf 12959479 12959479) (.lf 13581591 14741646))) (.lf 19458701 19458701))) (.spC (.spT (.lf 24671310 24671310) (.lf 25951972 28207358)) (.spT (.lf 24653969 24653969) (.lf 25926653 28182039))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12949224 12949224) (.lf 13568386 14732171)) (.spT (.lf 12939000 12939000) (.lf 13561777 14712344))) (.lf 19440037 19440037)) (.spT (.spC (.spT (.lf 12928806 12928806) (.lf 13548520 14703436)) (.spT (.lf 12918642 12918642) (.lf 13541917 14696834))) (.lf 19421511 19421511))) (.spC (.spT (.lf 24636780 24636780) (.lf 25914011 28171172)) (.spT (.lf 24619743 24619743) (.lf 25901371 28145890)))) (.spT (.spC (.spT (.spC (.spT (.lf 12908508 12908508) (.lf 13532110 14686940)) (.spT (.lf 12898403 12898403) (.lf 13525519 14673758))) (.lf 19403120 19403120)) (.spT (.spC (.spT (.lf 12888328 12888328) (.lf 13512349 14659598)) (.spT (.lf 12878282 12878282) (.lf 13505764 14653013))) (.lf 19384865 19384865))) (.spC (.spT (.lf 24602855 24602855) (.lf 25888711 28134977)) (.spT (.lf 24586115 24586115) (.lf 25876089 28109732)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩) (by decide +kernel) c4_B2a_sub_97_p0 c4_B2a_sub_97_p1) c4_B2a_sub_97_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩) (by decide +kernel) c4_B2a_sub_97_p3 c4_B2a_sub_97_p4) c4_B2a_sub_97_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩) (by decide +kernel) c4_B2a_sub_97_p6 c4_B2a_sub_97_p7) c4_B2a_sub_97_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩) (by decide +kernel) c4_B2a_sub_97_p9 c4_B2a_sub_97_p10) c4_B2a_sub_97_p11)))

private theorem c4_B2a_sub_98_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12868266 12868266) (.lf 13499101 14644637)) (.spT (.lf 12858278 12858278) (.lf 13492520 14638056))) (.lf 19366744 19366744)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_98_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12848320 12848320) (.lf 13479385 14617455)) (.spT (.lf 12838391 12838391) (.lf 13472813 14610883))) (.lf 19348756 19348756)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_98_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24569524 24569524) (.lf 25856688 28086116)) (.spT (.lf 24553078 24553078) (.lf 25844044 28073472))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_98_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12828491 12828491) (.lf 13459656 14596132)) (.spT (.lf 12818619 12818619) (.lf 13453090 14589566))) (.lf 19330900 19330900)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_98_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12808776 12808776) (.lf 13446537 14575454)) (.spT (.lf 12798962 12798962) (.lf 13439978 14568895))) (.lf 19313175 19313175)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_98_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24536778 24536778) (.lf 25831474 28050048)) (.spT (.lf 24520623 24520623) (.lf 25831474 28037423))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_98_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12789176 12789176) (.lf 13426844 14556595)) (.spT (.lf 12779418 12779418) (.lf 13420291 14543489))) (.lf 19295580 19295580)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_98_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12769688 12769688) (.lf 13413751 14535954)) (.spT (.lf 12759987 12759987) (.lf 13400658 14522861))) (.lf 19278115 19278115)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_98_p8 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24504610 24504610) (.lf 25818861 28024170)) (.spT (.lf 24488739 24488739) (.lf 25806254 27998957))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_98_p9 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12750313 12750313) (.lf 13394108 14514728)) (.spT (.lf 12740667 12740667) (.lf 13381028 14501648))) (.lf 19260777 19260777)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_98_p10 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12731050 12731050) (.lf 13374507 14494124)) (.spT (.lf 12721459 12721459) (.lf 13367973 14481057))) (.lf 19243567 19243567)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_98_p11 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24473010 24473010) (.lf 25793647 27988148)) (.spT (.lf 24457420 24457420) (.lf 25781059 27962971))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_98 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12868266 12868266) (.lf 13499101 14644637)) (.spT (.lf 12858278 12858278) (.lf 13492520 14638056))) (.lf 19366744 19366744)) (.spT (.spC (.spT (.lf 12848320 12848320) (.lf 13479385 14617455)) (.spT (.lf 12838391 12838391) (.lf 13472813 14610883))) (.lf 19348756 19348756))) (.spC (.spT (.lf 24569524 24569524) (.lf 25856688 28086116)) (.spT (.lf 24553078 24553078) (.lf 25844044 28073472)))) (.spT (.spC (.spT (.spC (.spT (.lf 12828491 12828491) (.lf 13459656 14596132)) (.spT (.lf 12818619 12818619) (.lf 13453090 14589566))) (.lf 19330900 19330900)) (.spT (.spC (.spT (.lf 12808776 12808776) (.lf 13446537 14575454)) (.spT (.lf 12798962 12798962) (.lf 13439978 14568895))) (.lf 19313175 19313175))) (.spC (.spT (.lf 24536778 24536778) (.lf 25831474 28050048)) (.spT (.lf 24520623 24520623) (.lf 25831474 28037423))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12789176 12789176) (.lf 13426844 14556595)) (.spT (.lf 12779418 12779418) (.lf 13420291 14543489))) (.lf 19295580 19295580)) (.spT (.spC (.spT (.lf 12769688 12769688) (.lf 13413751 14535954)) (.spT (.lf 12759987 12759987) (.lf 13400658 14522861))) (.lf 19278115 19278115))) (.spC (.spT (.lf 24504610 24504610) (.lf 25818861 28024170)) (.spT (.lf 24488739 24488739) (.lf 25806254 27998957)))) (.spT (.spC (.spT (.spC (.spT (.lf 12750313 12750313) (.lf 13394108 14514728)) (.spT (.lf 12740667 12740667) (.lf 13381028 14501648))) (.lf 19260777 19260777)) (.spT (.spC (.spT (.lf 12731050 12731050) (.lf 13374507 14494124)) (.spT (.lf 12721459 12721459) (.lf 13367973 14481057))) (.lf 19243567 19243567))) (.spC (.spT (.lf 24473010 24473010) (.lf 25793647 27988148)) (.spT (.lf 24457420 24457420) (.lf 25781059 27962971)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩) (by decide +kernel) c4_B2a_sub_98_p0 c4_B2a_sub_98_p1) c4_B2a_sub_98_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩) (by decide +kernel) c4_B2a_sub_98_p3 c4_B2a_sub_98_p4) c4_B2a_sub_98_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩) (by decide +kernel) c4_B2a_sub_98_p6 c4_B2a_sub_98_p7) c4_B2a_sub_98_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩) (by decide +kernel) c4_B2a_sub_98_p9 c4_B2a_sub_98_p10) c4_B2a_sub_98_p11)))

private theorem c4_B2a_sub_99_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12711897 12711897) (.lf 13354911 14476977)) (.spT (.lf 12702361 12702361) (.lf 13354911 14463922))) (.lf 19226483 19226483)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_99_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12692853 12692853) (.lf 13341869 14454468)) (.spT (.lf 12683373 12683373) (.lf 13335348 14441426))) (.lf 19209525 19209525)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_99_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24441970 24441970) (.lf 25768443 27942342)) (.spT (.lf 24426657 24426657) (.lf 25755867 27929766))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_99_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12673919 12673919) (.lf 13328852 14431920)) (.spT (.lf 12664492 12664492) (.lf 13315823 14418891))) (.lf 19192691 19192691)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_99_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12655093 12655093) (.lf 13302794 14408722)) (.spT (.lf 12645720 12645720) (.lf 13302794 14402220))) (.lf 19175980 19175980)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_99_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24411482 24411482) (.lf 25743303 27919199)) (.spT (.lf 24396442 24396442) (.lf 25730739 27894072))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_99_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12636374 12636374) (.lf 13296343 14394137)) (.spT (.lf 12627054 12627054) (.lf 13283339 14381133))) (.lf 19159392 19159392)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_99_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12617761 12617761) (.lf 13280038 14378793)) (.spT (.lf 12608495 12608495) (.lf 13267107 14359396))) (.lf 19142926 19142926)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_99_p8 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24381537 24381537) (.lf 25711229 27873799)) (.spT (.lf 24366766 24366766) (.lf 25711229 27861220))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_99_p9 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12599255 12599255) (.lf 13260423 14355542)) (.spT (.lf 12590041 12590041) (.lf 13247448 14342567))) (.lf 19126580 19126580)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_99_p10 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12580853 12580853) (.lf 13250692 14335105)) (.spT (.lf 12571691 12571691) (.lf 13237790 14322203))) (.lf 19110354 19110354)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_99_p11 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24352128 24352128) (.lf 25686120 27838144)) (.spT (.lf 24337623 24337623) (.lf 25686120 27825577))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_99 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12711897 12711897) (.lf 13354911 14476977)) (.spT (.lf 12702361 12702361) (.lf 13354911 14463922))) (.lf 19226483 19226483)) (.spT (.spC (.spT (.lf 12692853 12692853) (.lf 13341869 14454468)) (.spT (.lf 12683373 12683373) (.lf 13335348 14441426))) (.lf 19209525 19209525))) (.spC (.spT (.lf 24441970 24441970) (.lf 25768443 27942342)) (.spT (.lf 24426657 24426657) (.lf 25755867 27929766)))) (.spT (.spC (.spT (.spC (.spT (.lf 12673919 12673919) (.lf 13328852 14431920)) (.spT (.lf 12664492 12664492) (.lf 13315823 14418891))) (.lf 19192691 19192691)) (.spT (.spC (.spT (.lf 12655093 12655093) (.lf 13302794 14408722)) (.spT (.lf 12645720 12645720) (.lf 13302794 14402220))) (.lf 19175980 19175980))) (.spC (.spT (.lf 24411482 24411482) (.lf 25743303 27919199)) (.spT (.lf 24396442 24396442) (.lf 25730739 27894072))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12636374 12636374) (.lf 13296343 14394137)) (.spT (.lf 12627054 12627054) (.lf 13283339 14381133))) (.lf 19159392 19159392)) (.spT (.spC (.spT (.lf 12617761 12617761) (.lf 13280038 14378793)) (.spT (.lf 12608495 12608495) (.lf 13267107 14359396))) (.lf 19142926 19142926))) (.spC (.spT (.lf 24381537 24381537) (.lf 25711229 27873799)) (.spT (.lf 24366766 24366766) (.lf 25711229 27861220)))) (.spT (.spC (.spT (.spC (.spT (.lf 12599255 12599255) (.lf 13260423 14355542)) (.spT (.lf 12590041 12590041) (.lf 13247448 14342567))) (.lf 19126580 19126580)) (.spT (.spC (.spT (.lf 12580853 12580853) (.lf 13250692 14335105)) (.spT (.lf 12571691 12571691) (.lf 13237790 14322203))) (.lf 19110354 19110354))) (.spC (.spT (.lf 24352128 24352128) (.lf 25686120 27838144)) (.spT (.lf 24337623 24337623) (.lf 25686120 27825577)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩) (by decide +kernel) c4_B2a_sub_99_p0 c4_B2a_sub_99_p1) c4_B2a_sub_99_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩) (by decide +kernel) c4_B2a_sub_99_p3 c4_B2a_sub_99_p4) c4_B2a_sub_99_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩) (by decide +kernel) c4_B2a_sub_99_p6 c4_B2a_sub_99_p7) c4_B2a_sub_99_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩) (by decide +kernel) c4_B2a_sub_99_p9 c4_B2a_sub_99_p10) c4_B2a_sub_99_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13032112 13032112) (.lf 13641383 14812260)) (.spT (.lf 13021643 13021643) (.lf 13628113 14798990))) (.lf 19515528 19515528)) (.spT (.spC (.spT (.lf 13011206 13011206) (.lf 13628061 14791288)) (.spT (.lf 13000799 13000799) (.lf 13601547 14778031))) (.lf 19496446 19496446))) (.spC (.spT (.lf 24706452 24706452) (.lf 25977328 28250202)) (.spT (.lf 24688804 24688804) (.lf 25951972 28224846)))) (.spT (.spC (.spT (.spC (.spT (.lf 12990423 12990423) (.lf 13614769 14789691)) (.spT (.lf 12980078 12980078) (.lf 13588281 14763203))) (.lf 19477504 19477504)) (.spT (.spC (.spT (.lf 12969763 12969763) (.lf 13588203 14754870)) (.spT (.lf 12959479 12959479) (.lf 13581591 14741646))) (.lf 19458701 19458701))) (.spC (.spT (.lf 24671310 24671310) (.lf 25951972 28207358)) (.spT (.lf 24653969 24653969) (.lf 25926653 28182039))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12949224 12949224) (.lf 13568386 14732171)) (.spT (.lf 12939000 12939000) (.lf 13561777 14712344))) (.lf 19440037 19440037)) (.spT (.spC (.spT (.lf 12928806 12928806) (.lf 13548520 14703436)) (.spT (.lf 12918642 12918642) (.lf 13541917 14696834))) (.lf 19421511 19421511))) (.spC (.spT (.lf 24636780 24636780) (.lf 25914011 28171172)) (.spT (.lf 24619743 24619743) (.lf 25901371 28145890)))) (.spT (.spC (.spT (.spC (.spT (.lf 12908508 12908508) (.lf 13532110 14686940)) (.spT (.lf 12898403 12898403) (.lf 13525519 14673758))) (.lf 19403120 19403120)) (.spT (.spC (.spT (.lf 12888328 12888328) (.lf 13512349 14659598)) (.spT (.lf 12878282 12878282) (.lf 13505764 14653013))) (.lf 19384865 19384865))) (.spC (.spT (.lf 24602855 24602855) (.lf 25888711 28134977)) (.spT (.lf 24586115 24586115) (.lf 25876089 28109732)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12868266 12868266) (.lf 13499101 14644637)) (.spT (.lf 12858278 12858278) (.lf 13492520 14638056))) (.lf 19366744 19366744)) (.spT (.spC (.spT (.lf 12848320 12848320) (.lf 13479385 14617455)) (.spT (.lf 12838391 12838391) (.lf 13472813 14610883))) (.lf 19348756 19348756))) (.spC (.spT (.lf 24569524 24569524) (.lf 25856688 28086116)) (.spT (.lf 24553078 24553078) (.lf 25844044 28073472)))) (.spT (.spC (.spT (.spC (.spT (.lf 12828491 12828491) (.lf 13459656 14596132)) (.spT (.lf 12818619 12818619) (.lf 13453090 14589566))) (.lf 19330900 19330900)) (.spT (.spC (.spT (.lf 12808776 12808776) (.lf 13446537 14575454)) (.spT (.lf 12798962 12798962) (.lf 13439978 14568895))) (.lf 19313175 19313175))) (.spC (.spT (.lf 24536778 24536778) (.lf 25831474 28050048)) (.spT (.lf 24520623 24520623) (.lf 25831474 28037423))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12789176 12789176) (.lf 13426844 14556595)) (.spT (.lf 12779418 12779418) (.lf 13420291 14543489))) (.lf 19295580 19295580)) (.spT (.spC (.spT (.lf 12769688 12769688) (.lf 13413751 14535954)) (.spT (.lf 12759987 12759987) (.lf 13400658 14522861))) (.lf 19278115 19278115))) (.spC (.spT (.lf 24504610 24504610) (.lf 25818861 28024170)) (.spT (.lf 24488739 24488739) (.lf 25806254 27998957)))) (.spT (.spC (.spT (.spC (.spT (.lf 12750313 12750313) (.lf 13394108 14514728)) (.spT (.lf 12740667 12740667) (.lf 13381028 14501648))) (.lf 19260777 19260777)) (.spT (.spC (.spT (.lf 12731050 12731050) (.lf 13374507 14494124)) (.spT (.lf 12721459 12721459) (.lf 13367973 14481057))) (.lf 19243567 19243567))) (.spC (.spT (.lf 24473010 24473010) (.lf 25793647 27988148)) (.spT (.lf 24457420 24457420) (.lf 25781059 27962971)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12711897 12711897) (.lf 13354911 14476977)) (.spT (.lf 12702361 12702361) (.lf 13354911 14463922))) (.lf 19226483 19226483)) (.spT (.spC (.spT (.lf 12692853 12692853) (.lf 13341869 14454468)) (.spT (.lf 12683373 12683373) (.lf 13335348 14441426))) (.lf 19209525 19209525))) (.spC (.spT (.lf 24441970 24441970) (.lf 25768443 27942342)) (.spT (.lf 24426657 24426657) (.lf 25755867 27929766)))) (.spT (.spC (.spT (.spC (.spT (.lf 12673919 12673919) (.lf 13328852 14431920)) (.spT (.lf 12664492 12664492) (.lf 13315823 14418891))) (.lf 19192691 19192691)) (.spT (.spC (.spT (.lf 12655093 12655093) (.lf 13302794 14408722)) (.spT (.lf 12645720 12645720) (.lf 13302794 14402220))) (.lf 19175980 19175980))) (.spC (.spT (.lf 24411482 24411482) (.lf 25743303 27919199)) (.spT (.lf 24396442 24396442) (.lf 25730739 27894072))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12636374 12636374) (.lf 13296343 14394137)) (.spT (.lf 12627054 12627054) (.lf 13283339 14381133))) (.lf 19159392 19159392)) (.spT (.spC (.spT (.lf 12617761 12617761) (.lf 13280038 14378793)) (.spT (.lf 12608495 12608495) (.lf 13267107 14359396))) (.lf 19142926 19142926))) (.spC (.spT (.lf 24381537 24381537) (.lf 25711229 27873799)) (.spT (.lf 24366766 24366766) (.lf 25711229 27861220)))) (.spT (.spC (.spT (.spC (.spT (.lf 12599255 12599255) (.lf 13260423 14355542)) (.spT (.lf 12590041 12590041) (.lf 13247448 14342567))) (.lf 19126580 19126580)) (.spT (.spC (.spT (.lf 12580853 12580853) (.lf 13250692 14335105)) (.spT (.lf 12571691 12571691) (.lf 13237790 14322203))) (.lf 19110354 19110354))) (.spC (.spT (.lf 24352128 24352128) (.lf 25686120 27838144)) (.spT (.lf 24337623 24337623) (.lf 25686120 27825577)))))) = true) :=
  ⟨c4_B2a_sub_97, c4_B2a_sub_98, c4_B2a_sub_99⟩
