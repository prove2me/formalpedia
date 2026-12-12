-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P06_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:18:55.543062+00:00
-- url     : https://prove2.me/submissions/8d33fc7e-8901-43e8-95ca-74fe44efcf7e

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

private theorem c4_B0b_sub_103_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10400199 10400199) (.lf 12895968 12895968)) (.spT (.lf 10385270 10385270) (.lf 12880579 12880579))) (.spC (.spT (.lf 15391737 15391737) (.lf 16491219 16783531)) (.spT (.lf 15375889 15375889) (.lf 16475130 16759398)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_103_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10370405 10370405) (.lf 12865262 12865262)) (.spT (.lf 10355606 10355606) (.lf 12850015 12850015))) (.spC (.spT (.lf 15360118 15360118) (.lf 16459072 16751278)) (.spT (.lf 15344424 15344424) (.lf 16443015 16727192)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_103_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21622650 21622650) (.lf 26613728 26613728)) (.spT (.lf 21588842 21588842) (.lf 26578105 26578105))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_103_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10340872 10340872) (.lf 12834839 12834839)) (.spT (.lf 10326202 10326202) (.lf 12819732 12819732))) (.spC (.spT (.lf 15328806 15328806) (.lf 16426953 16713682)) (.spT (.lf 15313263 15313263) (.lf 16410935 16697664)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_103_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10311596 10311596) (.lf 12804695 12804695)) (.spT (.lf 10297053 10297053) (.lf 12789728 12789728))) (.spC (.spT (.lf 15297795 15297795) (.lf 16394901 16681523)) (.spT (.lf 15282402 15282402) (.lf 16378913 16665536)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_103_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21555395 21555395) (.lf 26542891 26542891)) (.spT (.lf 21522305 21522305) (.lf 26508078 26508078))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_103_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10282574 10282574) (.lf 12774828 12774828)) (.spT (.lf 10268157 10268157) (.lf 12759997 12759997))) (.spC (.spT (.lf 15267083 15267083) (.lf 16369249 16646884)) (.spT (.lf 15251838 15251838) (.lf 16353248 16630882)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_103_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10253802 10253802) (.lf 12745234 12745234)) (.spT (.lf 10239510 10239510) (.lf 12730538 12730538))) (.spC (.spT (.lf 15236666 15236666) (.lf 16334144 16620892)) (.spT (.lf 15221566 15221566) (.lf 16318201 16604949)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_103_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21489568 21489568) (.lf 26473662 26473662)) (.spT (.lf 21457180 21457180) (.lf 26439638 26439638))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_103_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10225279 10225279) (.lf 12715909 12715909)) (.spT (.lf 10211109 10211109) (.lf 12701346 12701346))) (.spC (.spT (.lf 15206539 15206539) (.lf 16305443 16594959)) (.spT (.lf 15191584 15191584) (.lf 16289512 16579028)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_103_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10197000 10197000) (.lf 12686850 12686850)) (.spT (.lf 10182951 10182951) (.lf 12672419 12672419))) (.spC (.spT (.lf 15176700 15176700) (.lf 16273565 16562982)) (.spT (.lf 15161887 15161887) (.lf 16257665 16547082)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_103_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21425135 21425135) (.lf 26406002 26406002)) (.spT (.lf 21393431 21393431) (.lf 26372747 26372747))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_103 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10400199 10400199) (.lf 12895968 12895968)) (.spT (.lf 10385270 10385270) (.lf 12880579 12880579))) (.spC (.spT (.lf 15391737 15391737) (.lf 16491219 16783531)) (.spT (.lf 15375889 15375889) (.lf 16475130 16759398)))) (.spT (.spC (.spT (.lf 10370405 10370405) (.lf 12865262 12865262)) (.spT (.lf 10355606 10355606) (.lf 12850015 12850015))) (.spC (.spT (.lf 15360118 15360118) (.lf 16459072 16751278)) (.spT (.lf 15344424 15344424) (.lf 16443015 16727192))))) (.spC (.spT (.lf 21622650 21622650) (.lf 26613728 26613728)) (.spT (.lf 21588842 21588842) (.lf 26578105 26578105)))) (.spT (.spC (.spT (.spC (.spT (.lf 10340872 10340872) (.lf 12834839 12834839)) (.spT (.lf 10326202 10326202) (.lf 12819732 12819732))) (.spC (.spT (.lf 15328806 15328806) (.lf 16426953 16713682)) (.spT (.lf 15313263 15313263) (.lf 16410935 16697664)))) (.spT (.spC (.spT (.lf 10311596 10311596) (.lf 12804695 12804695)) (.spT (.lf 10297053 10297053) (.lf 12789728 12789728))) (.spC (.spT (.lf 15297795 15297795) (.lf 16394901 16681523)) (.spT (.lf 15282402 15282402) (.lf 16378913 16665536))))) (.spC (.spT (.lf 21555395 21555395) (.lf 26542891 26542891)) (.spT (.lf 21522305 21522305) (.lf 26508078 26508078))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10282574 10282574) (.lf 12774828 12774828)) (.spT (.lf 10268157 10268157) (.lf 12759997 12759997))) (.spC (.spT (.lf 15267083 15267083) (.lf 16369249 16646884)) (.spT (.lf 15251838 15251838) (.lf 16353248 16630882)))) (.spT (.spC (.spT (.lf 10253802 10253802) (.lf 12745234 12745234)) (.spT (.lf 10239510 10239510) (.lf 12730538 12730538))) (.spC (.spT (.lf 15236666 15236666) (.lf 16334144 16620892)) (.spT (.lf 15221566 15221566) (.lf 16318201 16604949))))) (.spC (.spT (.lf 21489568 21489568) (.lf 26473662 26473662)) (.spT (.lf 21457180 21457180) (.lf 26439638 26439638)))) (.spT (.spC (.spT (.spC (.spT (.lf 10225279 10225279) (.lf 12715909 12715909)) (.spT (.lf 10211109 10211109) (.lf 12701346 12701346))) (.spC (.spT (.lf 15206539 15206539) (.lf 16305443 16594959)) (.spT (.lf 15191584 15191584) (.lf 16289512 16579028)))) (.spT (.spC (.spT (.lf 10197000 10197000) (.lf 12686850 12686850)) (.spT (.lf 10182951 10182951) (.lf 12672419 12672419))) (.spC (.spT (.lf 15176700 15176700) (.lf 16273565 16562982)) (.spT (.lf 15161887 15161887) (.lf 16257665 16547082))))) (.spC (.spT (.lf 21425135 21425135) (.lf 26406002 26406002)) (.spT (.lf 21393431 21393431) (.lf 26372747 26372747)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩) (by decide +kernel) c4_B0b_sub_103_p0 c4_B0b_sub_103_p1) c4_B0b_sub_103_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩) (by decide +kernel) c4_B0b_sub_103_p3 c4_B0b_sub_103_p4) c4_B0b_sub_103_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩) (by decide +kernel) c4_B0b_sub_103_p6 c4_B0b_sub_103_p7) c4_B0b_sub_103_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩) (by decide +kernel) c4_B0b_sub_103_p9 c4_B0b_sub_103_p10) c4_B0b_sub_103_p11)))

private theorem c4_B0b_sub_104_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10168963 10168963) (.lf 12658054 12658054)) (.spT (.lf 10155034 10155034) (.lf 12643753 12643753))) (.spC (.spT (.lf 15147145 15147145) (.lf 16242954 16532760)) (.spT (.lf 15132472 15132472) (.lf 16227084 16516890)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_104_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10141164 10141164) (.lf 12629517 12629517)) (.spT (.lf 10127353 10127353) (.lf 12615345 12615345))) (.spC (.spT (.lf 15117870 15117870) (.lf 16219284 16504143)) (.spT (.lf 15103336 15103336) (.lf 16203453 16488312)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_104_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21362061 21362061) (.lf 26339871 26339871)) (.spT (.lf 21331024 21331024) (.lf 26307367 26307367))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_104_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10113601 10113601) (.lf 12601236 12601236)) (.spT (.lf 10099907 10099907) (.lf 12587191 12587191))) (.spC (.spT (.lf 15088872 15088872) (.lf 16186515 16473717)) (.spT (.lf 15074475 15074475) (.lf 16170716 16457918)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_104_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10086270 10086270) (.lf 12573209 12573209)) (.spT (.lf 10072692 10072692) (.lf 12559289 12559289))) (.spC (.spT (.lf 15060147 15060147) (.lf 16154808 16441905)) (.spT (.lf 15045886 15045886) (.lf 16146924 16434021)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_104_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21300313 21300313) (.lf 26275231 26275231)) (.spT (.lf 21269926 21269926) (.lf 26243460 26243460))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_104_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10059170 10059170) (.lf 12545431 12545431)) (.spT (.lf 10045705 10045705) (.lf 12531635 12531635))) (.spC (.spT (.lf 15031692 15031692) (.lf 16132358 16419501)) (.spT (.lf 15017565 15017565) (.lf 16116619 16403762)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_104_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10032297 10032297) (.lf 12517901 12517901)) (.spT (.lf 10018945 10018945) (.lf 12504227 12504227))) (.spC (.spT (.lf 15003505 15003505) (.lf 16100911 16387950)) (.spT (.lf 14989510 14989510) (.lf 16085202 16372242)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_104_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21239858 21239858) (.lf 26212048 26212048)) (.spT (.lf 21210105 21210105) (.lf 26180991 26180991))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_104_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10005648 10005648) (.lf 12490614 12490614)) (.spT (.lf 9992407 9992407) (.lf 12477062 12477062))) (.spC (.spT (.lf 14975580 14975580) (.lf 16069487 16356729)) (.spT (.lf 14961716 14961716) (.lf 16061648 16348891)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_104_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9979221 9979221) (.lf 12463569 12463569)) (.spT (.lf 9966090 9966090) (.lf 12450136 12450136))) (.spC (.spT (.lf 14947917 14947917) (.lf 16041175 16328315)) (.spT (.lf 14934182 14934182) (.lf 16033339 16320478)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_104_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21180665 21180665) (.lf 26150284 26150284)) (.spT (.lf 21151532 21151532) (.lf 26119925 26119925))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_104 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10168963 10168963) (.lf 12658054 12658054)) (.spT (.lf 10155034 10155034) (.lf 12643753 12643753))) (.spC (.spT (.lf 15147145 15147145) (.lf 16242954 16532760)) (.spT (.lf 15132472 15132472) (.lf 16227084 16516890)))) (.spT (.spC (.spT (.lf 10141164 10141164) (.lf 12629517 12629517)) (.spT (.lf 10127353 10127353) (.lf 12615345 12615345))) (.spC (.spT (.lf 15117870 15117870) (.lf 16219284 16504143)) (.spT (.lf 15103336 15103336) (.lf 16203453 16488312))))) (.spC (.spT (.lf 21362061 21362061) (.lf 26339871 26339871)) (.spT (.lf 21331024 21331024) (.lf 26307367 26307367)))) (.spT (.spC (.spT (.spC (.spT (.lf 10113601 10113601) (.lf 12601236 12601236)) (.spT (.lf 10099907 10099907) (.lf 12587191 12587191))) (.spC (.spT (.lf 15088872 15088872) (.lf 16186515 16473717)) (.spT (.lf 15074475 15074475) (.lf 16170716 16457918)))) (.spT (.spC (.spT (.lf 10086270 10086270) (.lf 12573209 12573209)) (.spT (.lf 10072692 10072692) (.lf 12559289 12559289))) (.spC (.spT (.lf 15060147 15060147) (.lf 16154808 16441905)) (.spT (.lf 15045886 15045886) (.lf 16146924 16434021))))) (.spC (.spT (.lf 21300313 21300313) (.lf 26275231 26275231)) (.spT (.lf 21269926 21269926) (.lf 26243460 26243460))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10059170 10059170) (.lf 12545431 12545431)) (.spT (.lf 10045705 10045705) (.lf 12531635 12531635))) (.spC (.spT (.lf 15031692 15031692) (.lf 16132358 16419501)) (.spT (.lf 15017565 15017565) (.lf 16116619 16403762)))) (.spT (.spC (.spT (.lf 10032297 10032297) (.lf 12517901 12517901)) (.spT (.lf 10018945 10018945) (.lf 12504227 12504227))) (.spC (.spT (.lf 15003505 15003505) (.lf 16100911 16387950)) (.spT (.lf 14989510 14989510) (.lf 16085202 16372242))))) (.spC (.spT (.lf 21239858 21239858) (.lf 26212048 26212048)) (.spT (.lf 21210105 21210105) (.lf 26180991 26180991)))) (.spT (.spC (.spT (.spC (.spT (.lf 10005648 10005648) (.lf 12490614 12490614)) (.spT (.lf 9992407 9992407) (.lf 12477062 12477062))) (.spC (.spT (.lf 14975580 14975580) (.lf 16069487 16356729)) (.spT (.lf 14961716 14961716) (.lf 16061648 16348891)))) (.spT (.spC (.spT (.lf 9979221 9979221) (.lf 12463569 12463569)) (.spT (.lf 9966090 9966090) (.lf 12450136 12450136))) (.spC (.spT (.lf 14947917 14947917) (.lf 16041175 16328315)) (.spT (.lf 14934182 14934182) (.lf 16033339 16320478))))) (.spC (.spT (.lf 21180665 21180665) (.lf 26150284 26150284)) (.spT (.lf 21151532 21151532) (.lf 26119925 26119925)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩) (by decide +kernel) c4_B0b_sub_104_p0 c4_B0b_sub_104_p1) c4_B0b_sub_104_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩) (by decide +kernel) c4_B0b_sub_104_p3 c4_B0b_sub_104_p4) c4_B0b_sub_104_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩) (by decide +kernel) c4_B0b_sub_104_p6 c4_B0b_sub_104_p7) c4_B0b_sub_104_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩) (by decide +kernel) c4_B0b_sub_104_p9 c4_B0b_sub_104_p10) c4_B0b_sub_104_p11)))

private theorem c4_B0b_sub_105_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9953013 9953013) (.lf 12436762 12436762)) (.spT (.lf 9939990 9939990) (.lf 12423447 12423447))) (.spC (.spT (.lf 14920511 14920511) (.lf 16017796 16304952)) (.spT (.lf 14906903 14906903) (.lf 16002161 16289317)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_105_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9927021 9927021) (.lf 12410190 12410190)) (.spT (.lf 9914106 9914106) (.lf 12396991 12396991))) (.spC (.spT (.lf 14893359 14893359) (.lf 15989490 16277226)) (.spT (.lf 14879877 14879877) (.lf 15973860 16261596)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_105_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21122704 21122704) (.lf 26089908 26089908)) (.spT (.lf 21094176 21094176) (.lf 26060229 26060229))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_105_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9901244 9901244) (.lf 12383851 12383851)) (.spT (.lf 9888434 9888434) (.lf 12370767 12370767))) (.spC (.spT (.lf 14866458 14866458) (.lf 15966114 16249157)) (.spT (.lf 14853101 14853101) (.lf 15950514 16233558)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_105_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9875677 9875677) (.lf 12357741 12357741)) (.spT (.lf 9862973 9862973) (.lf 12344772 12344772))) (.spC (.spT (.lf 14839805 14839805) (.lf 15931935 16219061)) (.spT (.lf 14826571 14826571) (.lf 15924159 16203510)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_105_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21065945 21065945) (.lf 26030884 26030884)) (.spT (.lf 21038008 21038008) (.lf 26001870 26001870))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_105_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9850320 9850320) (.lf 12331859 12331859)) (.spT (.lf 9837719 9837719) (.lf 12319002 12319002))) (.spC (.spT (.lf 14813398 14813398) (.lf 15911668 16193627)) (.spT (.lf 14800286 14800286) (.lf 15896129 16178088)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_105_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9825169 9825169) (.lf 12306201 12306201)) (.spT (.lf 9812670 9812670) (.lf 12293456 12293456))) (.spC (.spT (.lf 14787234 14787234) (.lf 15880529 16162396)) (.spT (.lf 14774241 14774241) (.lf 15872775 16154642)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_105_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21010362 21010362) (.lf 25973183 25973183)) (.spT (.lf 20983001 20983001) (.lf 25944819 25944819))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_105_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9800222 9800222) (.lf 12280765 12280765)) (.spT (.lf 9787824 9787824) (.lf 12268130 12268130))) (.spC (.spT (.lf 14761309 14761309) (.lf 15857309 16136970)) (.spT (.lf 14748435 14748435) (.lf 15849566 16129227)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_105_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9775476 9775476) (.lf 12255548 12255548)) (.spT (.lf 9763178 9763178) (.lf 12243021 12243021))) (.spC (.spT (.lf 14735621 14735621) (.lf 15833974 16112312)) (.spT (.lf 14722865 14722865) (.lf 15818519 16096857)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_105_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20955925 20955925) (.lf 25916773 25916773)) (.spT (.lf 20929128 20929128) (.lf 25889043 25889043))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_105 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9953013 9953013) (.lf 12436762 12436762)) (.spT (.lf 9939990 9939990) (.lf 12423447 12423447))) (.spC (.spT (.lf 14920511 14920511) (.lf 16017796 16304952)) (.spT (.lf 14906903 14906903) (.lf 16002161 16289317)))) (.spT (.spC (.spT (.lf 9927021 9927021) (.lf 12410190 12410190)) (.spT (.lf 9914106 9914106) (.lf 12396991 12396991))) (.spC (.spT (.lf 14893359 14893359) (.lf 15989490 16277226)) (.spT (.lf 14879877 14879877) (.lf 15973860 16261596))))) (.spC (.spT (.lf 21122704 21122704) (.lf 26089908 26089908)) (.spT (.lf 21094176 21094176) (.lf 26060229 26060229)))) (.spT (.spC (.spT (.spC (.spT (.lf 9901244 9901244) (.lf 12383851 12383851)) (.spT (.lf 9888434 9888434) (.lf 12370767 12370767))) (.spC (.spT (.lf 14866458 14866458) (.lf 15966114 16249157)) (.spT (.lf 14853101 14853101) (.lf 15950514 16233558)))) (.spT (.spC (.spT (.lf 9875677 9875677) (.lf 12357741 12357741)) (.spT (.lf 9862973 9862973) (.lf 12344772 12344772))) (.spC (.spT (.lf 14839805 14839805) (.lf 15931935 16219061)) (.spT (.lf 14826571 14826571) (.lf 15924159 16203510))))) (.spC (.spT (.lf 21065945 21065945) (.lf 26030884 26030884)) (.spT (.lf 21038008 21038008) (.lf 26001870 26001870))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9850320 9850320) (.lf 12331859 12331859)) (.spT (.lf 9837719 9837719) (.lf 12319002 12319002))) (.spC (.spT (.lf 14813398 14813398) (.lf 15911668 16193627)) (.spT (.lf 14800286 14800286) (.lf 15896129 16178088)))) (.spT (.spC (.spT (.lf 9825169 9825169) (.lf 12306201 12306201)) (.spT (.lf 9812670 9812670) (.lf 12293456 12293456))) (.spC (.spT (.lf 14787234 14787234) (.lf 15880529 16162396)) (.spT (.lf 14774241 14774241) (.lf 15872775 16154642))))) (.spC (.spT (.lf 21010362 21010362) (.lf 25973183 25973183)) (.spT (.lf 20983001 20983001) (.lf 25944819 25944819)))) (.spT (.spC (.spT (.spC (.spT (.lf 9800222 9800222) (.lf 12280765 12280765)) (.spT (.lf 9787824 9787824) (.lf 12268130 12268130))) (.spC (.spT (.lf 14761309 14761309) (.lf 15857309 16136970)) (.spT (.lf 14748435 14748435) (.lf 15849566 16129227)))) (.spT (.spC (.spT (.lf 9775476 9775476) (.lf 12255548 12255548)) (.spT (.lf 9763178 9763178) (.lf 12243021 12243021))) (.spC (.spT (.lf 14735621 14735621) (.lf 15833974 16112312)) (.spT (.lf 14722865 14722865) (.lf 15818519 16096857))))) (.spC (.spT (.lf 20955925 20955925) (.lf 25916773 25916773)) (.spT (.lf 20929128 20929128) (.lf 25889043 25889043)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩) (by decide +kernel) c4_B0b_sub_105_p0 c4_B0b_sub_105_p1) c4_B0b_sub_105_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩) (by decide +kernel) c4_B0b_sub_105_p3 c4_B0b_sub_105_p4) c4_B0b_sub_105_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩) (by decide +kernel) c4_B0b_sub_105_p6 c4_B0b_sub_105_p7) c4_B0b_sub_105_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩) (by decide +kernel) c4_B0b_sub_105_p9 c4_B0b_sub_105_p10) c4_B0b_sub_105_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10400199 10400199) (.lf 12895968 12895968)) (.spT (.lf 10385270 10385270) (.lf 12880579 12880579))) (.spC (.spT (.lf 15391737 15391737) (.lf 16491219 16783531)) (.spT (.lf 15375889 15375889) (.lf 16475130 16759398)))) (.spT (.spC (.spT (.lf 10370405 10370405) (.lf 12865262 12865262)) (.spT (.lf 10355606 10355606) (.lf 12850015 12850015))) (.spC (.spT (.lf 15360118 15360118) (.lf 16459072 16751278)) (.spT (.lf 15344424 15344424) (.lf 16443015 16727192))))) (.spC (.spT (.lf 21622650 21622650) (.lf 26613728 26613728)) (.spT (.lf 21588842 21588842) (.lf 26578105 26578105)))) (.spT (.spC (.spT (.spC (.spT (.lf 10340872 10340872) (.lf 12834839 12834839)) (.spT (.lf 10326202 10326202) (.lf 12819732 12819732))) (.spC (.spT (.lf 15328806 15328806) (.lf 16426953 16713682)) (.spT (.lf 15313263 15313263) (.lf 16410935 16697664)))) (.spT (.spC (.spT (.lf 10311596 10311596) (.lf 12804695 12804695)) (.spT (.lf 10297053 10297053) (.lf 12789728 12789728))) (.spC (.spT (.lf 15297795 15297795) (.lf 16394901 16681523)) (.spT (.lf 15282402 15282402) (.lf 16378913 16665536))))) (.spC (.spT (.lf 21555395 21555395) (.lf 26542891 26542891)) (.spT (.lf 21522305 21522305) (.lf 26508078 26508078))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10282574 10282574) (.lf 12774828 12774828)) (.spT (.lf 10268157 10268157) (.lf 12759997 12759997))) (.spC (.spT (.lf 15267083 15267083) (.lf 16369249 16646884)) (.spT (.lf 15251838 15251838) (.lf 16353248 16630882)))) (.spT (.spC (.spT (.lf 10253802 10253802) (.lf 12745234 12745234)) (.spT (.lf 10239510 10239510) (.lf 12730538 12730538))) (.spC (.spT (.lf 15236666 15236666) (.lf 16334144 16620892)) (.spT (.lf 15221566 15221566) (.lf 16318201 16604949))))) (.spC (.spT (.lf 21489568 21489568) (.lf 26473662 26473662)) (.spT (.lf 21457180 21457180) (.lf 26439638 26439638)))) (.spT (.spC (.spT (.spC (.spT (.lf 10225279 10225279) (.lf 12715909 12715909)) (.spT (.lf 10211109 10211109) (.lf 12701346 12701346))) (.spC (.spT (.lf 15206539 15206539) (.lf 16305443 16594959)) (.spT (.lf 15191584 15191584) (.lf 16289512 16579028)))) (.spT (.spC (.spT (.lf 10197000 10197000) (.lf 12686850 12686850)) (.spT (.lf 10182951 10182951) (.lf 12672419 12672419))) (.spC (.spT (.lf 15176700 15176700) (.lf 16273565 16562982)) (.spT (.lf 15161887 15161887) (.lf 16257665 16547082))))) (.spC (.spT (.lf 21425135 21425135) (.lf 26406002 26406002)) (.spT (.lf 21393431 21393431) (.lf 26372747 26372747)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10168963 10168963) (.lf 12658054 12658054)) (.spT (.lf 10155034 10155034) (.lf 12643753 12643753))) (.spC (.spT (.lf 15147145 15147145) (.lf 16242954 16532760)) (.spT (.lf 15132472 15132472) (.lf 16227084 16516890)))) (.spT (.spC (.spT (.lf 10141164 10141164) (.lf 12629517 12629517)) (.spT (.lf 10127353 10127353) (.lf 12615345 12615345))) (.spC (.spT (.lf 15117870 15117870) (.lf 16219284 16504143)) (.spT (.lf 15103336 15103336) (.lf 16203453 16488312))))) (.spC (.spT (.lf 21362061 21362061) (.lf 26339871 26339871)) (.spT (.lf 21331024 21331024) (.lf 26307367 26307367)))) (.spT (.spC (.spT (.spC (.spT (.lf 10113601 10113601) (.lf 12601236 12601236)) (.spT (.lf 10099907 10099907) (.lf 12587191 12587191))) (.spC (.spT (.lf 15088872 15088872) (.lf 16186515 16473717)) (.spT (.lf 15074475 15074475) (.lf 16170716 16457918)))) (.spT (.spC (.spT (.lf 10086270 10086270) (.lf 12573209 12573209)) (.spT (.lf 10072692 10072692) (.lf 12559289 12559289))) (.spC (.spT (.lf 15060147 15060147) (.lf 16154808 16441905)) (.spT (.lf 15045886 15045886) (.lf 16146924 16434021))))) (.spC (.spT (.lf 21300313 21300313) (.lf 26275231 26275231)) (.spT (.lf 21269926 21269926) (.lf 26243460 26243460))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10059170 10059170) (.lf 12545431 12545431)) (.spT (.lf 10045705 10045705) (.lf 12531635 12531635))) (.spC (.spT (.lf 15031692 15031692) (.lf 16132358 16419501)) (.spT (.lf 15017565 15017565) (.lf 16116619 16403762)))) (.spT (.spC (.spT (.lf 10032297 10032297) (.lf 12517901 12517901)) (.spT (.lf 10018945 10018945) (.lf 12504227 12504227))) (.spC (.spT (.lf 15003505 15003505) (.lf 16100911 16387950)) (.spT (.lf 14989510 14989510) (.lf 16085202 16372242))))) (.spC (.spT (.lf 21239858 21239858) (.lf 26212048 26212048)) (.spT (.lf 21210105 21210105) (.lf 26180991 26180991)))) (.spT (.spC (.spT (.spC (.spT (.lf 10005648 10005648) (.lf 12490614 12490614)) (.spT (.lf 9992407 9992407) (.lf 12477062 12477062))) (.spC (.spT (.lf 14975580 14975580) (.lf 16069487 16356729)) (.spT (.lf 14961716 14961716) (.lf 16061648 16348891)))) (.spT (.spC (.spT (.lf 9979221 9979221) (.lf 12463569 12463569)) (.spT (.lf 9966090 9966090) (.lf 12450136 12450136))) (.spC (.spT (.lf 14947917 14947917) (.lf 16041175 16328315)) (.spT (.lf 14934182 14934182) (.lf 16033339 16320478))))) (.spC (.spT (.lf 21180665 21180665) (.lf 26150284 26150284)) (.spT (.lf 21151532 21151532) (.lf 26119925 26119925)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9953013 9953013) (.lf 12436762 12436762)) (.spT (.lf 9939990 9939990) (.lf 12423447 12423447))) (.spC (.spT (.lf 14920511 14920511) (.lf 16017796 16304952)) (.spT (.lf 14906903 14906903) (.lf 16002161 16289317)))) (.spT (.spC (.spT (.lf 9927021 9927021) (.lf 12410190 12410190)) (.spT (.lf 9914106 9914106) (.lf 12396991 12396991))) (.spC (.spT (.lf 14893359 14893359) (.lf 15989490 16277226)) (.spT (.lf 14879877 14879877) (.lf 15973860 16261596))))) (.spC (.spT (.lf 21122704 21122704) (.lf 26089908 26089908)) (.spT (.lf 21094176 21094176) (.lf 26060229 26060229)))) (.spT (.spC (.spT (.spC (.spT (.lf 9901244 9901244) (.lf 12383851 12383851)) (.spT (.lf 9888434 9888434) (.lf 12370767 12370767))) (.spC (.spT (.lf 14866458 14866458) (.lf 15966114 16249157)) (.spT (.lf 14853101 14853101) (.lf 15950514 16233558)))) (.spT (.spC (.spT (.lf 9875677 9875677) (.lf 12357741 12357741)) (.spT (.lf 9862973 9862973) (.lf 12344772 12344772))) (.spC (.spT (.lf 14839805 14839805) (.lf 15931935 16219061)) (.spT (.lf 14826571 14826571) (.lf 15924159 16203510))))) (.spC (.spT (.lf 21065945 21065945) (.lf 26030884 26030884)) (.spT (.lf 21038008 21038008) (.lf 26001870 26001870))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9850320 9850320) (.lf 12331859 12331859)) (.spT (.lf 9837719 9837719) (.lf 12319002 12319002))) (.spC (.spT (.lf 14813398 14813398) (.lf 15911668 16193627)) (.spT (.lf 14800286 14800286) (.lf 15896129 16178088)))) (.spT (.spC (.spT (.lf 9825169 9825169) (.lf 12306201 12306201)) (.spT (.lf 9812670 9812670) (.lf 12293456 12293456))) (.spC (.spT (.lf 14787234 14787234) (.lf 15880529 16162396)) (.spT (.lf 14774241 14774241) (.lf 15872775 16154642))))) (.spC (.spT (.lf 21010362 21010362) (.lf 25973183 25973183)) (.spT (.lf 20983001 20983001) (.lf 25944819 25944819)))) (.spT (.spC (.spT (.spC (.spT (.lf 9800222 9800222) (.lf 12280765 12280765)) (.spT (.lf 9787824 9787824) (.lf 12268130 12268130))) (.spC (.spT (.lf 14761309 14761309) (.lf 15857309 16136970)) (.spT (.lf 14748435 14748435) (.lf 15849566 16129227)))) (.spT (.spC (.spT (.lf 9775476 9775476) (.lf 12255548 12255548)) (.spT (.lf 9763178 9763178) (.lf 12243021 12243021))) (.spC (.spT (.lf 14735621 14735621) (.lf 15833974 16112312)) (.spT (.lf 14722865 14722865) (.lf 15818519 16096857))))) (.spC (.spT (.lf 20955925 20955925) (.lf 25916773 25916773)) (.spT (.lf 20929128 20929128) (.lf 25889043 25889043)))))) = true) :=
  ⟨c4_B0b_sub_103, c4_B0b_sub_104, c4_B0b_sub_105⟩
