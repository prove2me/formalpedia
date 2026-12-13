-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:32:18.26503+00:00
-- url     : https://prove2.me/submissions/6ddf80fb-36ec-4298-9df6-77e381da42a1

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_22_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9529233 9529233) (.lf 10458195 10797516)) (.spT (.lf 9512747 9512747) (.lf 10442891 10777110))) (.lf 15015073 15015073)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_22_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9496334 9496334) (.lf 10427556 10762007)) (.spT (.lf 9479993 9479993) (.lf 10412296 10746747))) (.lf 14984948 14984948)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_22_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19410347 19410347) (.lf 21234612 21976163)) (.spT (.lf 19382382 19382382) (.lf 21213905 21955456))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_22_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9463724 9463724) (.lf 10395245 10731487)) (.spT (.lf 9447527 9447527) (.lf 10380018 10716260))) (.lf 14955106 14955106)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_22_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9431401 9431401) (.lf 10365627 10696997)) (.spT (.lf 9415345 9415345) (.lf 10350473 10681843))) (.lf 14925546 14925546)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_22_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19354698 19354698) (.lf 21182845 21923908)) (.spT (.lf 19327291 19327291) (.lf 21162199 21903262))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_22_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9399359 9399359) (.lf 10328322 10663371)) (.spT (.lf 9383442 9383442) (.lf 10318246 10648257))) (.lf 14896262 14896262)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_22_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9367595 9367595) (.lf 10303143 10633345)) (.spT (.lf 9351816 9351816) (.lf 10288066 10618267))) (.lf 14867251 14867251)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_22_p8 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19300158 19300158) (.lf 21133082 21875615)) (.spT (.lf 19273295 19273295) (.lf 21112474 21844703))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_22_p9 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9336106 9336106) (.lf 10273743 10601587)) (.spT (.lf 9320463 9320463) (.lf 10258737 10586581))) (.lf 14838510 14838510)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_22_p10 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9304888 9304888) (.lf 10243693 10571690)) (.spT (.lf 9289379 9289379) (.lf 10223724 10551722))) (.lf 14810035 14810035)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_22_p11 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19246697 19246697) (.lf 21083460 21815075)) (.spT (.lf 19220363 19220363) (.lf 21062891 21794506))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_22 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9529233 9529233) (.lf 10458195 10797516)) (.spT (.lf 9512747 9512747) (.lf 10442891 10777110))) (.lf 15015073 15015073)) (.spT (.spC (.spT (.lf 9496334 9496334) (.lf 10427556 10762007)) (.spT (.lf 9479993 9479993) (.lf 10412296 10746747))) (.lf 14984948 14984948))) (.spC (.spT (.lf 19410347 19410347) (.lf 21234612 21976163)) (.spT (.lf 19382382 19382382) (.lf 21213905 21955456)))) (.spT (.spC (.spT (.spC (.spT (.lf 9463724 9463724) (.lf 10395245 10731487)) (.spT (.lf 9447527 9447527) (.lf 10380018 10716260))) (.lf 14955106 14955106)) (.spT (.spC (.spT (.lf 9431401 9431401) (.lf 10365627 10696997)) (.spT (.lf 9415345 9415345) (.lf 10350473 10681843))) (.lf 14925546 14925546))) (.spC (.spT (.lf 19354698 19354698) (.lf 21182845 21923908)) (.spT (.lf 19327291 19327291) (.lf 21162199 21903262))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9399359 9399359) (.lf 10328322 10663371)) (.spT (.lf 9383442 9383442) (.lf 10318246 10648257))) (.lf 14896262 14896262)) (.spT (.spC (.spT (.lf 9367595 9367595) (.lf 10303143 10633345)) (.spT (.lf 9351816 9351816) (.lf 10288066 10618267))) (.lf 14867251 14867251))) (.spC (.spT (.lf 19300158 19300158) (.lf 21133082 21875615)) (.spT (.lf 19273295 19273295) (.lf 21112474 21844703)))) (.spT (.spC (.spT (.spC (.spT (.lf 9336106 9336106) (.lf 10273743 10601587)) (.spT (.lf 9320463 9320463) (.lf 10258737 10586581))) (.lf 14838510 14838510)) (.spT (.spC (.spT (.lf 9304888 9304888) (.lf 10243693 10571690)) (.spT (.lf 9289379 9289379) (.lf 10223724 10551722))) (.lf 14810035 14810035))) (.spC (.spT (.lf 19246697 19246697) (.lf 21083460 21815075)) (.spT (.lf 19220363 19220363) (.lf 21062891 21794506)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩) (by decide +kernel) c4_B0c_sub_22_p0 c4_B0c_sub_22_p1) c4_B0c_sub_22_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩) (by decide +kernel) c4_B0c_sub_22_p3 c4_B0c_sub_22_p4) c4_B0c_sub_22_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩) (by decide +kernel) c4_B0c_sub_22_p6 c4_B0c_sub_22_p7) c4_B0c_sub_22_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩) (by decide +kernel) c4_B0c_sub_22_p9 c4_B0c_sub_22_p10) c4_B0c_sub_22_p11)))

private theorem c4_B0c_sub_23_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9273937 9273937) (.lf 10213697 10544137)) (.spT (.lf 9258561 9258561) (.lf 10193768 10524208))) (.lf 14781822 14781822)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_23_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9243250 9243250) (.lf 10183745 10511960)) (.spT (.lf 9228005 9228005) (.lf 10163875 10492089))) (.lf 14753868 14753868)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_23_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19194287 19194287) (.lf 21042173 21765158)) (.spT (.lf 19168468 19168468) (.lf 21011410 21744649))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_23_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9212824 9212824) (.lf 10154007 10479640)) (.spT (.lf 9197708 9197708) (.lf 10144091 10464766))) (.lf 14726170 14726170)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_23_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9182656 9182656) (.lf 10124172 10446161)) (.spT (.lf 9167667 9167667) (.lf 10109341 10431331))) (.lf 14698725 14698725)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_23_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19142900 19142900) (.lf 20984266 21705301)) (.spT (.lf 19117582 19117582) (.lf 20963754 21695044))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_23_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9152741 9152741) (.lf 10101029 10417737)) (.spT (.lf 9137878 9137878) (.lf 10081282 10407863))) (.lf 14671529 14671529)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_23_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9123077 9123077) (.lf 10071638 10388566)) (.spT (.lf 9108338 9108338) (.lf 10051947 10368876))) (.lf 14644578 14644578)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_23_p8 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19092510 19092510) (.lf 20936386 21665123)) (.spT (.lf 19067680 19067680) (.lf 20915880 21644618))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_23_p9 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9093661 9093661) (.lf 10043421 10363452)) (.spT (.lf 9079045 9079045) (.lf 10023862 10343893))) (.lf 14617870 14617870)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_23_p10 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9064490 9064490) (.lf 10014139 10330045)) (.spT (.lf 9049995 9049995) (.lf 9999499 10315404))) (.lf 14591403 14591403)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_23_p11 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19043090 19043090) (.lf 20892240 21615733)) (.spT (.lf 19018737 19018737) (.lf 20871857 21595351))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_23 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9273937 9273937) (.lf 10213697 10544137)) (.spT (.lf 9258561 9258561) (.lf 10193768 10524208))) (.lf 14781822 14781822)) (.spT (.spC (.spT (.lf 9243250 9243250) (.lf 10183745 10511960)) (.spT (.lf 9228005 9228005) (.lf 10163875 10492089))) (.lf 14753868 14753868))) (.spC (.spT (.lf 19194287 19194287) (.lf 21042173 21765158)) (.spT (.lf 19168468 19168468) (.lf 21011410 21744649)))) (.spT (.spC (.spT (.spC (.spT (.lf 9212824 9212824) (.lf 10154007 10479640)) (.spT (.lf 9197708 9197708) (.lf 10144091 10464766))) (.lf 14726170 14726170)) (.spT (.spC (.spT (.lf 9182656 9182656) (.lf 10124172 10446161)) (.spT (.lf 9167667 9167667) (.lf 10109341 10431331))) (.lf 14698725 14698725))) (.spC (.spT (.lf 19142900 19142900) (.lf 20984266 21705301)) (.spT (.lf 19117582 19117582) (.lf 20963754 21695044))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9152741 9152741) (.lf 10101029 10417737)) (.spT (.lf 9137878 9137878) (.lf 10081282 10407863))) (.lf 14671529 14671529)) (.spT (.spC (.spT (.lf 9123077 9123077) (.lf 10071638 10388566)) (.spT (.lf 9108338 9108338) (.lf 10051947 10368876))) (.lf 14644578 14644578))) (.spC (.spT (.lf 19092510 19092510) (.lf 20936386 21665123)) (.spT (.lf 19067680 19067680) (.lf 20915880 21644618)))) (.spT (.spC (.spT (.spC (.spT (.lf 9093661 9093661) (.lf 10043421 10363452)) (.spT (.lf 9079045 9079045) (.lf 10023862 10343893))) (.lf 14617870 14617870)) (.spT (.spC (.spT (.lf 9064490 9064490) (.lf 10014139 10330045)) (.spT (.lf 9049995 9049995) (.lf 9999499 10315404))) (.lf 14591403 14591403))) (.spC (.spT (.lf 19043090 19043090) (.lf 20892240 21615733)) (.spT (.lf 19018737 19018737) (.lf 20871857 21595351)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩) (by decide +kernel) c4_B0c_sub_23_p0 c4_B0c_sub_23_p1) c4_B0c_sub_23_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩) (by decide +kernel) c4_B0c_sub_23_p3 c4_B0c_sub_23_p4) c4_B0c_sub_23_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩) (by decide +kernel) c4_B0c_sub_23_p6 c4_B0c_sub_23_p7) c4_B0c_sub_23_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩) (by decide +kernel) c4_B0c_sub_23_p9 c4_B0c_sub_23_p10) c4_B0c_sub_23_p11)))

private theorem c4_B0c_sub_24_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9035560 9035560) (.lf 9984804 10301978)) (.spT (.lf 9021184 9021184) (.lf 9970192 10287366))) (.lf 14565171 14565171)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_24_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9006868 9006868) (.lf 9955523 10273993)) (.spT (.lf 8992611 8992611) (.lf 9945811 10259424))) (.lf 14539174 14539174)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_24_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18994617 18994617) (.lf 20845846 21563072)) (.spT (.lf 18970727 18970727) (.lf 20825469 21542695))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_24_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8978412 8978412) (.lf 9927111 10241048)) (.spT (.lf 8964271 8964271) (.lf 9917416 10226506))) (.lf 14513407 14513407)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_24_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8950189 8950189) (.lf 9903475 10216500)) (.spT (.lf 8936163 8936163) (.lf 9888996 10202021))) (.lf 14487869 14487869)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_24_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18947066 18947066) (.lf 20805166 21526247)) (.spT (.lf 18923628 18923628) (.lf 20784839 21495755))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_24_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8922195 8922195) (.lf 9879327 10189312)) (.spT (.lf 8908284 8908284) (.lf 9860069 10174869))) (.lf 14462555 14462555)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_24_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8894428 8894428) (.lf 9850440 10160582)) (.spT (.lf 8880629 8880629) (.lf 9836025 10146166))) (.lf 14437464 14437464)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_24_p8 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18900413 18900413) (.lf 20764575 21474915)) (.spT (.lf 18877417 18877417) (.lf 20744317 21454657))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_24_p9 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8866886 8866886) (.lf 9821621 10132865)) (.spT (.lf 8853198 8853198) (.lf 9807241 10118485))) (.lf 14412592 14412592)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_24_p10 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8839565 8839565) (.lf 9797598 10103760)) (.spT (.lf 8825987 8825987) (.lf 9783260 10089422))) (.lf 14387937 14387937)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_24_p11 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18854637 18854637) (.lf 20713930 21423859)) (.spT (.lf 18832071 18832071) (.lf 20703826 21413754))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_24 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9035560 9035560) (.lf 9984804 10301978)) (.spT (.lf 9021184 9021184) (.lf 9970192 10287366))) (.lf 14565171 14565171)) (.spT (.spC (.spT (.lf 9006868 9006868) (.lf 9955523 10273993)) (.spT (.lf 8992611 8992611) (.lf 9945811 10259424))) (.lf 14539174 14539174))) (.spC (.spT (.lf 18994617 18994617) (.lf 20845846 21563072)) (.spT (.lf 18970727 18970727) (.lf 20825469 21542695)))) (.spT (.spC (.spT (.spC (.spT (.lf 8978412 8978412) (.lf 9927111 10241048)) (.spT (.lf 8964271 8964271) (.lf 9917416 10226506))) (.lf 14513407 14513407)) (.spT (.spC (.spT (.lf 8950189 8950189) (.lf 9903475 10216500)) (.spT (.lf 8936163 8936163) (.lf 9888996 10202021))) (.lf 14487869 14487869))) (.spC (.spT (.lf 18947066 18947066) (.lf 20805166 21526247)) (.spT (.lf 18923628 18923628) (.lf 20784839 21495755))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8922195 8922195) (.lf 9879327 10189312)) (.spT (.lf 8908284 8908284) (.lf 9860069 10174869))) (.lf 14462555 14462555)) (.spT (.spC (.spT (.lf 8894428 8894428) (.lf 9850440 10160582)) (.spT (.lf 8880629 8880629) (.lf 9836025 10146166))) (.lf 14437464 14437464))) (.spC (.spT (.lf 18900413 18900413) (.lf 20764575 21474915)) (.spT (.lf 18877417 18877417) (.lf 20744317 21454657)))) (.spT (.spC (.spT (.spC (.spT (.lf 8866886 8866886) (.lf 9821621 10132865)) (.spT (.lf 8853198 8853198) (.lf 9807241 10118485))) (.lf 14412592 14412592)) (.spT (.spC (.spT (.lf 8839565 8839565) (.lf 9797598 10103760)) (.spT (.lf 8825987 8825987) (.lf 9783260 10089422))) (.lf 14387937 14387937))) (.spC (.spT (.lf 18854637 18854637) (.lf 20713930 21423859)) (.spT (.lf 18832071 18832071) (.lf 20703826 21413754)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩) (by decide +kernel) c4_B0c_sub_24_p0 c4_B0c_sub_24_p1) c4_B0c_sub_24_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩) (by decide +kernel) c4_B0c_sub_24_p3 c4_B0c_sub_24_p4) c4_B0c_sub_24_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩) (by decide +kernel) c4_B0c_sub_24_p6 c4_B0c_sub_24_p7) c4_B0c_sub_24_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩) (by decide +kernel) c4_B0c_sub_24_p9 c4_B0c_sub_24_p10) c4_B0c_sub_24_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9529233 9529233) (.lf 10458195 10797516)) (.spT (.lf 9512747 9512747) (.lf 10442891 10777110))) (.lf 15015073 15015073)) (.spT (.spC (.spT (.lf 9496334 9496334) (.lf 10427556 10762007)) (.spT (.lf 9479993 9479993) (.lf 10412296 10746747))) (.lf 14984948 14984948))) (.spC (.spT (.lf 19410347 19410347) (.lf 21234612 21976163)) (.spT (.lf 19382382 19382382) (.lf 21213905 21955456)))) (.spT (.spC (.spT (.spC (.spT (.lf 9463724 9463724) (.lf 10395245 10731487)) (.spT (.lf 9447527 9447527) (.lf 10380018 10716260))) (.lf 14955106 14955106)) (.spT (.spC (.spT (.lf 9431401 9431401) (.lf 10365627 10696997)) (.spT (.lf 9415345 9415345) (.lf 10350473 10681843))) (.lf 14925546 14925546))) (.spC (.spT (.lf 19354698 19354698) (.lf 21182845 21923908)) (.spT (.lf 19327291 19327291) (.lf 21162199 21903262))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9399359 9399359) (.lf 10328322 10663371)) (.spT (.lf 9383442 9383442) (.lf 10318246 10648257))) (.lf 14896262 14896262)) (.spT (.spC (.spT (.lf 9367595 9367595) (.lf 10303143 10633345)) (.spT (.lf 9351816 9351816) (.lf 10288066 10618267))) (.lf 14867251 14867251))) (.spC (.spT (.lf 19300158 19300158) (.lf 21133082 21875615)) (.spT (.lf 19273295 19273295) (.lf 21112474 21844703)))) (.spT (.spC (.spT (.spC (.spT (.lf 9336106 9336106) (.lf 10273743 10601587)) (.spT (.lf 9320463 9320463) (.lf 10258737 10586581))) (.lf 14838510 14838510)) (.spT (.spC (.spT (.lf 9304888 9304888) (.lf 10243693 10571690)) (.spT (.lf 9289379 9289379) (.lf 10223724 10551722))) (.lf 14810035 14810035))) (.spC (.spT (.lf 19246697 19246697) (.lf 21083460 21815075)) (.spT (.lf 19220363 19220363) (.lf 21062891 21794506)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9273937 9273937) (.lf 10213697 10544137)) (.spT (.lf 9258561 9258561) (.lf 10193768 10524208))) (.lf 14781822 14781822)) (.spT (.spC (.spT (.lf 9243250 9243250) (.lf 10183745 10511960)) (.spT (.lf 9228005 9228005) (.lf 10163875 10492089))) (.lf 14753868 14753868))) (.spC (.spT (.lf 19194287 19194287) (.lf 21042173 21765158)) (.spT (.lf 19168468 19168468) (.lf 21011410 21744649)))) (.spT (.spC (.spT (.spC (.spT (.lf 9212824 9212824) (.lf 10154007 10479640)) (.spT (.lf 9197708 9197708) (.lf 10144091 10464766))) (.lf 14726170 14726170)) (.spT (.spC (.spT (.lf 9182656 9182656) (.lf 10124172 10446161)) (.spT (.lf 9167667 9167667) (.lf 10109341 10431331))) (.lf 14698725 14698725))) (.spC (.spT (.lf 19142900 19142900) (.lf 20984266 21705301)) (.spT (.lf 19117582 19117582) (.lf 20963754 21695044))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9152741 9152741) (.lf 10101029 10417737)) (.spT (.lf 9137878 9137878) (.lf 10081282 10407863))) (.lf 14671529 14671529)) (.spT (.spC (.spT (.lf 9123077 9123077) (.lf 10071638 10388566)) (.spT (.lf 9108338 9108338) (.lf 10051947 10368876))) (.lf 14644578 14644578))) (.spC (.spT (.lf 19092510 19092510) (.lf 20936386 21665123)) (.spT (.lf 19067680 19067680) (.lf 20915880 21644618)))) (.spT (.spC (.spT (.spC (.spT (.lf 9093661 9093661) (.lf 10043421 10363452)) (.spT (.lf 9079045 9079045) (.lf 10023862 10343893))) (.lf 14617870 14617870)) (.spT (.spC (.spT (.lf 9064490 9064490) (.lf 10014139 10330045)) (.spT (.lf 9049995 9049995) (.lf 9999499 10315404))) (.lf 14591403 14591403))) (.spC (.spT (.lf 19043090 19043090) (.lf 20892240 21615733)) (.spT (.lf 19018737 19018737) (.lf 20871857 21595351)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9035560 9035560) (.lf 9984804 10301978)) (.spT (.lf 9021184 9021184) (.lf 9970192 10287366))) (.lf 14565171 14565171)) (.spT (.spC (.spT (.lf 9006868 9006868) (.lf 9955523 10273993)) (.spT (.lf 8992611 8992611) (.lf 9945811 10259424))) (.lf 14539174 14539174))) (.spC (.spT (.lf 18994617 18994617) (.lf 20845846 21563072)) (.spT (.lf 18970727 18970727) (.lf 20825469 21542695)))) (.spT (.spC (.spT (.spC (.spT (.lf 8978412 8978412) (.lf 9927111 10241048)) (.spT (.lf 8964271 8964271) (.lf 9917416 10226506))) (.lf 14513407 14513407)) (.spT (.spC (.spT (.lf 8950189 8950189) (.lf 9903475 10216500)) (.spT (.lf 8936163 8936163) (.lf 9888996 10202021))) (.lf 14487869 14487869))) (.spC (.spT (.lf 18947066 18947066) (.lf 20805166 21526247)) (.spT (.lf 18923628 18923628) (.lf 20784839 21495755))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8922195 8922195) (.lf 9879327 10189312)) (.spT (.lf 8908284 8908284) (.lf 9860069 10174869))) (.lf 14462555 14462555)) (.spT (.spC (.spT (.lf 8894428 8894428) (.lf 9850440 10160582)) (.spT (.lf 8880629 8880629) (.lf 9836025 10146166))) (.lf 14437464 14437464))) (.spC (.spT (.lf 18900413 18900413) (.lf 20764575 21474915)) (.spT (.lf 18877417 18877417) (.lf 20744317 21454657)))) (.spT (.spC (.spT (.spC (.spT (.lf 8866886 8866886) (.lf 9821621 10132865)) (.spT (.lf 8853198 8853198) (.lf 9807241 10118485))) (.lf 14412592 14412592)) (.spT (.spC (.spT (.lf 8839565 8839565) (.lf 9797598 10103760)) (.spT (.lf 8825987 8825987) (.lf 9783260 10089422))) (.lf 14387937 14387937))) (.spC (.spT (.lf 18854637 18854637) (.lf 20713930 21423859)) (.spT (.lf 18832071 18832071) (.lf 20703826 21413754)))))) = true) :=
  ⟨c4_B0c_sub_22, c4_B0c_sub_23, c4_B0c_sub_24⟩
