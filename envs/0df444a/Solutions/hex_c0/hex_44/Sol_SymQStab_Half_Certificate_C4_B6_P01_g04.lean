-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:34.755641+00:00
-- url     : https://prove2.me/submissions/f5e7e233-bd1f-492d-8320-72b0df81c870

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

theorem c4_B6_sub_47 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1375485734 2324889866) (.lf 1375485734 2324889866)) (.spC (.lf 1813140286 3237712217) (.lf 1813140286 3237712217))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B6_sub_49_p0 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 15773781 21924200) (.lf 18354946 25509150)) (.spT (.lf 15656481 21792046) (.lf 18301640 25438076))) (.lf 23524885 32700760)) (.spT (.spT (.lf 15623266 21764218) (.lf 18097539 25228200)) (.lf 23398839 32540337))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p1 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15486345 21577708) (.lf 18102759 25184117)) (.spT (.lf 15450608 21574736) (.lf 17978889 25016008))) (.lf 23194183 32313030)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p2 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15309035 21358952) (.lf 17895493 24924069)) (.spT (.lf 15227485 21265283) (.lf 17800165 24811410))) (.lf 22947127 31965055)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p3 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15152568 21184402) (.lf 17712591 24713082)) (.spT (.lf 15057038 21060618) (.lf 17600921 24567052))) (.lf 22745640 31752375)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p4 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14916310 20805906) (.lf 17516400 24500771)) (.spT (.lf 14897443 20878448) (.lf 17414363 24347715))) (.lf 22515540 31468853)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p5 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14810830 20705857) (.lf 17313117 24222584)) (.spT (.lf 14714462 20645215) (.lf 17279368 24222584))) (.lf 22341001 31294314)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p6 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14584153 20446082) (.lf 17126345 23991771)) (.spT (.lf 14522339 20352840) (.lf 17092960 23991771))) (.lf 22099989 30987212)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p7 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14503684 20332007) (.lf 16877014 23628298)) (.spT (.lf 14371832 20208396) (.lf 16877014 23702465))) (.lf 21820786 30579146)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p8 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14299796 20124455) (.lf 16792421 23601011)) (.spT (.lf 14195061 19961332) (.lf 16669430 23412425))) (.lf 21711413 30547249)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p9 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14160963 19957320) (.lf 16629388 23400123)) (.spT (.lf 14105647 19849225) (.lf 16564429 23343284))) (.lf 21500623 30262682)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p10 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13972567 19699337) (.lf 16483766 23240771)) (.spT (.lf 13941001 19682422) (.lf 16371084 23071748))) (.lf 21312344 30043235)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p11 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13849881 19569421) (.lf 16339030 23079760)) (.spT (.lf 13741679 19405373) (.lf 16211382 22888287))) (.lf 21125211 29814517)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p12 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13695378 19363509) (.lf 16156760 22834688)) (.spT (.lf 13651836 19327794) (.lf 16031513 22646818))) (.lf 20939120 29587119)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p13 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13549128 19179301) (.lf 15984225 22613412)) (.spT (.lf 13496408 19130468) (.lf 15922030 22551217))) (.lf 20796121 29444120)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p14 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13443839 19018483) (.lf 15860012 22487860)) (.spT (.lf 13329612 18885138) (.lf 15798059 22402675))) (.lf 20715118 29423613)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_49_p15 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13313467 18917012) (.lf 15706210 22291393)) (.spT (.lf 13235611 18814280) (.lf 15614361 22168928))) (.lf 20474245 29062303)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_49 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15773781 21924200) (.lf 18354946 25509150)) (.spT (.lf 15656481 21792046) (.lf 18301640 25438076))) (.lf 23524885 32700760)) (.spT (.spT (.lf 15623266 21764218) (.lf 18097539 25228200)) (.lf 23398839 32540337))) (.spT (.spC (.spT (.lf 15486345 21577708) (.lf 18102759 25184117)) (.spT (.lf 15450608 21574736) (.lf 17978889 25016008))) (.lf 23194183 32313030))) (.spC (.spT (.spC (.spT (.lf 15309035 21358952) (.lf 17895493 24924069)) (.spT (.lf 15227485 21265283) (.lf 17800165 24811410))) (.lf 22947127 31965055)) (.spT (.spC (.spT (.lf 15152568 21184402) (.lf 17712591 24713082)) (.spT (.lf 15057038 21060618) (.lf 17600921 24567052))) (.lf 22745640 31752375)))) (.spC (.spC (.spT (.spC (.spT (.lf 14916310 20805906) (.lf 17516400 24500771)) (.spT (.lf 14897443 20878448) (.lf 17414363 24347715))) (.lf 22515540 31468853)) (.spT (.spC (.spT (.lf 14810830 20705857) (.lf 17313117 24222584)) (.spT (.lf 14714462 20645215) (.lf 17279368 24222584))) (.lf 22341001 31294314))) (.spC (.spT (.spC (.spT (.lf 14584153 20446082) (.lf 17126345 23991771)) (.spT (.lf 14522339 20352840) (.lf 17092960 23991771))) (.lf 22099989 30987212)) (.spT (.spC (.spT (.lf 14503684 20332007) (.lf 16877014 23628298)) (.spT (.lf 14371832 20208396) (.lf 16877014 23702465))) (.lf 21820786 30579146))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14299796 20124455) (.lf 16792421 23601011)) (.spT (.lf 14195061 19961332) (.lf 16669430 23412425))) (.lf 21711413 30547249)) (.spT (.spC (.spT (.lf 14160963 19957320) (.lf 16629388 23400123)) (.spT (.lf 14105647 19849225) (.lf 16564429 23343284))) (.lf 21500623 30262682))) (.spC (.spT (.spC (.spT (.lf 13972567 19699337) (.lf 16483766 23240771)) (.spT (.lf 13941001 19682422) (.lf 16371084 23071748))) (.lf 21312344 30043235)) (.spT (.spC (.spT (.lf 13849881 19569421) (.lf 16339030 23079760)) (.spT (.lf 13741679 19405373) (.lf 16211382 22888287))) (.lf 21125211 29814517)))) (.spC (.spC (.spT (.spC (.spT (.lf 13695378 19363509) (.lf 16156760 22834688)) (.spT (.lf 13651836 19327794) (.lf 16031513 22646818))) (.lf 20939120 29587119)) (.spT (.spC (.spT (.lf 13549128 19179301) (.lf 15984225 22613412)) (.spT (.lf 13496408 19130468) (.lf 15922030 22551217))) (.lf 20796121 29444120))) (.spC (.spT (.spC (.spT (.lf 13443839 19018483) (.lf 15860012 22487860)) (.spT (.lf 13329612 18885138) (.lf 15798059 22402675))) (.lf 20715118 29423613)) (.spT (.spC (.spT (.lf 13313467 18917012) (.lf 15706210 22291393)) (.spT (.lf 13235611 18814280) (.lf 15614361 22168928))) (.lf 20474245 29062303)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) c4_B6_sub_49_p0 c4_B6_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) c4_B6_sub_49_p2 c4_B6_sub_49_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B6_sub_49_p4 c4_B6_sub_49_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B6_sub_49_p6 c4_B6_sub_49_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B6_sub_49_p8 c4_B6_sub_49_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B6_sub_49_p10 c4_B6_sub_49_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B6_sub_49_p12 c4_B6_sub_49_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B6_sub_49_p14 c4_B6_sub_49_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1375485734 2324889866) (.lf 1375485734 2324889866)) (.spC (.lf 1813140286 3237712217) (.lf 1813140286 3237712217))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15773781 21924200) (.lf 18354946 25509150)) (.spT (.lf 15656481 21792046) (.lf 18301640 25438076))) (.lf 23524885 32700760)) (.spT (.spT (.lf 15623266 21764218) (.lf 18097539 25228200)) (.lf 23398839 32540337))) (.spT (.spC (.spT (.lf 15486345 21577708) (.lf 18102759 25184117)) (.spT (.lf 15450608 21574736) (.lf 17978889 25016008))) (.lf 23194183 32313030))) (.spC (.spT (.spC (.spT (.lf 15309035 21358952) (.lf 17895493 24924069)) (.spT (.lf 15227485 21265283) (.lf 17800165 24811410))) (.lf 22947127 31965055)) (.spT (.spC (.spT (.lf 15152568 21184402) (.lf 17712591 24713082)) (.spT (.lf 15057038 21060618) (.lf 17600921 24567052))) (.lf 22745640 31752375)))) (.spC (.spC (.spT (.spC (.spT (.lf 14916310 20805906) (.lf 17516400 24500771)) (.spT (.lf 14897443 20878448) (.lf 17414363 24347715))) (.lf 22515540 31468853)) (.spT (.spC (.spT (.lf 14810830 20705857) (.lf 17313117 24222584)) (.spT (.lf 14714462 20645215) (.lf 17279368 24222584))) (.lf 22341001 31294314))) (.spC (.spT (.spC (.spT (.lf 14584153 20446082) (.lf 17126345 23991771)) (.spT (.lf 14522339 20352840) (.lf 17092960 23991771))) (.lf 22099989 30987212)) (.spT (.spC (.spT (.lf 14503684 20332007) (.lf 16877014 23628298)) (.spT (.lf 14371832 20208396) (.lf 16877014 23702465))) (.lf 21820786 30579146))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14299796 20124455) (.lf 16792421 23601011)) (.spT (.lf 14195061 19961332) (.lf 16669430 23412425))) (.lf 21711413 30547249)) (.spT (.spC (.spT (.lf 14160963 19957320) (.lf 16629388 23400123)) (.spT (.lf 14105647 19849225) (.lf 16564429 23343284))) (.lf 21500623 30262682))) (.spC (.spT (.spC (.spT (.lf 13972567 19699337) (.lf 16483766 23240771)) (.spT (.lf 13941001 19682422) (.lf 16371084 23071748))) (.lf 21312344 30043235)) (.spT (.spC (.spT (.lf 13849881 19569421) (.lf 16339030 23079760)) (.spT (.lf 13741679 19405373) (.lf 16211382 22888287))) (.lf 21125211 29814517)))) (.spC (.spC (.spT (.spC (.spT (.lf 13695378 19363509) (.lf 16156760 22834688)) (.spT (.lf 13651836 19327794) (.lf 16031513 22646818))) (.lf 20939120 29587119)) (.spT (.spC (.spT (.lf 13549128 19179301) (.lf 15984225 22613412)) (.spT (.lf 13496408 19130468) (.lf 15922030 22551217))) (.lf 20796121 29444120))) (.spC (.spT (.spC (.spT (.lf 13443839 19018483) (.lf 15860012 22487860)) (.spT (.lf 13329612 18885138) (.lf 15798059 22402675))) (.lf 20715118 29423613)) (.spT (.spC (.spT (.lf 13313467 18917012) (.lf 15706210 22291393)) (.spT (.lf 13235611 18814280) (.lf 15614361 22168928))) (.lf 20474245 29062303)))))) = true) :=
  ⟨c4_B6_sub_47, c4_B6_bot_s1_0, c4_B6_sub_49⟩
