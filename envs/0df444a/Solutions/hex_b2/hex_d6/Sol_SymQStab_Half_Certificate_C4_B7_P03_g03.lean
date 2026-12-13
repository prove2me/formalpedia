-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:07:14.479304+00:00
-- url     : https://prove2.me/submissions/abee93a3-65ae-47d3-817d-7975ca51ad2b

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_93_p0 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16205298 18244643) (.lf 19030075 21366764)) (.spT (.lf 16189504 18219864) (.lf 19011527 21338943))) (.lf 30120179 33799807)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p1 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16181583 18192951) (.lf 19002226 21310503)) (.spT (.lf 16165812 18158948) (.lf 18983705 21273462))) (.lf 30076101 33706830)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p2 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16157907 18134796) (.lf 18974422 21247787)) (.spT (.lf 16142158 18100843) (.lf 18955929 21210800))) (.lf 30032094 33625976)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p3 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16142135 18072151) (.lf 18955902 21182104)) (.spT (.lf 16126402 18056707) (.lf 18937426 21163628))) (.lf 30002780 33548210)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p4 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16118539 18014206) (.lf 18928193 21119613)) (.spT (.lf 16102829 17998784) (.lf 18909744 21101164))) (.lf 29911218 33372233)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p5 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16102814 17969058) (.lf 18909726 21071435)) (.spT (.lf 16087119 17935220) (.lf 18891296 21034574))) (.lf 29882037 33282873)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p6 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16080571 17912734) (.lf 18883606 21010826)) (.spT (.lf 16064867 17888098) (.lf 18865165 20983164))) (.lf 29871296 33235225)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p7 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16057023 17860786) (.lf 18855953 20954341)) (.spT (.lf 16057023 17842354) (.lf 18855953 20935909))) (.lf 29809168 33125230)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p8 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16114933 17881285) (.lf 18837548 20898236)) (.spT (.lf 16107057 17855139) (.lf 18828341 20870615))) (.lf 29780071 33048037)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p9 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16091351 17832602) (.lf 18809981 20845138)) (.spT (.lf 16091351 17805022) (.lf 18809981 20817558))) (.lf 29736490 32967966)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p10 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16075629 17788654) (.lf 18791602 20798246)) (.spT (.lf 16002224 17751915) (.lf 18791602 20761508))) (.lf 29707436 32843480)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p11 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16059938 17727895) (.lf 18773260 20734550)) (.spT (.lf 15986604 17700369) (.lf 18773260 20707023))) (.lf 29678439 32766570)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p12 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16044285 17677845) (.lf 18754963 20681569)) (.spT (.lf 15971023 17659521) (.lf 18754963 20663245))) (.lf 29635028 32686828)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p13 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15961909 17632544) (.lf 18744260 20634554)) (.spT (.lf 16019499 17608066) (.lf 18725990 20607150))) (.lf 29667800 32624816)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p14 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15946325 17590273) (.lf 18725959 20589353)) (.spT (.lf 16003859 17629771) (.lf 18707708 20552850))) (.lf 29638835 32548090)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_93_p15 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15930752 17537351) (.lf 18707672 20533501)) (.spT (.lf 15988230 17585926) (.lf 18689438 20506151))) (.lf 29609890 32471443)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_93 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16205298 18244643) (.lf 19030075 21366764)) (.spT (.lf 16189504 18219864) (.lf 19011527 21338943))) (.lf 30120179 33799807)) (.spT (.spC (.spT (.lf 16181583 18192951) (.lf 19002226 21310503)) (.spT (.lf 16165812 18158948) (.lf 18983705 21273462))) (.lf 30076101 33706830))) (.spC (.spT (.spC (.spT (.lf 16157907 18134796) (.lf 18974422 21247787)) (.spT (.lf 16142158 18100843) (.lf 18955929 21210800))) (.lf 30032094 33625976)) (.spT (.spC (.spT (.lf 16142135 18072151) (.lf 18955902 21182104)) (.spT (.lf 16126402 18056707) (.lf 18937426 21163628))) (.lf 30002780 33548210)))) (.spC (.spC (.spT (.spC (.spT (.lf 16118539 18014206) (.lf 18928193 21119613)) (.spT (.lf 16102829 17998784) (.lf 18909744 21101164))) (.lf 29911218 33372233)) (.spT (.spC (.spT (.lf 16102814 17969058) (.lf 18909726 21071435)) (.spT (.lf 16087119 17935220) (.lf 18891296 21034574))) (.lf 29882037 33282873))) (.spC (.spT (.spC (.spT (.lf 16080571 17912734) (.lf 18883606 21010826)) (.spT (.lf 16064867 17888098) (.lf 18865165 20983164))) (.lf 29871296 33235225)) (.spT (.spC (.spT (.lf 16057023 17860786) (.lf 18855953 20954341)) (.spT (.lf 16057023 17842354) (.lf 18855953 20935909))) (.lf 29809168 33125230))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16114933 17881285) (.lf 18837548 20898236)) (.spT (.lf 16107057 17855139) (.lf 18828341 20870615))) (.lf 29780071 33048037)) (.spT (.spC (.spT (.lf 16091351 17832602) (.lf 18809981 20845138)) (.spT (.lf 16091351 17805022) (.lf 18809981 20817558))) (.lf 29736490 32967966))) (.spC (.spT (.spC (.spT (.lf 16075629 17788654) (.lf 18791602 20798246)) (.spT (.lf 16002224 17751915) (.lf 18791602 20761508))) (.lf 29707436 32843480)) (.spT (.spC (.spT (.lf 16059938 17727895) (.lf 18773260 20734550)) (.spT (.lf 15986604 17700369) (.lf 18773260 20707023))) (.lf 29678439 32766570)))) (.spC (.spC (.spT (.spC (.spT (.lf 16044285 17677845) (.lf 18754963 20681569)) (.spT (.lf 15971023 17659521) (.lf 18754963 20663245))) (.lf 29635028 32686828)) (.spT (.spC (.spT (.lf 15961909 17632544) (.lf 18744260 20634554)) (.spT (.lf 16019499 17608066) (.lf 18725990 20607150))) (.lf 29667800 32624816))) (.spC (.spT (.spC (.spT (.lf 15946325 17590273) (.lf 18725959 20589353)) (.spT (.lf 16003859 17629771) (.lf 18707708 20552850))) (.lf 29638835 32548090)) (.spT (.spC (.spT (.lf 15930752 17537351) (.lf 18707672 20533501)) (.spT (.lf 15988230 17585926) (.lf 18689438 20506151))) (.lf 29609890 32471443)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B7_sub_93_p0 c4_B7_sub_93_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B7_sub_93_p2 c4_B7_sub_93_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B7_sub_93_p4 c4_B7_sub_93_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B7_sub_93_p6 c4_B7_sub_93_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B7_sub_93_p8 c4_B7_sub_93_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B7_sub_93_p10 c4_B7_sub_93_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B7_sub_93_p12 c4_B7_sub_93_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B7_sub_93_p14 c4_B7_sub_93_p15))))

private theorem c4_B7_sub_94_p0 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42264095 48597766) (.lf 47874373 55143091)) (.spT (.lf 42181628 48423711) (.lf 47780960 54956264))) (.spC (.spT (.lf 42099323 48249995) (.lf 47687728 54769801)) (.spT (.lf 42017178 48076618) (.lf 47594679 54583703)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_94_p1 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41863025 47900604) (.lf 47525209 54398191)) (.spT (.lf 41781342 47820460) (.lf 47432476 54212727))) (.spC (.spT (.lf 41720148 47667688) (.lf 47363006 54050593)) (.spT (.lf 41731068 47495311) (.lf 47270591 53865762)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_94_p2 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41578060 47344023) (.lf 47201700 53705190)) (.spT (.lf 41517184 47169045) (.lf 47132590 53520898))) (.spC (.spT (.lf 41528130 47020598) (.lf 47040714 53360070)) (.spT (.lf 41395789 46866006) (.lf 46994776 53199286)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_94_p3 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41335170 46714786) (.lf 46925958 53038792)) (.spT (.lf 41300252 46612628) (.lf 46834395 52878557))) (.spC (.spT (.lf 41239842 46461826) (.lf 46765890 52718590)) (.spT (.lf 41153944 46353717) (.lf 46720220 52558746)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_94_p4 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41094650 46205332) (.lf 46652907 52401421)) (.spT (.lf 41079975 46077792) (.lf 46584601 52264809))) (.spC (.spT (.lf 40994370 45924548) (.lf 46539063 52105518)) (.spT (.lf 40934379 45797382) (.lf 46470958 51969306)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_94_p5 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40874230 45647181) (.lf 46402674 51810036)) (.spT (.lf 40834314 45539911) (.lf 46357359 51696748))) (.spC (.spT (.lf 40794515 45387640) (.lf 46312176 51538476)) (.spT (.lf 40754715 45348459) (.lf 46266994 51402928)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_94_p6 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40695673 45222686) (.lf 46199966 51268385)) (.spT (.lf 40726191 45096253) (.lf 46132323 51133100))) (.spC (.spT (.lf 40686459 44966989) (.lf 46087316 50997946)) (.spT (.lf 40646726 44860361) (.lf 46042309 50885428)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_94_p7 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40607070 44731436) (.lf 45997389 50750626)) (.spT (.lf 40567415 44602557) (.lf 45952470 50615868))) (.spC (.spT (.lf 40438174 44473840) (.lf 45907638 50481285)) (.spT (.lf 40398683 44367628) (.lf 45862807 50369206)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_94 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42264095 48597766) (.lf 47874373 55143091)) (.spT (.lf 42181628 48423711) (.lf 47780960 54956264))) (.spC (.spT (.lf 42099323 48249995) (.lf 47687728 54769801)) (.spT (.lf 42017178 48076618) (.lf 47594679 54583703)))) (.spC (.spC (.spT (.lf 41863025 47900604) (.lf 47525209 54398191)) (.spT (.lf 41781342 47820460) (.lf 47432476 54212727))) (.spC (.spT (.lf 41720148 47667688) (.lf 47363006 54050593)) (.spT (.lf 41731068 47495311) (.lf 47270591 53865762))))) (.spC (.spC (.spC (.spT (.lf 41578060 47344023) (.lf 47201700 53705190)) (.spT (.lf 41517184 47169045) (.lf 47132590 53520898))) (.spC (.spT (.lf 41528130 47020598) (.lf 47040714 53360070)) (.spT (.lf 41395789 46866006) (.lf 46994776 53199286)))) (.spC (.spC (.spT (.lf 41335170 46714786) (.lf 46925958 53038792)) (.spT (.lf 41300252 46612628) (.lf 46834395 52878557))) (.spC (.spT (.lf 41239842 46461826) (.lf 46765890 52718590)) (.spT (.lf 41153944 46353717) (.lf 46720220 52558746)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41094650 46205332) (.lf 46652907 52401421)) (.spT (.lf 41079975 46077792) (.lf 46584601 52264809))) (.spC (.spT (.lf 40994370 45924548) (.lf 46539063 52105518)) (.spT (.lf 40934379 45797382) (.lf 46470958 51969306)))) (.spC (.spC (.spT (.lf 40874230 45647181) (.lf 46402674 51810036)) (.spT (.lf 40834314 45539911) (.lf 46357359 51696748))) (.spC (.spT (.lf 40794515 45387640) (.lf 46312176 51538476)) (.spT (.lf 40754715 45348459) (.lf 46266994 51402928))))) (.spC (.spC (.spC (.spT (.lf 40695673 45222686) (.lf 46199966 51268385)) (.spT (.lf 40726191 45096253) (.lf 46132323 51133100))) (.spC (.spT (.lf 40686459 44966989) (.lf 46087316 50997946)) (.spT (.lf 40646726 44860361) (.lf 46042309 50885428)))) (.spC (.spC (.spT (.lf 40607070 44731436) (.lf 45997389 50750626)) (.spT (.lf 40567415 44602557) (.lf 45952470 50615868))) (.spC (.spT (.lf 40438174 44473840) (.lf 45907638 50481285)) (.spT (.lf 40398683 44367628) (.lf 45862807 50369206))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B7_sub_94_p0 c4_B7_sub_94_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B7_sub_94_p2 c4_B7_sub_94_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B7_sub_94_p4 c4_B7_sub_94_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B7_sub_94_p6 c4_B7_sub_94_p7)))

private theorem c4_B7_sub_95_p0 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70545095 81070242) (.lf 81717395 94157793)) (.spT (.lf 70111083 80484092) (.lf 81398808 93520620))) (.spC (.spT (.lf 70030351 80052137) (.lf 81121131 92885754)) (.spT (.lf 69791340 79502658) (.lf 80844267 92292474)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_95_p1 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69396469 78955861) (.lf 80569143 91702151)) (.spT (.lf 69193357 78442939) (.lf 80333331 91151923))) (.spC (.spT (.lf 68991037 78087691) (.lf 80098437 90603072)) (.spT (.lf 68789112 77577308) (.lf 79864002 90056058)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_95_p2 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68589821 77071637) (.lf 79632627 89514235)) (.spT (.lf 68455857 76629342) (.lf 79477094 89047638))) (.spC (.spT (.lf 68410858 76278566) (.lf 79245157 88505846)) (.spT (.lf 68277374 75838550) (.lf 79090532 88041972)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_95_p3 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67956809 75405779) (.lf 78897701 87579448)) (.spT (.lf 67977942 75121275) (.lf 78743680 87117382))) (.spC (.spT (.lf 67812061 74689308) (.lf 78551527 86656142)) (.spT (.lf 67745903 74317805) (.lf 78474892 86272964)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_95 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 70545095 81070242) (.lf 81717395 94157793)) (.spT (.lf 70111083 80484092) (.lf 81398808 93520620))) (.spC (.spT (.lf 70030351 80052137) (.lf 81121131 92885754)) (.spT (.lf 69791340 79502658) (.lf 80844267 92292474)))) (.spC (.spC (.spT (.lf 69396469 78955861) (.lf 80569143 91702151)) (.spT (.lf 69193357 78442939) (.lf 80333331 91151923))) (.spC (.spT (.lf 68991037 78087691) (.lf 80098437 90603072)) (.spT (.lf 68789112 77577308) (.lf 79864002 90056058))))) (.spC (.spC (.spC (.spT (.lf 68589821 77071637) (.lf 79632627 89514235)) (.spT (.lf 68455857 76629342) (.lf 79477094 89047638))) (.spC (.spT (.lf 68410858 76278566) (.lf 79245157 88505846)) (.spT (.lf 68277374 75838550) (.lf 79090532 88041972)))) (.spC (.spC (.spT (.lf 67956809 75405779) (.lf 78897701 87579448)) (.spT (.lf 67977942 75121275) (.lf 78743680 87117382))) (.spC (.spT (.lf 67812061 74689308) (.lf 78551527 86656142)) (.spT (.lf 67745903 74317805) (.lf 78474892 86272964)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B7_sub_95_p0 c4_B7_sub_95_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B7_sub_95_p2 c4_B7_sub_95_p3))

private theorem c4_B7_sub_96_p0 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 126176210 145494252) (.lf 148853040 171659826)) (.spT (.lf 125378015 143919649) (.lf 147911391 169341919))) (.spC (.spT (.lf 124524614 141936373) (.lf 146904613 167185603)) (.spT (.lf 123797109 140081291) (.lf 146046359 165183009)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_96_p1 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 123764624 138362085) (.lf 145338274 163342101)) (.spT (.lf 123161482 136642302) (.lf 144629998 161500583))) (.spC (.spT (.lf 122563026 136059758) (.lf 143927223 159672818)) (.spT (.lf 122085197 134608737) (.lf 143366103 158129738)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_96 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 126176210 145494252) (.lf 148853040 171659826)) (.spT (.lf 125378015 143919649) (.lf 147911391 169341919))) (.spC (.spT (.lf 124524614 141936373) (.lf 146904613 167185603)) (.spT (.lf 123797109 140081291) (.lf 146046359 165183009)))) (.spC (.spC (.spT (.lf 123764624 138362085) (.lf 145338274 163342101)) (.spT (.lf 123161482 136642302) (.lf 144629998 161500583))) (.spC (.spT (.lf 122563026 136059758) (.lf 143927223 159672818)) (.spT (.lf 122085197 134608737) (.lf 143366103 158129738))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B7_sub_96_p0 c4_B7_sub_96_p1)

theorem c4_B7_sub_97 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 237085360 272959217) (.lf 280990057 324547235)) (.spT (.lf 234323201 266460895) (.lf 277716386 316363058))) (.spC (.spT (.lf 232050729 259674940) (.lf 275023086 309093150)) (.spT (.lf 229797809 254543289) (.lf 272352959 302417833)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_98 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 451627564 520396838) (.lf 449863394 514663285)) (.lf 621775623 719953204)) (.spT (.spC (.lf 444093003 497582286) (.lf 441490896 491510702)) (.lf 608571894 686733010))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_99 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 785889992 915528445) (.lf 867188957 1012070965)) (.spT (.lf 772379401 873002128) (.lf 850447857 964358831))) (.spC (.lf 1170636887 1355170500) (.lf 1170636887 1355170500))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_100 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1464916406 1711953880) (.lf 1727850120 2037490859)) (.spT (.lf 1988791912 2359954587) (.lf 2228107121 2652909412))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16205298 18244643) (.lf 19030075 21366764)) (.spT (.lf 16189504 18219864) (.lf 19011527 21338943))) (.lf 30120179 33799807)) (.spT (.spC (.spT (.lf 16181583 18192951) (.lf 19002226 21310503)) (.spT (.lf 16165812 18158948) (.lf 18983705 21273462))) (.lf 30076101 33706830))) (.spC (.spT (.spC (.spT (.lf 16157907 18134796) (.lf 18974422 21247787)) (.spT (.lf 16142158 18100843) (.lf 18955929 21210800))) (.lf 30032094 33625976)) (.spT (.spC (.spT (.lf 16142135 18072151) (.lf 18955902 21182104)) (.spT (.lf 16126402 18056707) (.lf 18937426 21163628))) (.lf 30002780 33548210)))) (.spC (.spC (.spT (.spC (.spT (.lf 16118539 18014206) (.lf 18928193 21119613)) (.spT (.lf 16102829 17998784) (.lf 18909744 21101164))) (.lf 29911218 33372233)) (.spT (.spC (.spT (.lf 16102814 17969058) (.lf 18909726 21071435)) (.spT (.lf 16087119 17935220) (.lf 18891296 21034574))) (.lf 29882037 33282873))) (.spC (.spT (.spC (.spT (.lf 16080571 17912734) (.lf 18883606 21010826)) (.spT (.lf 16064867 17888098) (.lf 18865165 20983164))) (.lf 29871296 33235225)) (.spT (.spC (.spT (.lf 16057023 17860786) (.lf 18855953 20954341)) (.spT (.lf 16057023 17842354) (.lf 18855953 20935909))) (.lf 29809168 33125230))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16114933 17881285) (.lf 18837548 20898236)) (.spT (.lf 16107057 17855139) (.lf 18828341 20870615))) (.lf 29780071 33048037)) (.spT (.spC (.spT (.lf 16091351 17832602) (.lf 18809981 20845138)) (.spT (.lf 16091351 17805022) (.lf 18809981 20817558))) (.lf 29736490 32967966))) (.spC (.spT (.spC (.spT (.lf 16075629 17788654) (.lf 18791602 20798246)) (.spT (.lf 16002224 17751915) (.lf 18791602 20761508))) (.lf 29707436 32843480)) (.spT (.spC (.spT (.lf 16059938 17727895) (.lf 18773260 20734550)) (.spT (.lf 15986604 17700369) (.lf 18773260 20707023))) (.lf 29678439 32766570)))) (.spC (.spC (.spT (.spC (.spT (.lf 16044285 17677845) (.lf 18754963 20681569)) (.spT (.lf 15971023 17659521) (.lf 18754963 20663245))) (.lf 29635028 32686828)) (.spT (.spC (.spT (.lf 15961909 17632544) (.lf 18744260 20634554)) (.spT (.lf 16019499 17608066) (.lf 18725990 20607150))) (.lf 29667800 32624816))) (.spC (.spT (.spC (.spT (.lf 15946325 17590273) (.lf 18725959 20589353)) (.spT (.lf 16003859 17629771) (.lf 18707708 20552850))) (.lf 29638835 32548090)) (.spT (.spC (.spT (.lf 15930752 17537351) (.lf 18707672 20533501)) (.spT (.lf 15988230 17585926) (.lf 18689438 20506151))) (.lf 29609890 32471443)))))) = true) ∧
    (evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42264095 48597766) (.lf 47874373 55143091)) (.spT (.lf 42181628 48423711) (.lf 47780960 54956264))) (.spC (.spT (.lf 42099323 48249995) (.lf 47687728 54769801)) (.spT (.lf 42017178 48076618) (.lf 47594679 54583703)))) (.spC (.spC (.spT (.lf 41863025 47900604) (.lf 47525209 54398191)) (.spT (.lf 41781342 47820460) (.lf 47432476 54212727))) (.spC (.spT (.lf 41720148 47667688) (.lf 47363006 54050593)) (.spT (.lf 41731068 47495311) (.lf 47270591 53865762))))) (.spC (.spC (.spC (.spT (.lf 41578060 47344023) (.lf 47201700 53705190)) (.spT (.lf 41517184 47169045) (.lf 47132590 53520898))) (.spC (.spT (.lf 41528130 47020598) (.lf 47040714 53360070)) (.spT (.lf 41395789 46866006) (.lf 46994776 53199286)))) (.spC (.spC (.spT (.lf 41335170 46714786) (.lf 46925958 53038792)) (.spT (.lf 41300252 46612628) (.lf 46834395 52878557))) (.spC (.spT (.lf 41239842 46461826) (.lf 46765890 52718590)) (.spT (.lf 41153944 46353717) (.lf 46720220 52558746)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41094650 46205332) (.lf 46652907 52401421)) (.spT (.lf 41079975 46077792) (.lf 46584601 52264809))) (.spC (.spT (.lf 40994370 45924548) (.lf 46539063 52105518)) (.spT (.lf 40934379 45797382) (.lf 46470958 51969306)))) (.spC (.spC (.spT (.lf 40874230 45647181) (.lf 46402674 51810036)) (.spT (.lf 40834314 45539911) (.lf 46357359 51696748))) (.spC (.spT (.lf 40794515 45387640) (.lf 46312176 51538476)) (.spT (.lf 40754715 45348459) (.lf 46266994 51402928))))) (.spC (.spC (.spC (.spT (.lf 40695673 45222686) (.lf 46199966 51268385)) (.spT (.lf 40726191 45096253) (.lf 46132323 51133100))) (.spC (.spT (.lf 40686459 44966989) (.lf 46087316 50997946)) (.spT (.lf 40646726 44860361) (.lf 46042309 50885428)))) (.spC (.spC (.spT (.lf 40607070 44731436) (.lf 45997389 50750626)) (.spT (.lf 40567415 44602557) (.lf 45952470 50615868))) (.spC (.spT (.lf 40438174 44473840) (.lf 45907638 50481285)) (.spT (.lf 40398683 44367628) (.lf 45862807 50369206))))))) = true) ∧
    (evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 70545095 81070242) (.lf 81717395 94157793)) (.spT (.lf 70111083 80484092) (.lf 81398808 93520620))) (.spC (.spT (.lf 70030351 80052137) (.lf 81121131 92885754)) (.spT (.lf 69791340 79502658) (.lf 80844267 92292474)))) (.spC (.spC (.spT (.lf 69396469 78955861) (.lf 80569143 91702151)) (.spT (.lf 69193357 78442939) (.lf 80333331 91151923))) (.spC (.spT (.lf 68991037 78087691) (.lf 80098437 90603072)) (.spT (.lf 68789112 77577308) (.lf 79864002 90056058))))) (.spC (.spC (.spC (.spT (.lf 68589821 77071637) (.lf 79632627 89514235)) (.spT (.lf 68455857 76629342) (.lf 79477094 89047638))) (.spC (.spT (.lf 68410858 76278566) (.lf 79245157 88505846)) (.spT (.lf 68277374 75838550) (.lf 79090532 88041972)))) (.spC (.spC (.spT (.lf 67956809 75405779) (.lf 78897701 87579448)) (.spT (.lf 67977942 75121275) (.lf 78743680 87117382))) (.spC (.spT (.lf 67812061 74689308) (.lf 78551527 86656142)) (.spT (.lf 67745903 74317805) (.lf 78474892 86272964)))))) = true) ∧
    (evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 126176210 145494252) (.lf 148853040 171659826)) (.spT (.lf 125378015 143919649) (.lf 147911391 169341919))) (.spC (.spT (.lf 124524614 141936373) (.lf 146904613 167185603)) (.spT (.lf 123797109 140081291) (.lf 146046359 165183009)))) (.spC (.spC (.spT (.lf 123764624 138362085) (.lf 145338274 163342101)) (.spT (.lf 123161482 136642302) (.lf 144629998 161500583))) (.spC (.spT (.lf 122563026 136059758) (.lf 143927223 159672818)) (.spT (.lf 122085197 134608737) (.lf 143366103 158129738))))) = true) ∧
    (evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 237085360 272959217) (.lf 280990057 324547235)) (.spT (.lf 234323201 266460895) (.lf 277716386 316363058))) (.spC (.spT (.lf 232050729 259674940) (.lf 275023086 309093150)) (.spT (.lf 229797809 254543289) (.lf 272352959 302417833)))) = true) ∧
    (evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 451627564 520396838) (.lf 449863394 514663285)) (.lf 621775623 719953204)) (.spT (.spC (.lf 444093003 497582286) (.lf 441490896 491510702)) (.lf 608571894 686733010))) = true) ∧
    (evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 785889992 915528445) (.lf 867188957 1012070965)) (.spT (.lf 772379401 873002128) (.lf 850447857 964358831))) (.spC (.lf 1170636887 1355170500) (.lf 1170636887 1355170500))) = true) ∧
    (evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1464916406 1711953880) (.lf 1727850120 2037490859)) (.spT (.lf 1988791912 2359954587) (.lf 2228107121 2652909412))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B7_sub_93, c4_B7_sub_94, c4_B7_sub_95, c4_B7_sub_96, c4_B7_sub_97, c4_B7_sub_98, c4_B7_sub_99, c4_B7_sub_100, c4_B7_bot_s2_1⟩
