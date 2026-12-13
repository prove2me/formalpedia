-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:43.16027+00:00
-- url     : https://prove2.me/submissions/97d6d56d-3f7a-4b15-8cc0-bf10977f1031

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_98_p0 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16830345 18288656) (.lf 19673828 21439542)) (.spT (.lf 16822143 18338242) (.lf 19664240 21410779))) (.lf 31039921 33915671)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p1 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16816491 18319159) (.lf 19657633 21390664)) (.spT (.lf 16800020 18293288) (.lf 19638380 21361784))) (.lf 31108711 33835271)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p2 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16783694 18263088) (.lf 19619296 21328603)) (.spT (.lf 16775475 18235765) (.lf 19609688 21299779))) (.lf 31048040 33748939)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p3 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16756576 18212367) (.lf 19587595 21272928)) (.spT (.lf 16740244 18186713) (.lf 19568504 21244292))) (.lf 31002604 33665736)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p4 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16731986 18161360) (.lf 19558851 21217431)) (.spT (.lf 16723832 18134255) (.lf 19549320 21188836))) (.lf 30957109 33582520)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p5 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16715646 18121060) (.lf 19539751 21174146)) (.spT (.lf 16699354 18085946) (.lf 19520706 21136056))) (.lf 30926877 33428667)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p6 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16691208 18067442) (.lf 19511184 21116065)) (.spT (.lf 16674940 18032380) (.lf 19492167 21078031))) (.lf 30881663 33432003)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p7 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16666770 18019428) (.lf 19482617 21063587)) (.spT (.lf 16650526 17984417) (.lf 19463628 21025609))) (.lf 30836448 33263287)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p8 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16642465 17962663) (.lf 19454206 21002383)) (.spT (.lf 16626245 17946665) (.lf 19435245 20983422))) (.lf 30791480 33181037)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p9 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16618099 17914785) (.lf 19425723 20950054)) (.spT (.lf 16618099 17895851) (.lf 19425723 20931120))) (.lf 30746397 33110877)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p10 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16601854 17871903) (.lf 19406734 20904205)) (.spT (.lf 16585673 17846486) (.lf 19387819 20875833))) (.lf 30716342 33043683)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p11 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16577575 17830633) (.lf 19378352 20858500)) (.spT (.lf 16569492 17803764) (.lf 19368904 20830156))) (.lf 30686375 32976687)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p12 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16561441 17781513) (.lf 19359492 20806434)) (.spT (.lf 16545299 17765593) (.lf 19340623 20787565))) (.lf 30641570 32906927)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p13 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16545275 17738836) (.lf 19340596 20760804)) (.spT (.lf 16529149 17722931) (.lf 19321745 20741954))) (.lf 30611662 32840060)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p14 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16521059 17697857) (.lf 19312288 20715402)) (.spT (.lf 16513008 17680505) (.lf 19302876 20696580))) (.lf 30566857 32758156)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_98_p15 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16504925 17655231) (.lf 19293428 20669829)) (.spT (.lf 16496882 17637896) (.lf 19284026 20651025))) (.lf 30537006 32691420)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_98 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16830345 18288656) (.lf 19673828 21439542)) (.spT (.lf 16822143 18338242) (.lf 19664240 21410779))) (.lf 31039921 33915671)) (.spT (.spC (.spT (.lf 16816491 18319159) (.lf 19657633 21390664)) (.spT (.lf 16800020 18293288) (.lf 19638380 21361784))) (.lf 31108711 33835271))) (.spC (.spT (.spC (.spT (.lf 16783694 18263088) (.lf 19619296 21328603)) (.spT (.lf 16775475 18235765) (.lf 19609688 21299779))) (.lf 31048040 33748939)) (.spT (.spC (.spT (.lf 16756576 18212367) (.lf 19587595 21272928)) (.spT (.lf 16740244 18186713) (.lf 19568504 21244292))) (.lf 31002604 33665736)))) (.spC (.spC (.spT (.spC (.spT (.lf 16731986 18161360) (.lf 19558851 21217431)) (.spT (.lf 16723832 18134255) (.lf 19549320 21188836))) (.lf 30957109 33582520)) (.spT (.spC (.spT (.lf 16715646 18121060) (.lf 19539751 21174146)) (.spT (.lf 16699354 18085946) (.lf 19520706 21136056))) (.lf 30926877 33428667))) (.spC (.spT (.spC (.spT (.lf 16691208 18067442) (.lf 19511184 21116065)) (.spT (.lf 16674940 18032380) (.lf 19492167 21078031))) (.lf 30881663 33432003)) (.spT (.spC (.spT (.lf 16666770 18019428) (.lf 19482617 21063587)) (.spT (.lf 16650526 17984417) (.lf 19463628 21025609))) (.lf 30836448 33263287))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16642465 17962663) (.lf 19454206 21002383)) (.spT (.lf 16626245 17946665) (.lf 19435245 20983422))) (.lf 30791480 33181037)) (.spT (.spC (.spT (.lf 16618099 17914785) (.lf 19425723 20950054)) (.spT (.lf 16618099 17895851) (.lf 19425723 20931120))) (.lf 30746397 33110877))) (.spC (.spT (.spC (.spT (.lf 16601854 17871903) (.lf 19406734 20904205)) (.spT (.lf 16585673 17846486) (.lf 19387819 20875833))) (.lf 30716342 33043683)) (.spT (.spC (.spT (.lf 16577575 17830633) (.lf 19378352 20858500)) (.spT (.lf 16569492 17803764) (.lf 19368904 20830156))) (.lf 30686375 32976687)))) (.spC (.spC (.spT (.spC (.spT (.lf 16561441 17781513) (.lf 19359492 20806434)) (.spT (.lf 16545299 17765593) (.lf 19340623 20787565))) (.lf 30641570 32906927)) (.spT (.spC (.spT (.lf 16545275 17738836) (.lf 19340596 20760804)) (.spT (.lf 16529149 17722931) (.lf 19321745 20741954))) (.lf 30611662 32840060))) (.spC (.spT (.spC (.spT (.lf 16521059 17697857) (.lf 19312288 20715402)) (.spT (.lf 16513008 17680505) (.lf 19302876 20696580))) (.lf 30566857 32758156)) (.spT (.spC (.spT (.lf 16504925 17655231) (.lf 19293428 20669829)) (.spT (.lf 16496882 17637896) (.lf 19284026 20651025))) (.lf 30537006 32691420)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B5_sub_98_p0 c4_B5_sub_98_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B5_sub_98_p2 c4_B5_sub_98_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B5_sub_98_p4 c4_B5_sub_98_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B5_sub_98_p6 c4_B5_sub_98_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B5_sub_98_p8 c4_B5_sub_98_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B5_sub_98_p10 c4_B5_sub_98_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B5_sub_98_p12 c4_B5_sub_98_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B5_sub_98_p14 c4_B5_sub_98_p15))))

private theorem c4_B5_sub_99_p0 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 48431035 48431035) (.lf 49666494 55154319)) (.spT (.lf 48302426 48302426) (.lf 49569583 54984726))) (.spC (.spT (.lf 48175950 48175950) (.lf 49472862 54815511)) (.spT (.lf 48051573 48051573) (.lf 49376330 54622446)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_99_p1 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47929266 47929266) (.lf 49279984 54477927)) (.spT (.lf 47808997 47808997) (.lf 49183828 54285615))) (.spC (.spT (.lf 47690738 47690738) (.lf 49087859 54141662)) (.spT (.lf 47574459 47574459) (.lf 48992078 53950099)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_99_p2 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47460132 47460132) (.lf 48897960 53809663)) (.spT (.lf 47347730 47347730) (.lf 48826402 53666547))) (.spC (.spT (.lf 47237227 47237227) (.lf 48731201 53499927)) (.spT (.lf 47128596 47128596) (.lf 48659852 53333446)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_99_p3 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47021813 47021813) (.lf 48565183 53191443)) (.spT (.lf 46916851 46916851) (.lf 48494112 53049301))) (.spC (.spT (.lf 46813688 46813688) (.lf 48399420 52883538)) (.spT (.lf 46712299 46712299) (.lf 48328557 52765433)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_99_p4 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46612662 46612662) (.lf 48257672 52600482)) (.spT (.lf 46514754 46514754) (.lf 48187017 52459171))) (.spC (.spT (.lf 46418553 46418553) (.lf 48116568 52341687)) (.spT (.lf 46324039 46324039) (.lf 48046119 52200789)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_99_p5 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46231190 46231190) (.lf 47975739 52060211)) (.spT (.lf 46139986 46139986) (.lf 47905496 51919726))) (.spC (.spT (.lf 46050408 46050408) (.lf 47835459 51802997)) (.spT (.lf 45962435 45962435) (.lf 47788767 51662923)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_99_p6 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45876050 45876050) (.lf 47719363 51546914)) (.spT (.lf 45791234 45791234) (.lf 47649530 51407248))) (.spC (.spT (.lf 45707969 45707969) (.lf 47579788 51290996)) (.spT (.lf 45626238 45626238) (.lf 47533323 51174834)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_99_p7 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45546023 45546023) (.lf 47486813 51058695)) (.spT (.lf 45467309 45467309) (.lf 47417320 50942873))) (.spC (.spT (.lf 45390078 45390078) (.lf 47371037 50827142)) (.spT (.lf 45314315 45314315) (.lf 47324798 50711546)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_99 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 48431035 48431035) (.lf 49666494 55154319)) (.spT (.lf 48302426 48302426) (.lf 49569583 54984726))) (.spC (.spT (.lf 48175950 48175950) (.lf 49472862 54815511)) (.spT (.lf 48051573 48051573) (.lf 49376330 54622446)))) (.spC (.spC (.spT (.lf 47929266 47929266) (.lf 49279984 54477927)) (.spT (.lf 47808997 47808997) (.lf 49183828 54285615))) (.spC (.spT (.lf 47690738 47690738) (.lf 49087859 54141662)) (.spT (.lf 47574459 47574459) (.lf 48992078 53950099))))) (.spC (.spC (.spC (.spT (.lf 47460132 47460132) (.lf 48897960 53809663)) (.spT (.lf 47347730 47347730) (.lf 48826402 53666547))) (.spC (.spT (.lf 47237227 47237227) (.lf 48731201 53499927)) (.spT (.lf 47128596 47128596) (.lf 48659852 53333446)))) (.spC (.spC (.spT (.lf 47021813 47021813) (.lf 48565183 53191443)) (.spT (.lf 46916851 46916851) (.lf 48494112 53049301))) (.spC (.spT (.lf 46813688 46813688) (.lf 48399420 52883538)) (.spT (.lf 46712299 46712299) (.lf 48328557 52765433)))))) (.spC (.spC (.spC (.spC (.spT (.lf 46612662 46612662) (.lf 48257672 52600482)) (.spT (.lf 46514754 46514754) (.lf 48187017 52459171))) (.spC (.spT (.lf 46418553 46418553) (.lf 48116568 52341687)) (.spT (.lf 46324039 46324039) (.lf 48046119 52200789)))) (.spC (.spC (.spT (.lf 46231190 46231190) (.lf 47975739 52060211)) (.spT (.lf 46139986 46139986) (.lf 47905496 51919726))) (.spC (.spT (.lf 46050408 46050408) (.lf 47835459 51802997)) (.spT (.lf 45962435 45962435) (.lf 47788767 51662923))))) (.spC (.spC (.spC (.spT (.lf 45876050 45876050) (.lf 47719363 51546914)) (.spT (.lf 45791234 45791234) (.lf 47649530 51407248))) (.spC (.spT (.lf 45707969 45707969) (.lf 47579788 51290996)) (.spT (.lf 45626238 45626238) (.lf 47533323 51174834)))) (.spC (.spC (.spT (.lf 45546023 45546023) (.lf 47486813 51058695)) (.spT (.lf 45467309 45467309) (.lf 47417320 50942873))) (.spC (.spT (.lf 45390078 45390078) (.lf 47371037 50827142)) (.spT (.lf 45314315 45314315) (.lf 47324798 50711546))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B5_sub_99_p0 c4_B5_sub_99_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B5_sub_99_p2 c4_B5_sub_99_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B5_sub_99_p4 c4_B5_sub_99_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B5_sub_99_p6 c4_B5_sub_99_p7)))

private theorem c4_B5_sub_100_p0 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73059634 81168296) (.lf 84822069 94256076)) (.spT (.lf 72775078 80641126) (.lf 84491701 93677932))) (.spC (.spT (.lf 72584572 80210163) (.lf 84079866 93019205)) (.spT (.lf 72372129 79755478) (.lf 83833779 92527031)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_100_p1 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72089958 79232628) (.lf 83506919 91954385)) (.spT (.lf 71808905 78712490) (.lf 83181356 91384650))) (.spC (.spT (.lf 71599073 78263075) (.lf 82938292 90898205)) (.spT (.lf 71389719 77815001) (.lf 82695783 90413186)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_100_p2 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70861311 77292522) (.lf 82456798 89854300)) (.spT (.lf 70906160 77180557) (.lf 82135642 89372566))) (.spC (.spT (.lf 70447321 76483280) (.lf 81975064 88971669)) (.spT (.lf 70560613 76359688) (.lf 81735371 88492283)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_100_p3 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70353953 75996651) (.lf 81495982 88093711)) (.spT (.lf 70148039 75555008) (.lf 81257457 87616661))) (.spC (.spT (.lf 70011764 75183218) (.lf 81099600 87221440)) (.spT (.lf 69875156 74811100) (.lf 80941357 86825833)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_100 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 73059634 81168296) (.lf 84822069 94256076)) (.spT (.lf 72775078 80641126) (.lf 84491701 93677932))) (.spC (.spT (.lf 72584572 80210163) (.lf 84079866 93019205)) (.spT (.lf 72372129 79755478) (.lf 83833779 92527031)))) (.spC (.spC (.spT (.lf 72089958 79232628) (.lf 83506919 91954385)) (.spT (.lf 71808905 78712490) (.lf 83181356 91384650))) (.spC (.spT (.lf 71599073 78263075) (.lf 82938292 90898205)) (.spT (.lf 71389719 77815001) (.lf 82695783 90413186))))) (.spC (.spC (.spC (.spT (.lf 70861311 77292522) (.lf 82456798 89854300)) (.spT (.lf 70906160 77180557) (.lf 82135642 89372566))) (.spC (.spT (.lf 70447321 76483280) (.lf 81975064 88971669)) (.spT (.lf 70560613 76359688) (.lf 81735371 88492283)))) (.spC (.spC (.spT (.lf 70353953 75996651) (.lf 81495982 88093711)) (.spT (.lf 70148039 75555008) (.lf 81257457 87616661))) (.spC (.spT (.lf 70011764 75183218) (.lf 81099600 87221440)) (.spT (.lf 69875156 74811100) (.lf 80941357 86825833)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B5_sub_100_p0 c4_B5_sub_100_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B5_sub_100_p2 c4_B5_sub_100_p3))

private theorem c4_B5_sub_101_p0 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 131669426 146685594) (.lf 154620977 172053098)) (.spT (.lf 130518916 144655490) (.lf 153269920 169801336))) (.spC (.spT (.lf 129631012 142743238) (.lf 152227244 167718020)) (.spT (.lf 128748311 140988247) (.lf 151190677 165792967)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_101_p1 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 127871383 139393785) (.lf 150160890 164029556)) (.spT (.lf 127123597 137781586) (.lf 149282756 162273288))) (.spC (.spT (.lf 126629913 136423373) (.lf 148703017 160819962)) (.spT (.lf 126012808 134947983) (.lf 147978344 159225680)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_101 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 131669426 146685594) (.lf 154620977 172053098)) (.spT (.lf 130518916 144655490) (.lf 153269920 169801336))) (.spC (.spT (.lf 129631012 142743238) (.lf 152227244 167718020)) (.spT (.lf 128748311 140988247) (.lf 151190677 165792967)))) (.spC (.spC (.spT (.lf 127871383 139393785) (.lf 150160890 164029556)) (.spT (.lf 127123597 137781586) (.lf 149282756 162273288))) (.spC (.spT (.lf 126629913 136423373) (.lf 148703017 160819962)) (.spT (.lf 126012808 134947983) (.lf 147978344 159225680))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B5_sub_101_p0 c4_B5_sub_101_p1)

private theorem c4_B5_sub_102_p0 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 246097274 273003577) (.lf 291670843 325413181)) (.spT (.spC (.lf 242516809 267807483) (.lf 242516809 267807483)) (.lf 287427329 317209055))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_102_p1 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 239700269 261697347) (.lf 284089208 310525180)) (.spT (.lf 237373082 256103479) (.lf 281331060 304457255))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_102 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 246097274 273003577) (.lf 291670843 325413181)) (.spT (.spC (.lf 242516809 267807483) (.lf 242516809 267807483)) (.lf 287427329 317209055))) (.spC (.spT (.lf 239700269 261697347) (.lf 284089208 310525180)) (.spT (.lf 237373082 256103479) (.lf 281331060 304457255)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B5_sub_102_p0 c4_B5_sub_102_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16830345 18288656) (.lf 19673828 21439542)) (.spT (.lf 16822143 18338242) (.lf 19664240 21410779))) (.lf 31039921 33915671)) (.spT (.spC (.spT (.lf 16816491 18319159) (.lf 19657633 21390664)) (.spT (.lf 16800020 18293288) (.lf 19638380 21361784))) (.lf 31108711 33835271))) (.spC (.spT (.spC (.spT (.lf 16783694 18263088) (.lf 19619296 21328603)) (.spT (.lf 16775475 18235765) (.lf 19609688 21299779))) (.lf 31048040 33748939)) (.spT (.spC (.spT (.lf 16756576 18212367) (.lf 19587595 21272928)) (.spT (.lf 16740244 18186713) (.lf 19568504 21244292))) (.lf 31002604 33665736)))) (.spC (.spC (.spT (.spC (.spT (.lf 16731986 18161360) (.lf 19558851 21217431)) (.spT (.lf 16723832 18134255) (.lf 19549320 21188836))) (.lf 30957109 33582520)) (.spT (.spC (.spT (.lf 16715646 18121060) (.lf 19539751 21174146)) (.spT (.lf 16699354 18085946) (.lf 19520706 21136056))) (.lf 30926877 33428667))) (.spC (.spT (.spC (.spT (.lf 16691208 18067442) (.lf 19511184 21116065)) (.spT (.lf 16674940 18032380) (.lf 19492167 21078031))) (.lf 30881663 33432003)) (.spT (.spC (.spT (.lf 16666770 18019428) (.lf 19482617 21063587)) (.spT (.lf 16650526 17984417) (.lf 19463628 21025609))) (.lf 30836448 33263287))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16642465 17962663) (.lf 19454206 21002383)) (.spT (.lf 16626245 17946665) (.lf 19435245 20983422))) (.lf 30791480 33181037)) (.spT (.spC (.spT (.lf 16618099 17914785) (.lf 19425723 20950054)) (.spT (.lf 16618099 17895851) (.lf 19425723 20931120))) (.lf 30746397 33110877))) (.spC (.spT (.spC (.spT (.lf 16601854 17871903) (.lf 19406734 20904205)) (.spT (.lf 16585673 17846486) (.lf 19387819 20875833))) (.lf 30716342 33043683)) (.spT (.spC (.spT (.lf 16577575 17830633) (.lf 19378352 20858500)) (.spT (.lf 16569492 17803764) (.lf 19368904 20830156))) (.lf 30686375 32976687)))) (.spC (.spC (.spT (.spC (.spT (.lf 16561441 17781513) (.lf 19359492 20806434)) (.spT (.lf 16545299 17765593) (.lf 19340623 20787565))) (.lf 30641570 32906927)) (.spT (.spC (.spT (.lf 16545275 17738836) (.lf 19340596 20760804)) (.spT (.lf 16529149 17722931) (.lf 19321745 20741954))) (.lf 30611662 32840060))) (.spC (.spT (.spC (.spT (.lf 16521059 17697857) (.lf 19312288 20715402)) (.spT (.lf 16513008 17680505) (.lf 19302876 20696580))) (.lf 30566857 32758156)) (.spT (.spC (.spT (.lf 16504925 17655231) (.lf 19293428 20669829)) (.spT (.lf 16496882 17637896) (.lf 19284026 20651025))) (.lf 30537006 32691420)))))) = true) ∧
    (evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 48431035 48431035) (.lf 49666494 55154319)) (.spT (.lf 48302426 48302426) (.lf 49569583 54984726))) (.spC (.spT (.lf 48175950 48175950) (.lf 49472862 54815511)) (.spT (.lf 48051573 48051573) (.lf 49376330 54622446)))) (.spC (.spC (.spT (.lf 47929266 47929266) (.lf 49279984 54477927)) (.spT (.lf 47808997 47808997) (.lf 49183828 54285615))) (.spC (.spT (.lf 47690738 47690738) (.lf 49087859 54141662)) (.spT (.lf 47574459 47574459) (.lf 48992078 53950099))))) (.spC (.spC (.spC (.spT (.lf 47460132 47460132) (.lf 48897960 53809663)) (.spT (.lf 47347730 47347730) (.lf 48826402 53666547))) (.spC (.spT (.lf 47237227 47237227) (.lf 48731201 53499927)) (.spT (.lf 47128596 47128596) (.lf 48659852 53333446)))) (.spC (.spC (.spT (.lf 47021813 47021813) (.lf 48565183 53191443)) (.spT (.lf 46916851 46916851) (.lf 48494112 53049301))) (.spC (.spT (.lf 46813688 46813688) (.lf 48399420 52883538)) (.spT (.lf 46712299 46712299) (.lf 48328557 52765433)))))) (.spC (.spC (.spC (.spC (.spT (.lf 46612662 46612662) (.lf 48257672 52600482)) (.spT (.lf 46514754 46514754) (.lf 48187017 52459171))) (.spC (.spT (.lf 46418553 46418553) (.lf 48116568 52341687)) (.spT (.lf 46324039 46324039) (.lf 48046119 52200789)))) (.spC (.spC (.spT (.lf 46231190 46231190) (.lf 47975739 52060211)) (.spT (.lf 46139986 46139986) (.lf 47905496 51919726))) (.spC (.spT (.lf 46050408 46050408) (.lf 47835459 51802997)) (.spT (.lf 45962435 45962435) (.lf 47788767 51662923))))) (.spC (.spC (.spC (.spT (.lf 45876050 45876050) (.lf 47719363 51546914)) (.spT (.lf 45791234 45791234) (.lf 47649530 51407248))) (.spC (.spT (.lf 45707969 45707969) (.lf 47579788 51290996)) (.spT (.lf 45626238 45626238) (.lf 47533323 51174834)))) (.spC (.spC (.spT (.lf 45546023 45546023) (.lf 47486813 51058695)) (.spT (.lf 45467309 45467309) (.lf 47417320 50942873))) (.spC (.spT (.lf 45390078 45390078) (.lf 47371037 50827142)) (.spT (.lf 45314315 45314315) (.lf 47324798 50711546))))))) = true) ∧
    (evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 73059634 81168296) (.lf 84822069 94256076)) (.spT (.lf 72775078 80641126) (.lf 84491701 93677932))) (.spC (.spT (.lf 72584572 80210163) (.lf 84079866 93019205)) (.spT (.lf 72372129 79755478) (.lf 83833779 92527031)))) (.spC (.spC (.spT (.lf 72089958 79232628) (.lf 83506919 91954385)) (.spT (.lf 71808905 78712490) (.lf 83181356 91384650))) (.spC (.spT (.lf 71599073 78263075) (.lf 82938292 90898205)) (.spT (.lf 71389719 77815001) (.lf 82695783 90413186))))) (.spC (.spC (.spC (.spT (.lf 70861311 77292522) (.lf 82456798 89854300)) (.spT (.lf 70906160 77180557) (.lf 82135642 89372566))) (.spC (.spT (.lf 70447321 76483280) (.lf 81975064 88971669)) (.spT (.lf 70560613 76359688) (.lf 81735371 88492283)))) (.spC (.spC (.spT (.lf 70353953 75996651) (.lf 81495982 88093711)) (.spT (.lf 70148039 75555008) (.lf 81257457 87616661))) (.spC (.spT (.lf 70011764 75183218) (.lf 81099600 87221440)) (.spT (.lf 69875156 74811100) (.lf 80941357 86825833)))))) = true) ∧
    (evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 131669426 146685594) (.lf 154620977 172053098)) (.spT (.lf 130518916 144655490) (.lf 153269920 169801336))) (.spC (.spT (.lf 129631012 142743238) (.lf 152227244 167718020)) (.spT (.lf 128748311 140988247) (.lf 151190677 165792967)))) (.spC (.spC (.spT (.lf 127871383 139393785) (.lf 150160890 164029556)) (.spT (.lf 127123597 137781586) (.lf 149282756 162273288))) (.spC (.spT (.lf 126629913 136423373) (.lf 148703017 160819962)) (.spT (.lf 126012808 134947983) (.lf 147978344 159225680))))) = true) ∧
    (evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 246097274 273003577) (.lf 291670843 325413181)) (.spT (.spC (.lf 242516809 267807483) (.lf 242516809 267807483)) (.lf 287427329 317209055))) (.spC (.spT (.lf 239700269 261697347) (.lf 284089208 310525180)) (.spT (.lf 237373082 256103479) (.lf 281331060 304457255)))) = true) :=
  ⟨c4_B5_sub_98, c4_B5_sub_99, c4_B5_sub_100, c4_B5_sub_101, c4_B5_sub_102⟩
