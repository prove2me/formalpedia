-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:10:10.749983+00:00
-- url     : https://prove2.me/submissions/f9219350-f9f4-49db-a716-c2bbde0d72c8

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

private theorem c4_B2a_sub_16_p0 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13999591 13999591) (.lf 14947374 17417631)) (.spT (.lf 13933917 13933917) (.lf 14889213 17344930))) (.lf 18963376 22129394)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p1 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13869063 13869063) (.lf 14831137 17275757)) (.spT (.lf 13805011 13805011) (.lf 14773316 17210708))) (.lf 18852587 21981676)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p2 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13741747 13741747) (.lf 14699731 17122950)) (.spT (.lf 13679257 13679257) (.lf 14656833 17065753))) (.lf 24729161 24729161)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p3 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13617526 13617526) (.lf 14599705 17004002)) (.spT (.lf 13556542 13556542) (.lf 14549901 16939968))) (.lf 24617903 24617903)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p4 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13496289 13496289) (.lf 14500140 16872418)) (.spT (.lf 13436756 13436756) (.lf 14443609 16808821))) (.lf 24509568 24509568)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p5 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13377929 13377929) (.lf 14387285 16747973)) (.spT (.lf 13319795 13319795) (.lf 14338062 16677653))) (.lf 24404053 24404053)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p6 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13262344 13262344) (.lf 14289439 16621612)) (.spT (.lf 13205561 13205561) (.lf 14233457 16565630))) (.lf 24301255 24301255)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p7 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13149437 13149437) (.lf 14187976 16503656)) (.spT (.lf 13093959 13093959) (.lf 14132824 16434715))) (.lf 24201079 24201079)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p8 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13039117 13039117) (.lf 14091723 16380912)) (.spT (.lf 12984899 12984899) (.lf 14043746 16326081))) (.lf 24103433 24103433)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p9 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12931295 12931295) (.lf 13995768 16266609)) (.spT (.lf 12878295 12878295) (.lf 13948024 16212044))) (.lf 24008231 24008231)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p10 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12825888 12825888) (.lf 13900611 16150408)) (.spT (.lf 12774064 12774064) (.lf 13859887 16102896))) (.lf 23915387 23915387)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p11 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12722814 12722814) (.lf 13812607 16041454)) (.spT (.lf 12672129 12672129) (.lf 13765326 15994174))) (.lf 23824824 23824824)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p12 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12621998 12621998) (.lf 13719438 15933213)) (.spT (.lf 12572414 12572414) (.lf 13679479 15879933))) (.lf 23736463 23736463)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p13 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12523366 12523366) (.lf 13626135 15830467)) (.spT (.lf 12474847 12474847) (.lf 13592997 15777447))) (.lf 23650234 23650234)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p14 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12426847 12426847) (.lf 13546514 15725617)) (.spT (.lf 12379360 12379360) (.lf 13506942 15672856))) (.lf 23566066 23566066)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_16_p15 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12332375 12332375) (.lf 13467423 15627937)) (.spT (.lf 12285886 12285886) (.lf 13428006 15575381))) (.lf 23483892 23483892)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_16 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13999591 13999591) (.lf 14947374 17417631)) (.spT (.lf 13933917 13933917) (.lf 14889213 17344930))) (.lf 18963376 22129394)) (.spT (.spC (.spT (.lf 13869063 13869063) (.lf 14831137 17275757)) (.spT (.lf 13805011 13805011) (.lf 14773316 17210708))) (.lf 18852587 21981676))) (.spC (.spT (.spC (.spT (.lf 13741747 13741747) (.lf 14699731 17122950)) (.spT (.lf 13679257 13679257) (.lf 14656833 17065753))) (.lf 24729161 24729161)) (.spT (.spC (.spT (.lf 13617526 13617526) (.lf 14599705 17004002)) (.spT (.lf 13556542 13556542) (.lf 14549901 16939968))) (.lf 24617903 24617903)))) (.spC (.spC (.spT (.spC (.spT (.lf 13496289 13496289) (.lf 14500140 16872418)) (.spT (.lf 13436756 13436756) (.lf 14443609 16808821))) (.lf 24509568 24509568)) (.spT (.spC (.spT (.lf 13377929 13377929) (.lf 14387285 16747973)) (.spT (.lf 13319795 13319795) (.lf 14338062 16677653))) (.lf 24404053 24404053))) (.spC (.spT (.spC (.spT (.lf 13262344 13262344) (.lf 14289439 16621612)) (.spT (.lf 13205561 13205561) (.lf 14233457 16565630))) (.lf 24301255 24301255)) (.spT (.spC (.spT (.lf 13149437 13149437) (.lf 14187976 16503656)) (.spT (.lf 13093959 13093959) (.lf 14132824 16434715))) (.lf 24201079 24201079))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13039117 13039117) (.lf 14091723 16380912)) (.spT (.lf 12984899 12984899) (.lf 14043746 16326081))) (.lf 24103433 24103433)) (.spT (.spC (.spT (.lf 12931295 12931295) (.lf 13995768 16266609)) (.spT (.lf 12878295 12878295) (.lf 13948024 16212044))) (.lf 24008231 24008231))) (.spC (.spT (.spC (.spT (.lf 12825888 12825888) (.lf 13900611 16150408)) (.spT (.lf 12774064 12774064) (.lf 13859887 16102896))) (.lf 23915387 23915387)) (.spT (.spC (.spT (.lf 12722814 12722814) (.lf 13812607 16041454)) (.spT (.lf 12672129 12672129) (.lf 13765326 15994174))) (.lf 23824824 23824824)))) (.spC (.spC (.spT (.spC (.spT (.lf 12621998 12621998) (.lf 13719438 15933213)) (.spT (.lf 12572414 12572414) (.lf 13679479 15879933))) (.lf 23736463 23736463)) (.spT (.spC (.spT (.lf 12523366 12523366) (.lf 13626135 15830467)) (.spT (.lf 12474847 12474847) (.lf 13592997 15777447))) (.lf 23650234 23650234))) (.spC (.spT (.spC (.spT (.lf 12426847 12426847) (.lf 13546514 15725617)) (.spT (.lf 12379360 12379360) (.lf 13506942 15672856))) (.lf 23566066 23566066)) (.spT (.spC (.spT (.lf 12332375 12332375) (.lf 13467423 15627937)) (.spT (.lf 12285886 12285886) (.lf 13428006 15575381))) (.lf 23483892 23483892)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩) (by decide +kernel) c4_B2a_sub_16_p0 c4_B2a_sub_16_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩) (by decide +kernel) c4_B2a_sub_16_p2 c4_B2a_sub_16_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩) (by decide +kernel) c4_B2a_sub_16_p4 c4_B2a_sub_16_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩) (by decide +kernel) c4_B2a_sub_16_p6 c4_B2a_sub_16_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩) (by decide +kernel) c4_B2a_sub_16_p8 c4_B2a_sub_16_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩) (by decide +kernel) c4_B2a_sub_16_p10 c4_B2a_sub_16_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩) (by decide +kernel) c4_B2a_sub_16_p12 c4_B2a_sub_16_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩) (by decide +kernel) c4_B2a_sub_16_p14 c4_B2a_sub_16_p15))))

private theorem c4_B2a_sub_17_p0 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12239885 12239885) (.lf 13387762 15524546)) (.spT (.lf 12194363 12194363) (.lf 13348521 15478765))) (.lf 23403649 23403649)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p1 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12149315 12149315) (.lf 13302995 15423552)) (.spT (.lf 12104731 12104731) (.lf 13276962 15384502))) (.lf 23325275 23325275)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p2 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12060605 12060605) (.lf 13231392 15329266)) (.spT (.lf 12016931 12016931) (.lf 13192891 15290766))) (.lf 23248713 23248713)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p3 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11973701 11973701) (.lf 13154241 15242237)) (.spT (.lf 11930908 11930908) (.lf 13115890 15197494))) (.lf 23173904 23173904)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p4 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11888546 11888546) (.lf 13077984 15151649)) (.spT (.lf 11846608 11846608) (.lf 13039782 15107079))) (.lf 23100797 23100797)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p5 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11805088 11805088) (.lf 13001629 15061143)) (.spT (.lf 11763980 11763980) (.lf 12963576 15010405))) (.lf 23029338 23029338)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p6 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11723278 11723278) (.lf 12931889 14977345)) (.spT (.lf 11682975 11682975) (.lf 12893984 14933123))) (.lf 22959479 22959479)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p7 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11643067 11643067) (.lf 12862593 14890506)) (.spT (.lf 11603546 11603546) (.lf 12824836 14840163))) (.lf 22891172 22891172)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p8 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11564409 11564409) (.lf 12796561 14804100)) (.spT (.lf 11525648 11525648) (.lf 12759144 14760447))) (.lf 22824370 22824370)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p9 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11487258 11487258) (.lf 12736292 14723555)) (.spT (.lf 11449236 11449236) (.lf 12686831 14686459))) (.lf 22759029 22759029)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p10 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11411574 11411574) (.lf 12661961 14647740)) (.spT (.lf 11374268 11374268) (.lf 12625010 14604630))) (.lf 22695108 22695108)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p11 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11337313 11337313) (.lf 12594196 14565860)) (.spT (.lf 11300704 11300704) (.lf 12557371 14529035))) (.lf 20949410 24242687)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p12 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10471677 12037914) (.lf 12526866 14484568)) (.spT (.lf 10353549 12005993) (.lf 12502399 14447868))) (.lf 20878110 24152927)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p13 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10328326 11975654) (.lf 12471941 14411580)) (.spT (.lf 10298038 11946222) (.lf 12435367 14375005))) (.lf 20806888 24071340)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p14 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10278025 11913161) (.lf 12411200 14337224)) (.spT (.lf 10237798 11874072) (.lf 12362624 14288647))) (.lf 20855350 24101025)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_17_p15 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10220577 11851469) (.lf 12341829 14261983)) (.spT (.lf 10200731 11820203) (.lf 12317864 14226036))) (.lf 20794310 24030001)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_17 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12239885 12239885) (.lf 13387762 15524546)) (.spT (.lf 12194363 12194363) (.lf 13348521 15478765))) (.lf 23403649 23403649)) (.spT (.spC (.spT (.lf 12149315 12149315) (.lf 13302995 15423552)) (.spT (.lf 12104731 12104731) (.lf 13276962 15384502))) (.lf 23325275 23325275))) (.spC (.spT (.spC (.spT (.lf 12060605 12060605) (.lf 13231392 15329266)) (.spT (.lf 12016931 12016931) (.lf 13192891 15290766))) (.lf 23248713 23248713)) (.spT (.spC (.spT (.lf 11973701 11973701) (.lf 13154241 15242237)) (.spT (.lf 11930908 11930908) (.lf 13115890 15197494))) (.lf 23173904 23173904)))) (.spC (.spC (.spT (.spC (.spT (.lf 11888546 11888546) (.lf 13077984 15151649)) (.spT (.lf 11846608 11846608) (.lf 13039782 15107079))) (.lf 23100797 23100797)) (.spT (.spC (.spT (.lf 11805088 11805088) (.lf 13001629 15061143)) (.spT (.lf 11763980 11763980) (.lf 12963576 15010405))) (.lf 23029338 23029338))) (.spC (.spT (.spC (.spT (.lf 11723278 11723278) (.lf 12931889 14977345)) (.spT (.lf 11682975 11682975) (.lf 12893984 14933123))) (.lf 22959479 22959479)) (.spT (.spC (.spT (.lf 11643067 11643067) (.lf 12862593 14890506)) (.spT (.lf 11603546 11603546) (.lf 12824836 14840163))) (.lf 22891172 22891172))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11564409 11564409) (.lf 12796561 14804100)) (.spT (.lf 11525648 11525648) (.lf 12759144 14760447))) (.lf 22824370 22824370)) (.spT (.spC (.spT (.lf 11487258 11487258) (.lf 12736292 14723555)) (.spT (.lf 11449236 11449236) (.lf 12686831 14686459))) (.lf 22759029 22759029))) (.spC (.spT (.spC (.spT (.lf 11411574 11411574) (.lf 12661961 14647740)) (.spT (.lf 11374268 11374268) (.lf 12625010 14604630))) (.lf 22695108 22695108)) (.spT (.spC (.spT (.lf 11337313 11337313) (.lf 12594196 14565860)) (.spT (.lf 11300704 11300704) (.lf 12557371 14529035))) (.lf 20949410 24242687)))) (.spC (.spC (.spT (.spC (.spT (.lf 10471677 12037914) (.lf 12526866 14484568)) (.spT (.lf 10353549 12005993) (.lf 12502399 14447868))) (.lf 20878110 24152927)) (.spT (.spC (.spT (.lf 10328326 11975654) (.lf 12471941 14411580)) (.spT (.lf 10298038 11946222) (.lf 12435367 14375005))) (.lf 20806888 24071340))) (.spC (.spT (.spC (.spT (.lf 10278025 11913161) (.lf 12411200 14337224)) (.spT (.lf 10237798 11874072) (.lf 12362624 14288647))) (.lf 20855350 24101025)) (.spT (.spC (.spT (.lf 10220577 11851469) (.lf 12341829 14261983)) (.spT (.lf 10200731 11820203) (.lf 12317864 14226036))) (.lf 20794310 24030001)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) c4_B2a_sub_17_p0 c4_B2a_sub_17_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) c4_B2a_sub_17_p2 c4_B2a_sub_17_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) c4_B2a_sub_17_p4 c4_B2a_sub_17_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) c4_B2a_sub_17_p6 c4_B2a_sub_17_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) c4_B2a_sub_17_p8 c4_B2a_sub_17_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) c4_B2a_sub_17_p10 c4_B2a_sub_17_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) c4_B2a_sub_17_p12 c4_B2a_sub_17_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) c4_B2a_sub_17_p14 c4_B2a_sub_17_p15))))

private theorem c4_B2a_sub_18_p0 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10181974 11784218) (.lf 12295214 14185627)) (.spT (.lf 10152318 11719450) (.lf 12259403 14161753))) (.lf 20715771 23940626)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_18_p1 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10127532 11729173) (.lf 12229473 14117742)) (.spT (.lf 10102891 11657574) (.lf 12199717 14087987))) (.lf 20655139 23862043)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_18_p2 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10078240 11627983) (.lf 12169950 14052465)) (.spT (.lf 10053683 11598306) (.lf 12140296 14016880))) (.lf 20584658 23781308)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_18_p3 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10034061 11521545) (.lf 12116602 13982730)) (.spT (.lf 10014463 11496771) (.lf 12092937 13953148))) (.lf 20534452 23705593)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_18_p4 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9990010 11462910) (.lf 12063408 13913289)) (.spT (.lf 9965597 11439417) (.lf 12033928 13883809))) (.lf 20464287 23688765)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_18_p5 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9853262 11412497) (.lf 12011595 13852352)) (.spT (.lf 9824479 11384537) (.lf 11976508 13817265))) (.lf 20467789 23674356)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_18_p6 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9805735 11360862) (.lf 11953658 13788948)) (.spT (.lf 9786713 11330789) (.lf 11930469 13754166))) (.lf 20397962 23594219)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_18_p7 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9757544 11306483) (.lf 11894911 13722637)) (.spT (.spC (.lf 9738468 11276324) (.lf 9738468 11276324)) (.lf 11871656 13687755))) (.lf 20348211 23527001)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_18 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10181974 11784218) (.lf 12295214 14185627)) (.spT (.lf 10152318 11719450) (.lf 12259403 14161753))) (.lf 20715771 23940626)) (.spT (.spC (.spT (.lf 10127532 11729173) (.lf 12229473 14117742)) (.spT (.lf 10102891 11657574) (.lf 12199717 14087987))) (.lf 20655139 23862043))) (.spC (.spT (.spC (.spT (.lf 10078240 11627983) (.lf 12169950 14052465)) (.spT (.lf 10053683 11598306) (.lf 12140296 14016880))) (.lf 20584658 23781308)) (.spT (.spC (.spT (.lf 10034061 11521545) (.lf 12116602 13982730)) (.spT (.lf 10014463 11496771) (.lf 12092937 13953148))) (.lf 20534452 23705593)))) (.spC (.spC (.spT (.spC (.spT (.lf 9990010 11462910) (.lf 12063408 13913289)) (.spT (.lf 9965597 11439417) (.lf 12033928 13883809))) (.lf 20464287 23688765)) (.spT (.spC (.spT (.lf 9853262 11412497) (.lf 12011595 13852352)) (.spT (.lf 9824479 11384537) (.lf 11976508 13817265))) (.lf 20467789 23674356))) (.spC (.spT (.spC (.spT (.lf 9805735 11360862) (.lf 11953658 13788948)) (.spT (.lf 9786713 11330789) (.lf 11930469 13754166))) (.lf 20397962 23594219)) (.spT (.spC (.spT (.lf 9757544 11306483) (.lf 11894911 13722637)) (.spT (.spC (.lf 9738468 11276324) (.lf 9738468 11276324)) (.lf 11871656 13687755))) (.lf 20348211 23527001))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) c4_B2a_sub_18_p0 c4_B2a_sub_18_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) c4_B2a_sub_18_p2 c4_B2a_sub_18_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) c4_B2a_sub_18_p4 c4_B2a_sub_18_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B2a_sub_18_p6 c4_B2a_sub_18_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13999591 13999591) (.lf 14947374 17417631)) (.spT (.lf 13933917 13933917) (.lf 14889213 17344930))) (.lf 18963376 22129394)) (.spT (.spC (.spT (.lf 13869063 13869063) (.lf 14831137 17275757)) (.spT (.lf 13805011 13805011) (.lf 14773316 17210708))) (.lf 18852587 21981676))) (.spC (.spT (.spC (.spT (.lf 13741747 13741747) (.lf 14699731 17122950)) (.spT (.lf 13679257 13679257) (.lf 14656833 17065753))) (.lf 24729161 24729161)) (.spT (.spC (.spT (.lf 13617526 13617526) (.lf 14599705 17004002)) (.spT (.lf 13556542 13556542) (.lf 14549901 16939968))) (.lf 24617903 24617903)))) (.spC (.spC (.spT (.spC (.spT (.lf 13496289 13496289) (.lf 14500140 16872418)) (.spT (.lf 13436756 13436756) (.lf 14443609 16808821))) (.lf 24509568 24509568)) (.spT (.spC (.spT (.lf 13377929 13377929) (.lf 14387285 16747973)) (.spT (.lf 13319795 13319795) (.lf 14338062 16677653))) (.lf 24404053 24404053))) (.spC (.spT (.spC (.spT (.lf 13262344 13262344) (.lf 14289439 16621612)) (.spT (.lf 13205561 13205561) (.lf 14233457 16565630))) (.lf 24301255 24301255)) (.spT (.spC (.spT (.lf 13149437 13149437) (.lf 14187976 16503656)) (.spT (.lf 13093959 13093959) (.lf 14132824 16434715))) (.lf 24201079 24201079))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13039117 13039117) (.lf 14091723 16380912)) (.spT (.lf 12984899 12984899) (.lf 14043746 16326081))) (.lf 24103433 24103433)) (.spT (.spC (.spT (.lf 12931295 12931295) (.lf 13995768 16266609)) (.spT (.lf 12878295 12878295) (.lf 13948024 16212044))) (.lf 24008231 24008231))) (.spC (.spT (.spC (.spT (.lf 12825888 12825888) (.lf 13900611 16150408)) (.spT (.lf 12774064 12774064) (.lf 13859887 16102896))) (.lf 23915387 23915387)) (.spT (.spC (.spT (.lf 12722814 12722814) (.lf 13812607 16041454)) (.spT (.lf 12672129 12672129) (.lf 13765326 15994174))) (.lf 23824824 23824824)))) (.spC (.spC (.spT (.spC (.spT (.lf 12621998 12621998) (.lf 13719438 15933213)) (.spT (.lf 12572414 12572414) (.lf 13679479 15879933))) (.lf 23736463 23736463)) (.spT (.spC (.spT (.lf 12523366 12523366) (.lf 13626135 15830467)) (.spT (.lf 12474847 12474847) (.lf 13592997 15777447))) (.lf 23650234 23650234))) (.spC (.spT (.spC (.spT (.lf 12426847 12426847) (.lf 13546514 15725617)) (.spT (.lf 12379360 12379360) (.lf 13506942 15672856))) (.lf 23566066 23566066)) (.spT (.spC (.spT (.lf 12332375 12332375) (.lf 13467423 15627937)) (.spT (.lf 12285886 12285886) (.lf 13428006 15575381))) (.lf 23483892 23483892)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12239885 12239885) (.lf 13387762 15524546)) (.spT (.lf 12194363 12194363) (.lf 13348521 15478765))) (.lf 23403649 23403649)) (.spT (.spC (.spT (.lf 12149315 12149315) (.lf 13302995 15423552)) (.spT (.lf 12104731 12104731) (.lf 13276962 15384502))) (.lf 23325275 23325275))) (.spC (.spT (.spC (.spT (.lf 12060605 12060605) (.lf 13231392 15329266)) (.spT (.lf 12016931 12016931) (.lf 13192891 15290766))) (.lf 23248713 23248713)) (.spT (.spC (.spT (.lf 11973701 11973701) (.lf 13154241 15242237)) (.spT (.lf 11930908 11930908) (.lf 13115890 15197494))) (.lf 23173904 23173904)))) (.spC (.spC (.spT (.spC (.spT (.lf 11888546 11888546) (.lf 13077984 15151649)) (.spT (.lf 11846608 11846608) (.lf 13039782 15107079))) (.lf 23100797 23100797)) (.spT (.spC (.spT (.lf 11805088 11805088) (.lf 13001629 15061143)) (.spT (.lf 11763980 11763980) (.lf 12963576 15010405))) (.lf 23029338 23029338))) (.spC (.spT (.spC (.spT (.lf 11723278 11723278) (.lf 12931889 14977345)) (.spT (.lf 11682975 11682975) (.lf 12893984 14933123))) (.lf 22959479 22959479)) (.spT (.spC (.spT (.lf 11643067 11643067) (.lf 12862593 14890506)) (.spT (.lf 11603546 11603546) (.lf 12824836 14840163))) (.lf 22891172 22891172))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11564409 11564409) (.lf 12796561 14804100)) (.spT (.lf 11525648 11525648) (.lf 12759144 14760447))) (.lf 22824370 22824370)) (.spT (.spC (.spT (.lf 11487258 11487258) (.lf 12736292 14723555)) (.spT (.lf 11449236 11449236) (.lf 12686831 14686459))) (.lf 22759029 22759029))) (.spC (.spT (.spC (.spT (.lf 11411574 11411574) (.lf 12661961 14647740)) (.spT (.lf 11374268 11374268) (.lf 12625010 14604630))) (.lf 22695108 22695108)) (.spT (.spC (.spT (.lf 11337313 11337313) (.lf 12594196 14565860)) (.spT (.lf 11300704 11300704) (.lf 12557371 14529035))) (.lf 20949410 24242687)))) (.spC (.spC (.spT (.spC (.spT (.lf 10471677 12037914) (.lf 12526866 14484568)) (.spT (.lf 10353549 12005993) (.lf 12502399 14447868))) (.lf 20878110 24152927)) (.spT (.spC (.spT (.lf 10328326 11975654) (.lf 12471941 14411580)) (.spT (.lf 10298038 11946222) (.lf 12435367 14375005))) (.lf 20806888 24071340))) (.spC (.spT (.spC (.spT (.lf 10278025 11913161) (.lf 12411200 14337224)) (.spT (.lf 10237798 11874072) (.lf 12362624 14288647))) (.lf 20855350 24101025)) (.spT (.spC (.spT (.lf 10220577 11851469) (.lf 12341829 14261983)) (.spT (.lf 10200731 11820203) (.lf 12317864 14226036))) (.lf 20794310 24030001)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10181974 11784218) (.lf 12295214 14185627)) (.spT (.lf 10152318 11719450) (.lf 12259403 14161753))) (.lf 20715771 23940626)) (.spT (.spC (.spT (.lf 10127532 11729173) (.lf 12229473 14117742)) (.spT (.lf 10102891 11657574) (.lf 12199717 14087987))) (.lf 20655139 23862043))) (.spC (.spT (.spC (.spT (.lf 10078240 11627983) (.lf 12169950 14052465)) (.spT (.lf 10053683 11598306) (.lf 12140296 14016880))) (.lf 20584658 23781308)) (.spT (.spC (.spT (.lf 10034061 11521545) (.lf 12116602 13982730)) (.spT (.lf 10014463 11496771) (.lf 12092937 13953148))) (.lf 20534452 23705593)))) (.spC (.spC (.spT (.spC (.spT (.lf 9990010 11462910) (.lf 12063408 13913289)) (.spT (.lf 9965597 11439417) (.lf 12033928 13883809))) (.lf 20464287 23688765)) (.spT (.spC (.spT (.lf 9853262 11412497) (.lf 12011595 13852352)) (.spT (.lf 9824479 11384537) (.lf 11976508 13817265))) (.lf 20467789 23674356))) (.spC (.spT (.spC (.spT (.lf 9805735 11360862) (.lf 11953658 13788948)) (.spT (.lf 9786713 11330789) (.lf 11930469 13754166))) (.lf 20397962 23594219)) (.spT (.spC (.spT (.lf 9757544 11306483) (.lf 11894911 13722637)) (.spT (.spC (.lf 9738468 11276324) (.lf 9738468 11276324)) (.lf 11871656 13687755))) (.lf 20348211 23527001))))) = true) :=
  ⟨c4_B2a_sub_16, c4_B2a_sub_17, c4_B2a_sub_18⟩
