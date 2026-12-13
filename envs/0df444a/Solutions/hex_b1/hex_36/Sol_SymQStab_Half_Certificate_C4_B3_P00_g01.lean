-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:55.032647+00:00
-- url     : https://prove2.me/submissions/7252f667-ce50-4833-9c50-b3e788d0446e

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_4_p0 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12229123 12229123) (.lf 12406208 16350392)) (.spT (.lf 12180071 12180071) (.lf 12370004 16290051))) (.lf 16140977 21297901)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p1 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12131544 12131544) (.lf 12333740 16243056)) (.spT (.lf 12083534 12083534) (.lf 12285702 16183009))) (.lf 16062317 21187778)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p2 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12036033 12036033) (.lf 12249906 16131199)) (.spT (.lf 11989033 11989033) (.lf 12214053 16071444))) (.lf 15984268 21078479)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p3 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11942526 11942526) (.lf 12169502 16017502)) (.spT (.lf 11896504 11896504) (.lf 12139893 15970127))) (.lf 15921951 20969424)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p4 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11850959 11850959) (.lf 12098471 15914672)) (.spT (.lf 11805885 11805885) (.lf 12051303 15867505))) (.lf 15852159 20868472)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p5 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11761273 11761273) (.lf 12030433 15821155)) (.spT (.lf 11717118 11717118) (.lf 11983713 15762755))) (.lf 15782734 20768191)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p6 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11673411 11673411) (.lf 11951563 15712026)) (.spT (.lf 11630146 11630146) (.lf 11916514 15659453))) (.lf 15705594 20675533)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p7 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11587316 11587316) (.lf 11878650 15609394)) (.spT (.lf 11544916 11544916) (.lf 11843917 15563083))) (.lf 15644364 20568380)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p8 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11502937 11502937) (.lf 11809248 15513649)) (.spT (.lf 11461375 11461375) (.lf 11774685 15461803))) (.lf 15568135 20477275)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p9 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11420223 11420223) (.lf 11740211 15413198)) (.spT (.lf 11379474 11379474) (.lf 11705782 15367293))) (.lf 15507381 20386144)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p10 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11339124 11339124) (.lf 11668455 15321626)) (.spT (.lf 11299166 11299166) (.lf 11640023 15276135))) (.lf 15447158 20295766)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p11 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11259594 11259594) (.lf 11611635 15228027)) (.spT (.lf 11220403 11220403) (.lf 11577650 15182713))) (.lf 15386935 20205431)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p12 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11181587 11181587) (.lf 11543706 15140732)) (.spT (.lf 11143142 11143142) (.lf 11515495 15095596))) (.lf 15326826 20115619)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p13 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11105061 11105061) (.lf 11480123 15051904)) (.spT (.lf 11067340 11067340) (.lf 11446490 15012666))) (.lf 15267073 20025988)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p14 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11029974 11029974) (.lf 11422458 14967300)) (.spT (.lf 10992957 10992957) (.lf 11394612 14928315))) (.lf 15207667 19951746)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_4_p15 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10956284 10956284) (.lf 11361284 14881156)) (.spT (.lf 10919952 10919952) (.lf 11327999 14836776))) (.lf 15148378 19862813)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_4 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12229123 12229123) (.lf 12406208 16350392)) (.spT (.lf 12180071 12180071) (.lf 12370004 16290051))) (.lf 16140977 21297901)) (.spT (.spC (.spT (.lf 12131544 12131544) (.lf 12333740 16243056)) (.spT (.lf 12083534 12083534) (.lf 12285702 16183009))) (.lf 16062317 21187778))) (.spC (.spT (.spC (.spT (.lf 12036033 12036033) (.lf 12249906 16131199)) (.spT (.lf 11989033 11989033) (.lf 12214053 16071444))) (.lf 15984268 21078479)) (.spT (.spC (.spT (.lf 11942526 11942526) (.lf 12169502 16017502)) (.spT (.lf 11896504 11896504) (.lf 12139893 15970127))) (.lf 15921951 20969424)))) (.spC (.spC (.spT (.spC (.spT (.lf 11850959 11850959) (.lf 12098471 15914672)) (.spT (.lf 11805885 11805885) (.lf 12051303 15867505))) (.lf 15852159 20868472)) (.spT (.spC (.spT (.lf 11761273 11761273) (.lf 12030433 15821155)) (.spT (.lf 11717118 11717118) (.lf 11983713 15762755))) (.lf 15782734 20768191))) (.spC (.spT (.spC (.spT (.lf 11673411 11673411) (.lf 11951563 15712026)) (.spT (.lf 11630146 11630146) (.lf 11916514 15659453))) (.lf 15705594 20675533)) (.spT (.spC (.spT (.lf 11587316 11587316) (.lf 11878650 15609394)) (.spT (.lf 11544916 11544916) (.lf 11843917 15563083))) (.lf 15644364 20568380))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11502937 11502937) (.lf 11809248 15513649)) (.spT (.lf 11461375 11461375) (.lf 11774685 15461803))) (.lf 15568135 20477275)) (.spT (.spC (.spT (.lf 11420223 11420223) (.lf 11740211 15413198)) (.spT (.lf 11379474 11379474) (.lf 11705782 15367293))) (.lf 15507381 20386144))) (.spC (.spT (.spC (.spT (.lf 11339124 11339124) (.lf 11668455 15321626)) (.spT (.lf 11299166 11299166) (.lf 11640023 15276135))) (.lf 15447158 20295766)) (.spT (.spC (.spT (.lf 11259594 11259594) (.lf 11611635 15228027)) (.spT (.lf 11220403 11220403) (.lf 11577650 15182713))) (.lf 15386935 20205431)))) (.spC (.spC (.spT (.spC (.spT (.lf 11181587 11181587) (.lf 11543706 15140732)) (.spT (.lf 11143142 11143142) (.lf 11515495 15095596))) (.lf 15326826 20115619)) (.spT (.spC (.spT (.lf 11105061 11105061) (.lf 11480123 15051904)) (.spT (.lf 11067340 11067340) (.lf 11446490 15012666))) (.lf 15267073 20025988))) (.spC (.spT (.spC (.spT (.lf 11029974 11029974) (.lf 11422458 14967300)) (.spT (.lf 10992957 10992957) (.lf 11394612 14928315))) (.lf 15207667 19951746)) (.spT (.spC (.spT (.lf 10956284 10956284) (.lf 11361284 14881156)) (.spT (.lf 10919952 10919952) (.lf 11327999 14836776))) (.lf 15148378 19862813)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩) (by decide +kernel) c4_B3_sub_4_p0 c4_B3_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩) (by decide +kernel) c4_B3_sub_4_p2 c4_B3_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩) (by decide +kernel) c4_B3_sub_4_p4 c4_B3_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩) (by decide +kernel) c4_B3_sub_4_p6 c4_B3_sub_4_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩) (by decide +kernel) c4_B3_sub_4_p8 c4_B3_sub_4_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩) (by decide +kernel) c4_B3_sub_4_p10 c4_B3_sub_4_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B3_sub_4_p12 c4_B3_sub_4_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B3_sub_4_p14 c4_B3_sub_4_p15))))

private theorem c4_B3_sub_5_p0 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10883954 10883954) (.lf 11297485 14800486)) (.spT (.lf 10848288 10848288) (.lf 11275377 14756269))) (.lf 15092792 19778602)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p1 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10812947 10812947) (.lf 11238644 14712951)) (.spT (.lf 10777928 10777928) (.lf 11216736 14680089))) (.lf 15033950 19697695)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p2 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10743226 10743226) (.lf 11179612 14640519)) (.spT (.lf 10708837 10708837) (.lf 11157904 14597103))) (.lf 14975310 19617018)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p3 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10674757 10674757) (.lf 11125246 14560390)) (.spT (.lf 10640981 10640981) (.lf 11103602 14517101))) (.lf 14931479 19543967)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p4 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10607506 10607506) (.lf 11071427 14480684)) (.spT (.lf 10574327 10574327) (.lf 11049867 14442953))) (.lf 14873716 19471933)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p5 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10541441 10541441) (.lf 11017557 14406671)) (.spT (.lf 10508844 10508844) (.lf 10996059 14374425))) (.lf 14830226 19399449)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p6 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10476531 10476531) (.lf 10969271 14332497)) (.spT (.lf 10444500 10444500) (.lf 10942503 14289669))) (.lf 14772436 19327233)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p7 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10412747 10412747) (.lf 10910508 14264435)) (.spT (.lf 10381267 10381267) (.lf 10889157 14221733))) (.lf 14729242 19255242)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p8 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10350058 10350058) (.lf 10867962 14182630)) (.spT (.lf 10319116 10319116) (.lf 10846694 14150728))) (.lf 14671804 19183526)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p9 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10288438 10288438) (.lf 10810762 14114926)) (.spT (.lf 10258020 10258020) (.lf 10789668 14083285))) (.lf 14628862 19111957)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p10 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10227859 10227859) (.lf 10763326 14046141)) (.spT (.lf 10197951 10197951) (.lf 10737035 14009334))) (.lf 14586018 19054826)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p11 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10168295 10168295) (.lf 10722006 13979801)) (.spT (.lf 10138885 10138885) (.lf 10690717 13948511))) (.lf 14543369 18983744)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p12 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10109720 10109720) (.lf 10669784 13907655)) (.spT (.lf 10080797 10080797) (.lf 10643811 13876487))) (.lf 14486626 18912854)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p13 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10052111 10052111) (.lf 10623032 13848335)) (.spT (.lf 10023661 10023661) (.lf 10602304 13817243))) (.lf 14451293 18856320)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p14 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9995444 9995444) (.lf 10576463 13784632)) (.spT (.lf 9967456 9967456) (.lf 10555805 13753646))) (.lf 14401992 18785860)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_5_p15 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9939695 9939695) (.lf 10530060 13720020)) (.spT (.lf 9912159 9912159) (.lf 10509453 13689110))) (.lf 14366865 18729657)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_5 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10883954 10883954) (.lf 11297485 14800486)) (.spT (.lf 10848288 10848288) (.lf 11275377 14756269))) (.lf 15092792 19778602)) (.spT (.spC (.spT (.lf 10812947 10812947) (.lf 11238644 14712951)) (.spT (.lf 10777928 10777928) (.lf 11216736 14680089))) (.lf 15033950 19697695))) (.spC (.spT (.spC (.spT (.lf 10743226 10743226) (.lf 11179612 14640519)) (.spT (.lf 10708837 10708837) (.lf 11157904 14597103))) (.lf 14975310 19617018)) (.spT (.spC (.spT (.lf 10674757 10674757) (.lf 11125246 14560390)) (.spT (.lf 10640981 10640981) (.lf 11103602 14517101))) (.lf 14931479 19543967)))) (.spC (.spC (.spT (.spC (.spT (.lf 10607506 10607506) (.lf 11071427 14480684)) (.spT (.lf 10574327 10574327) (.lf 11049867 14442953))) (.lf 14873716 19471933)) (.spT (.spC (.spT (.lf 10541441 10541441) (.lf 11017557 14406671)) (.spT (.lf 10508844 10508844) (.lf 10996059 14374425))) (.lf 14830226 19399449))) (.spC (.spT (.spC (.spT (.lf 10476531 10476531) (.lf 10969271 14332497)) (.spT (.lf 10444500 10444500) (.lf 10942503 14289669))) (.lf 14772436 19327233)) (.spT (.spC (.spT (.lf 10412747 10412747) (.lf 10910508 14264435)) (.spT (.lf 10381267 10381267) (.lf 10889157 14221733))) (.lf 14729242 19255242))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10350058 10350058) (.lf 10867962 14182630)) (.spT (.lf 10319116 10319116) (.lf 10846694 14150728))) (.lf 14671804 19183526)) (.spT (.spC (.spT (.lf 10288438 10288438) (.lf 10810762 14114926)) (.spT (.lf 10258020 10258020) (.lf 10789668 14083285))) (.lf 14628862 19111957))) (.spC (.spT (.spC (.spT (.lf 10227859 10227859) (.lf 10763326 14046141)) (.spT (.lf 10197951 10197951) (.lf 10737035 14009334))) (.lf 14586018 19054826)) (.spT (.spC (.spT (.lf 10168295 10168295) (.lf 10722006 13979801)) (.spT (.lf 10138885 10138885) (.lf 10690717 13948511))) (.lf 14543369 18983744)))) (.spC (.spC (.spT (.spC (.spT (.lf 10109720 10109720) (.lf 10669784 13907655)) (.spT (.lf 10080797 10080797) (.lf 10643811 13876487))) (.lf 14486626 18912854)) (.spT (.spC (.spT (.lf 10052111 10052111) (.lf 10623032 13848335)) (.spT (.lf 10023661 10023661) (.lf 10602304 13817243))) (.lf 14451293 18856320))) (.spC (.spT (.spC (.spT (.lf 9995444 9995444) (.lf 10576463 13784632)) (.spT (.lf 9967456 9967456) (.lf 10555805 13753646))) (.lf 14401992 18785860)) (.spT (.spC (.spT (.lf 9939695 9939695) (.lf 10530060 13720020)) (.spT (.lf 9912159 9912159) (.lf 10509453 13689110))) (.lf 14366865 18729657)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B3_sub_5_p0 c4_B3_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B3_sub_5_p2 c4_B3_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B3_sub_5_p4 c4_B3_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B3_sub_5_p6 c4_B3_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B3_sub_5_p8 c4_B3_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) c4_B3_sub_5_p10 c4_B3_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) c4_B3_sub_5_p12 c4_B3_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B3_sub_5_p14 c4_B3_sub_5_p15))))

private theorem c4_B3_sub_6_p0 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34455858 46431401) (.lf 34455858 46431401)) (.spC (.lf 33854883 45429777) (.lf 33854883 45429777))) (.spC (.spC (.lf 33267725 44581403) (.lf 33267725 44581403)) (.spC (.lf 32784182 43839971) (.lf 32784182 43839971)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_6_p1 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32340363 43144332) (.lf 32340363 43144332)) (.spC (.lf 31995315 42548341) (.lf 31995315 42548341))) (.spC (.spC (.lf 31623744 42023200) (.lf 31623744 42023200)) (.spC (.lf 31316120 41561764) (.lf 31316120 41561764)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_6_p2 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31043040 41115337) (.lf 31043040 41115337)) (.spC (.lf 30801460 40752967) (.lf 30801460 40752967))) (.spC (.spC (.lf 30591482 40363677) (.lf 30591482 40363677)) (.spC (.lf 30383377 40036654) (.lf 30383377 40036654)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_6_p3 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 30206248 39740466) (.lf 30206248 39740466)) (.spC (.lf 30029603 39475499) (.lf 30029603 39475499))) (.spC (.spC (.lf 29883428 39226796) (.lf 29883428 39226796)) (.spC (.lf 29767037 39008562) (.lf 29767037 39008562)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_6 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 34455858 46431401) (.lf 34455858 46431401)) (.spC (.lf 33854883 45429777) (.lf 33854883 45429777))) (.spC (.spC (.lf 33267725 44581403) (.lf 33267725 44581403)) (.spC (.lf 32784182 43839971) (.lf 32784182 43839971)))) (.spC (.spC (.spC (.lf 32340363 43144332) (.lf 32340363 43144332)) (.spC (.lf 31995315 42548341) (.lf 31995315 42548341))) (.spC (.spC (.lf 31623744 42023200) (.lf 31623744 42023200)) (.spC (.lf 31316120 41561764) (.lf 31316120 41561764))))) (.spC (.spC (.spC (.spC (.lf 31043040 41115337) (.lf 31043040 41115337)) (.spC (.lf 30801460 40752967) (.lf 30801460 40752967))) (.spC (.spC (.lf 30591482 40363677) (.lf 30591482 40363677)) (.spC (.lf 30383377 40036654) (.lf 30383377 40036654)))) (.spC (.spC (.spC (.lf 30206248 39740466) (.lf 30206248 39740466)) (.spC (.lf 30029603 39475499) (.lf 30029603 39475499))) (.spC (.spC (.lf 29883428 39226796) (.lf 29883428 39226796)) (.spC (.lf 29767037 39008562) (.lf 29767037 39008562)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B3_sub_6_p0 c4_B3_sub_6_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B3_sub_6_p2 c4_B3_sub_6_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12229123 12229123) (.lf 12406208 16350392)) (.spT (.lf 12180071 12180071) (.lf 12370004 16290051))) (.lf 16140977 21297901)) (.spT (.spC (.spT (.lf 12131544 12131544) (.lf 12333740 16243056)) (.spT (.lf 12083534 12083534) (.lf 12285702 16183009))) (.lf 16062317 21187778))) (.spC (.spT (.spC (.spT (.lf 12036033 12036033) (.lf 12249906 16131199)) (.spT (.lf 11989033 11989033) (.lf 12214053 16071444))) (.lf 15984268 21078479)) (.spT (.spC (.spT (.lf 11942526 11942526) (.lf 12169502 16017502)) (.spT (.lf 11896504 11896504) (.lf 12139893 15970127))) (.lf 15921951 20969424)))) (.spC (.spC (.spT (.spC (.spT (.lf 11850959 11850959) (.lf 12098471 15914672)) (.spT (.lf 11805885 11805885) (.lf 12051303 15867505))) (.lf 15852159 20868472)) (.spT (.spC (.spT (.lf 11761273 11761273) (.lf 12030433 15821155)) (.spT (.lf 11717118 11717118) (.lf 11983713 15762755))) (.lf 15782734 20768191))) (.spC (.spT (.spC (.spT (.lf 11673411 11673411) (.lf 11951563 15712026)) (.spT (.lf 11630146 11630146) (.lf 11916514 15659453))) (.lf 15705594 20675533)) (.spT (.spC (.spT (.lf 11587316 11587316) (.lf 11878650 15609394)) (.spT (.lf 11544916 11544916) (.lf 11843917 15563083))) (.lf 15644364 20568380))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11502937 11502937) (.lf 11809248 15513649)) (.spT (.lf 11461375 11461375) (.lf 11774685 15461803))) (.lf 15568135 20477275)) (.spT (.spC (.spT (.lf 11420223 11420223) (.lf 11740211 15413198)) (.spT (.lf 11379474 11379474) (.lf 11705782 15367293))) (.lf 15507381 20386144))) (.spC (.spT (.spC (.spT (.lf 11339124 11339124) (.lf 11668455 15321626)) (.spT (.lf 11299166 11299166) (.lf 11640023 15276135))) (.lf 15447158 20295766)) (.spT (.spC (.spT (.lf 11259594 11259594) (.lf 11611635 15228027)) (.spT (.lf 11220403 11220403) (.lf 11577650 15182713))) (.lf 15386935 20205431)))) (.spC (.spC (.spT (.spC (.spT (.lf 11181587 11181587) (.lf 11543706 15140732)) (.spT (.lf 11143142 11143142) (.lf 11515495 15095596))) (.lf 15326826 20115619)) (.spT (.spC (.spT (.lf 11105061 11105061) (.lf 11480123 15051904)) (.spT (.lf 11067340 11067340) (.lf 11446490 15012666))) (.lf 15267073 20025988))) (.spC (.spT (.spC (.spT (.lf 11029974 11029974) (.lf 11422458 14967300)) (.spT (.lf 10992957 10992957) (.lf 11394612 14928315))) (.lf 15207667 19951746)) (.spT (.spC (.spT (.lf 10956284 10956284) (.lf 11361284 14881156)) (.spT (.lf 10919952 10919952) (.lf 11327999 14836776))) (.lf 15148378 19862813)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10883954 10883954) (.lf 11297485 14800486)) (.spT (.lf 10848288 10848288) (.lf 11275377 14756269))) (.lf 15092792 19778602)) (.spT (.spC (.spT (.lf 10812947 10812947) (.lf 11238644 14712951)) (.spT (.lf 10777928 10777928) (.lf 11216736 14680089))) (.lf 15033950 19697695))) (.spC (.spT (.spC (.spT (.lf 10743226 10743226) (.lf 11179612 14640519)) (.spT (.lf 10708837 10708837) (.lf 11157904 14597103))) (.lf 14975310 19617018)) (.spT (.spC (.spT (.lf 10674757 10674757) (.lf 11125246 14560390)) (.spT (.lf 10640981 10640981) (.lf 11103602 14517101))) (.lf 14931479 19543967)))) (.spC (.spC (.spT (.spC (.spT (.lf 10607506 10607506) (.lf 11071427 14480684)) (.spT (.lf 10574327 10574327) (.lf 11049867 14442953))) (.lf 14873716 19471933)) (.spT (.spC (.spT (.lf 10541441 10541441) (.lf 11017557 14406671)) (.spT (.lf 10508844 10508844) (.lf 10996059 14374425))) (.lf 14830226 19399449))) (.spC (.spT (.spC (.spT (.lf 10476531 10476531) (.lf 10969271 14332497)) (.spT (.lf 10444500 10444500) (.lf 10942503 14289669))) (.lf 14772436 19327233)) (.spT (.spC (.spT (.lf 10412747 10412747) (.lf 10910508 14264435)) (.spT (.lf 10381267 10381267) (.lf 10889157 14221733))) (.lf 14729242 19255242))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10350058 10350058) (.lf 10867962 14182630)) (.spT (.lf 10319116 10319116) (.lf 10846694 14150728))) (.lf 14671804 19183526)) (.spT (.spC (.spT (.lf 10288438 10288438) (.lf 10810762 14114926)) (.spT (.lf 10258020 10258020) (.lf 10789668 14083285))) (.lf 14628862 19111957))) (.spC (.spT (.spC (.spT (.lf 10227859 10227859) (.lf 10763326 14046141)) (.spT (.lf 10197951 10197951) (.lf 10737035 14009334))) (.lf 14586018 19054826)) (.spT (.spC (.spT (.lf 10168295 10168295) (.lf 10722006 13979801)) (.spT (.lf 10138885 10138885) (.lf 10690717 13948511))) (.lf 14543369 18983744)))) (.spC (.spC (.spT (.spC (.spT (.lf 10109720 10109720) (.lf 10669784 13907655)) (.spT (.lf 10080797 10080797) (.lf 10643811 13876487))) (.lf 14486626 18912854)) (.spT (.spC (.spT (.lf 10052111 10052111) (.lf 10623032 13848335)) (.spT (.lf 10023661 10023661) (.lf 10602304 13817243))) (.lf 14451293 18856320))) (.spC (.spT (.spC (.spT (.lf 9995444 9995444) (.lf 10576463 13784632)) (.spT (.lf 9967456 9967456) (.lf 10555805 13753646))) (.lf 14401992 18785860)) (.spT (.spC (.spT (.lf 9939695 9939695) (.lf 10530060 13720020)) (.spT (.lf 9912159 9912159) (.lf 10509453 13689110))) (.lf 14366865 18729657)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 34455858 46431401) (.lf 34455858 46431401)) (.spC (.lf 33854883 45429777) (.lf 33854883 45429777))) (.spC (.spC (.lf 33267725 44581403) (.lf 33267725 44581403)) (.spC (.lf 32784182 43839971) (.lf 32784182 43839971)))) (.spC (.spC (.spC (.lf 32340363 43144332) (.lf 32340363 43144332)) (.spC (.lf 31995315 42548341) (.lf 31995315 42548341))) (.spC (.spC (.lf 31623744 42023200) (.lf 31623744 42023200)) (.spC (.lf 31316120 41561764) (.lf 31316120 41561764))))) (.spC (.spC (.spC (.spC (.lf 31043040 41115337) (.lf 31043040 41115337)) (.spC (.lf 30801460 40752967) (.lf 30801460 40752967))) (.spC (.spC (.lf 30591482 40363677) (.lf 30591482 40363677)) (.spC (.lf 30383377 40036654) (.lf 30383377 40036654)))) (.spC (.spC (.spC (.lf 30206248 39740466) (.lf 30206248 39740466)) (.spC (.lf 30029603 39475499) (.lf 30029603 39475499))) (.spC (.spC (.lf 29883428 39226796) (.lf 29883428 39226796)) (.spC (.lf 29767037 39008562) (.lf 29767037 39008562)))))) = true) :=
  ⟨c4_B3_sub_4, c4_B3_sub_5, c4_B3_sub_6⟩
