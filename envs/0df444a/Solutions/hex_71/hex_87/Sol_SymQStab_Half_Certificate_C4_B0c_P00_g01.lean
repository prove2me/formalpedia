-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:39:37.272864+00:00
-- url     : https://prove2.me/submissions/d1dd6de1-6206-41ec-afa6-53fec8a6fa71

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

private theorem c4_B0c_sub_5_p0 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11494312 11494312) (.lf 13301002 13802639)) (.spT (.lf 11448208 11448208) (.lf 13249096 13750733))) (.lf 21756980 21756980)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p1 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11402597 11402597) (.lf 13209006 13709478)) (.spT (.lf 11357472 11357472) (.lf 13170364 13664396))) (.lf 21670962 21670962)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p2 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11312825 11312825) (.lf 13125532 13625402)) (.spT (.lf 11268649 11268649) (.lf 13087078 13574130))) (.lf 21586916 21586916)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p3 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11224936 11224936) (.lf 13045751 13528368)) (.spT (.lf 11181679 11181679) (.lf 13001334 13483951))) (.lf 21504778 21504778)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p4 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11138871 11138871) (.lf 12956690 13440080)) (.spT (.lf 11096505 11096505) (.lf 12918805 13402195))) (.lf 21424489 21424489)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p5 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11054574 11054574) (.lf 12881043 13362105)) (.spT (.lf 11013072 11013072) (.lf 12830775 13311838))) (.lf 21345990 21345990)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p6 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10971991 10971991) (.lf 12793233 13275139)) (.spT (.lf 10931326 10931326) (.lf 12755717 13231369))) (.lf 21269225 21269225)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p7 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10891070 10891070) (.lf 12716894 13189233)) (.spT (.lf 10851217 10851217) (.lf 12685832 13151958))) (.lf 21194143 21194143)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p8 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10811761 10811761) (.lf 12641385 13116318)) (.spT (.lf 10772696 10772696) (.lf 12604386 13073152))) (.lf 21120691 21120691)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p9 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10734016 10734016) (.lf 12565774 13034976)) (.spT (.lf 10695716 10695716) (.lf 12535141 12998216))) (.lf 21048821 21048821)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p10 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10657791 10657791) (.lf 12492319 12954464)) (.spT (.lf 10620233 10620233) (.lf 12455739 12917883))) (.lf 20978486 20978486)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p11 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10583039 10583039) (.lf 12423595 12876250)) (.spT (.lf 10546203 10546203) (.lf 12387233 12845949))) (.lf 20909640 20909640)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p12 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10509720 10509720) (.lf 12351356 12804769)) (.spT (.lf 10473585 10473585) (.lf 12321187 12774600))) (.lf 20842240 20842240)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p13 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10437792 10437792) (.lf 12277324 12731330)) (.spT (.lf 10402337 10402337) (.lf 12253345 12695361))) (.lf 20776244 20776244)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p14 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10367216 10367216) (.lf 12215527 12658263)) (.spT (.lf 10332423 10332423) (.lf 12179809 12628499))) (.lf 20711612 20711612)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_5_p15 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10297954 10297954) (.lf 12150113 12591554)) (.spT (.lf 10263805 10263805) (.lf 12120464 12555976))) (.lf 20648305 20648305)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_5 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11494312 11494312) (.lf 13301002 13802639)) (.spT (.lf 11448208 11448208) (.lf 13249096 13750733))) (.lf 21756980 21756980)) (.spT (.spC (.spT (.lf 11402597 11402597) (.lf 13209006 13709478)) (.spT (.lf 11357472 11357472) (.lf 13170364 13664396))) (.lf 21670962 21670962))) (.spC (.spT (.spC (.spT (.lf 11312825 11312825) (.lf 13125532 13625402)) (.spT (.lf 11268649 11268649) (.lf 13087078 13574130))) (.lf 21586916 21586916)) (.spT (.spC (.spT (.lf 11224936 11224936) (.lf 13045751 13528368)) (.spT (.lf 11181679 11181679) (.lf 13001334 13483951))) (.lf 21504778 21504778)))) (.spC (.spC (.spT (.spC (.spT (.lf 11138871 11138871) (.lf 12956690 13440080)) (.spT (.lf 11096505 11096505) (.lf 12918805 13402195))) (.lf 21424489 21424489)) (.spT (.spC (.spT (.lf 11054574 11054574) (.lf 12881043 13362105)) (.spT (.lf 11013072 11013072) (.lf 12830775 13311838))) (.lf 21345990 21345990))) (.spC (.spT (.spC (.spT (.lf 10971991 10971991) (.lf 12793233 13275139)) (.spT (.lf 10931326 10931326) (.lf 12755717 13231369))) (.lf 21269225 21269225)) (.spT (.spC (.spT (.lf 10891070 10891070) (.lf 12716894 13189233)) (.spT (.lf 10851217 10851217) (.lf 12685832 13151958))) (.lf 21194143 21194143))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10811761 10811761) (.lf 12641385 13116318)) (.spT (.lf 10772696 10772696) (.lf 12604386 13073152))) (.lf 21120691 21120691)) (.spT (.spC (.spT (.lf 10734016 10734016) (.lf 12565774 13034976)) (.spT (.lf 10695716 10695716) (.lf 12535141 12998216))) (.lf 21048821 21048821))) (.spC (.spT (.spC (.spT (.lf 10657791 10657791) (.lf 12492319 12954464)) (.spT (.lf 10620233 10620233) (.lf 12455739 12917883))) (.lf 20978486 20978486)) (.spT (.spC (.spT (.lf 10583039 10583039) (.lf 12423595 12876250)) (.spT (.lf 10546203 10546203) (.lf 12387233 12845949))) (.lf 20909640 20909640)))) (.spC (.spC (.spT (.spC (.spT (.lf 10509720 10509720) (.lf 12351356 12804769)) (.spT (.lf 10473585 10473585) (.lf 12321187 12774600))) (.lf 20842240 20842240)) (.spT (.spC (.spT (.lf 10437792 10437792) (.lf 12277324 12731330)) (.spT (.lf 10402337 10402337) (.lf 12253345 12695361))) (.lf 20776244 20776244))) (.spC (.spT (.spC (.spT (.lf 10367216 10367216) (.lf 12215527 12658263)) (.spT (.lf 10332423 10332423) (.lf 12179809 12628499))) (.lf 20711612 20711612)) (.spT (.spC (.spT (.lf 10297954 10297954) (.lf 12150113 12591554)) (.spT (.lf 10263805 10263805) (.lf 12120464 12555976))) (.lf 20648305 20648305)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩) (by decide +kernel) c4_B0c_sub_5_p0 c4_B0c_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩) (by decide +kernel) c4_B0c_sub_5_p2 c4_B0c_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩) (by decide +kernel) c4_B0c_sub_5_p4 c4_B0c_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩) (by decide +kernel) c4_B0c_sub_5_p6 c4_B0c_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩) (by decide +kernel) c4_B0c_sub_5_p8 c4_B0c_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩) (by decide +kernel) c4_B0c_sub_5_p10 c4_B0c_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B0c_sub_5_p12 c4_B0c_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B0c_sub_5_p14 c4_B0c_sub_5_p15))))

private theorem c4_B0c_sub_6_p0 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10229971 10229971) (.lf 12081451 12523065)) (.spT (.lf 10196447 10196447) (.lf 12051912 12487618))) (.lf 20586287 20586287)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_6_p1 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10163230 10163230) (.lf 12024358 12460801)) (.spT (.lf 10130315 10130315) (.lf 11989233 12425677))) (.lf 20525520 20525520)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_6_p2 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10097698 10097698) (.lf 11960014 12392928)) (.spT (.lf 10065375 10065375) (.lf 11925009 12357923))) (.lf 20465971 20465971)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_6_p3 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10033343 10033343) (.lf 11895952 12329506)) (.spT (.lf 10001597 10001597) (.lf 11866895 12300449))) (.lf 20407606 20407606)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_6_p4 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9970133 9970133) (.lf 11835855 12264189)) (.spT (.lf 9938948 9938948) (.lf 11806973 12235306))) (.lf 20350393 20350393)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_6_p5 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9908038 9908038) (.lf 11775984 12199192)) (.spT (.lf 9877399 9877399) (.lf 11747290 12170498))) (.lf 20294301 20294301)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_6_p6 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9847028 9847028) (.lf 11718694 12140474)) (.spT (.lf 9816922 9816922) (.lf 11690097 12106159))) (.lf 20239301 20239301)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_6_p7 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9787076 9787076) (.lf 11656919 12078252)) (.spT (.lf 9589159 9913930) (.lf 11634240 12049904))) (.lf 20185362 20185362)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_6 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10229971 10229971) (.lf 12081451 12523065)) (.spT (.lf 10196447 10196447) (.lf 12051912 12487618))) (.lf 20586287 20586287)) (.spT (.spC (.spT (.lf 10163230 10163230) (.lf 12024358 12460801)) (.spT (.lf 10130315 10130315) (.lf 11989233 12425677))) (.lf 20525520 20525520))) (.spC (.spT (.spC (.spT (.lf 10097698 10097698) (.lf 11960014 12392928)) (.spT (.lf 10065375 10065375) (.lf 11925009 12357923))) (.lf 20465971 20465971)) (.spT (.spC (.spT (.lf 10033343 10033343) (.lf 11895952 12329506)) (.spT (.lf 10001597 10001597) (.lf 11866895 12300449))) (.lf 20407606 20407606)))) (.spC (.spC (.spT (.spC (.spT (.lf 9970133 9970133) (.lf 11835855 12264189)) (.spT (.lf 9938948 9938948) (.lf 11806973 12235306))) (.lf 20350393 20350393)) (.spT (.spC (.spT (.lf 9908038 9908038) (.lf 11775984 12199192)) (.spT (.lf 9877399 9877399) (.lf 11747290 12170498))) (.lf 20294301 20294301))) (.spC (.spT (.spC (.spT (.lf 9847028 9847028) (.lf 11718694 12140474)) (.spT (.lf 9816922 9816922) (.lf 11690097 12106159))) (.lf 20239301 20239301)) (.spT (.spC (.spT (.lf 9787076 9787076) (.lf 11656919 12078252)) (.spT (.lf 9589159 9913930) (.lf 11634240 12049904))) (.lf 20185362 20185362))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B0c_sub_6_p0 c4_B0c_sub_6_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B0c_sub_6_p2 c4_B0c_sub_6_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B0c_sub_6_p4 c4_B0c_sub_6_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B0c_sub_6_p6 c4_B0c_sub_6_p7)))

private theorem c4_B0c_sub_7_p0 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 9565773 9895934) (.lf 9565773 9895934)) (.lf 11605867 12026699)) (.spT (.spC (.lf 9542487 9867219) (.lf 9523850 9862560)) (.lf 11577615 11992797))) (.lf 20132459 20132459)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p1 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208253954050688154242941714432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 9510402 9846524) (.spT (.lf 8620674 8620674) (.lf 9496470 9832592))) (.lf 11538686 11964954)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p2 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208253954050688154242941714432, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8606234 8606234) (.lf 9478004 9816965)) (.spT (.lf 8591855 8591855) (.lf 9468730 9803054))) (.lf 11521882 11936948)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p3 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20080562 20080562) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p4 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208258789753966612759640539136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8577536 8577536) (.lf 9451441 9783330)) (.spT (.lf 8563277 8563277) (.lf 9442229 9774118))) (.lf 11499297 11903741)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p5 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208258789753966612759640539136, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8549077 8549077) (.lf 9423912 9758561)) (.spT (.lf 8534936 8534936) (.lf 9414727 9744783))) (.lf 11465804 11881412)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p6 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20029648 20029648) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p7 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208263625457245071276339363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8520854 8520854) (.lf 9396337 9729645)) (.spT (.lf 8506830 8506830) (.lf 9382593 9715901))) (.lf 11437827 11851898)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p8 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208263625457245071276339363840, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8492864 8492864) (.lf 9368904 9701414)) (.spT (.lf 8478956 8478956) (.lf 9359764 9687703))) (.lf 11409998 11818503)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p9 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 19979690 19979690) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p10 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208268461160523529793038188544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8465105 8465105) (.lf 9346103 9672757)) (.spT (.lf 8451310 8451310) (.lf 9332419 9663635))) (.lf 11387785 11796846)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p11 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208268461160523529793038188544, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8437572 8437572) (.lf 9316798 9643658)) (.spT (.lf 8423890 8423890) (.lf 9303164 9630024))) (.lf 11360064 11769125)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p12 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 19930664 19930664) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p13 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8410264 8410264) (.lf 9292042 9619533)) (.spT (.lf 8396694 8396694) (.lf 9278444 9605935))) (.lf 11343399 11741887)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p14 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8383178 8383178) (.lf 9266861 9588131)) (.spT (.lf 8369718 8369718) (.lf 9253300 9579090))) (.lf 11299175 11708720)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p15 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 19511154 20205801) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p16 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8356311 8356311) (.lf 9237769 9561146)) (.spT (.lf 8342959 8342959) (.lf 9224243 9547621))) (.lf 11282647 11685154)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p17 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8329661 8329661) (.lf 9211197 9536668)) (.spT (.lf 8316416 8316416) (.lf 9202215 9523195))) (.lf 11266112 11657595)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p18 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 19454061 20200879) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p19 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8303224 8303224) (.lf 9189040 9510977)) (.spT (.lf 8290085 8290085) (.lf 9175606 9497542))) (.lf 11233534 11634727)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p20 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8276999 8276999) (.lf 9162215 9481325)) (.spT (.lf 8263964 8263964) (.lf 9148813 9467924))) (.lf 11206202 11612861)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_7_p21 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 19397151 20135947) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_7 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 9565773 9895934) (.lf 9565773 9895934)) (.lf 11605867 12026699)) (.spT (.spC (.lf 9542487 9867219) (.lf 9523850 9862560)) (.lf 11577615 11992797))) (.lf 20132459 20132459)) (.spT (.spC (.spT (.spC (.lf 9510402 9846524) (.spT (.lf 8620674 8620674) (.lf 9496470 9832592))) (.lf 11538686 11964954)) (.spT (.spC (.spT (.lf 8606234 8606234) (.lf 9478004 9816965)) (.spT (.lf 8591855 8591855) (.lf 9468730 9803054))) (.lf 11521882 11936948))) (.lf 20080562 20080562))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8577536 8577536) (.lf 9451441 9783330)) (.spT (.lf 8563277 8563277) (.lf 9442229 9774118))) (.lf 11499297 11903741)) (.spT (.spC (.spT (.lf 8549077 8549077) (.lf 9423912 9758561)) (.spT (.lf 8534936 8534936) (.lf 9414727 9744783))) (.lf 11465804 11881412))) (.lf 20029648 20029648)) (.spT (.spC (.spT (.spC (.spT (.lf 8520854 8520854) (.lf 9396337 9729645)) (.spT (.lf 8506830 8506830) (.lf 9382593 9715901))) (.lf 11437827 11851898)) (.spT (.spC (.spT (.lf 8492864 8492864) (.lf 9368904 9701414)) (.spT (.lf 8478956 8478956) (.lf 9359764 9687703))) (.lf 11409998 11818503))) (.lf 19979690 19979690)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8465105 8465105) (.lf 9346103 9672757)) (.spT (.lf 8451310 8451310) (.lf 9332419 9663635))) (.lf 11387785 11796846)) (.spT (.spC (.spT (.lf 8437572 8437572) (.lf 9316798 9643658)) (.spT (.lf 8423890 8423890) (.lf 9303164 9630024))) (.lf 11360064 11769125))) (.lf 19930664 19930664)) (.spT (.spC (.spT (.spC (.spT (.lf 8410264 8410264) (.lf 9292042 9619533)) (.spT (.lf 8396694 8396694) (.lf 9278444 9605935))) (.lf 11343399 11741887)) (.spT (.spC (.spT (.lf 8383178 8383178) (.lf 9266861 9588131)) (.spT (.lf 8369718 8369718) (.lf 9253300 9579090))) (.lf 11299175 11708720))) (.lf 19511154 20205801))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8356311 8356311) (.lf 9237769 9561146)) (.spT (.lf 8342959 8342959) (.lf 9224243 9547621))) (.lf 11282647 11685154)) (.spT (.spC (.spT (.lf 8329661 8329661) (.lf 9211197 9536668)) (.spT (.lf 8316416 8316416) (.lf 9202215 9523195))) (.lf 11266112 11657595))) (.lf 19454061 20200879)) (.spT (.spC (.spT (.spC (.spT (.lf 8303224 8303224) (.lf 9189040 9510977)) (.spT (.lf 8290085 8290085) (.lf 9175606 9497542))) (.lf 11233534 11634727)) (.spT (.spC (.spT (.lf 8276999 8276999) (.lf 9162215 9481325)) (.spT (.lf 8263964 8263964) (.lf 9148813 9467924))) (.lf 11206202 11612861))) (.lf 19397151 20135947))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B0c_sub_7_p0 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208253954050688154242941714432, 0, true⟩) (by decide +kernel) c4_B0c_sub_7_p1 c4_B0c_sub_7_p2) c4_B0c_sub_7_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208258789753966612759640539136, 0, true⟩) (by decide +kernel) c4_B0c_sub_7_p4 c4_B0c_sub_7_p5) c4_B0c_sub_7_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208263625457245071276339363840, 0, true⟩) (by decide +kernel) c4_B0c_sub_7_p7 c4_B0c_sub_7_p8) c4_B0c_sub_7_p9))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208268461160523529793038188544, 0, true⟩) (by decide +kernel) c4_B0c_sub_7_p10 c4_B0c_sub_7_p11) c4_B0c_sub_7_p12) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩) (by decide +kernel) c4_B0c_sub_7_p13 c4_B0c_sub_7_p14) c4_B0c_sub_7_p15)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩) (by decide +kernel) c4_B0c_sub_7_p16 c4_B0c_sub_7_p17) c4_B0c_sub_7_p18) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩) (by decide +kernel) c4_B0c_sub_7_p19 c4_B0c_sub_7_p20) c4_B0c_sub_7_p21))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11494312 11494312) (.lf 13301002 13802639)) (.spT (.lf 11448208 11448208) (.lf 13249096 13750733))) (.lf 21756980 21756980)) (.spT (.spC (.spT (.lf 11402597 11402597) (.lf 13209006 13709478)) (.spT (.lf 11357472 11357472) (.lf 13170364 13664396))) (.lf 21670962 21670962))) (.spC (.spT (.spC (.spT (.lf 11312825 11312825) (.lf 13125532 13625402)) (.spT (.lf 11268649 11268649) (.lf 13087078 13574130))) (.lf 21586916 21586916)) (.spT (.spC (.spT (.lf 11224936 11224936) (.lf 13045751 13528368)) (.spT (.lf 11181679 11181679) (.lf 13001334 13483951))) (.lf 21504778 21504778)))) (.spC (.spC (.spT (.spC (.spT (.lf 11138871 11138871) (.lf 12956690 13440080)) (.spT (.lf 11096505 11096505) (.lf 12918805 13402195))) (.lf 21424489 21424489)) (.spT (.spC (.spT (.lf 11054574 11054574) (.lf 12881043 13362105)) (.spT (.lf 11013072 11013072) (.lf 12830775 13311838))) (.lf 21345990 21345990))) (.spC (.spT (.spC (.spT (.lf 10971991 10971991) (.lf 12793233 13275139)) (.spT (.lf 10931326 10931326) (.lf 12755717 13231369))) (.lf 21269225 21269225)) (.spT (.spC (.spT (.lf 10891070 10891070) (.lf 12716894 13189233)) (.spT (.lf 10851217 10851217) (.lf 12685832 13151958))) (.lf 21194143 21194143))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10811761 10811761) (.lf 12641385 13116318)) (.spT (.lf 10772696 10772696) (.lf 12604386 13073152))) (.lf 21120691 21120691)) (.spT (.spC (.spT (.lf 10734016 10734016) (.lf 12565774 13034976)) (.spT (.lf 10695716 10695716) (.lf 12535141 12998216))) (.lf 21048821 21048821))) (.spC (.spT (.spC (.spT (.lf 10657791 10657791) (.lf 12492319 12954464)) (.spT (.lf 10620233 10620233) (.lf 12455739 12917883))) (.lf 20978486 20978486)) (.spT (.spC (.spT (.lf 10583039 10583039) (.lf 12423595 12876250)) (.spT (.lf 10546203 10546203) (.lf 12387233 12845949))) (.lf 20909640 20909640)))) (.spC (.spC (.spT (.spC (.spT (.lf 10509720 10509720) (.lf 12351356 12804769)) (.spT (.lf 10473585 10473585) (.lf 12321187 12774600))) (.lf 20842240 20842240)) (.spT (.spC (.spT (.lf 10437792 10437792) (.lf 12277324 12731330)) (.spT (.lf 10402337 10402337) (.lf 12253345 12695361))) (.lf 20776244 20776244))) (.spC (.spT (.spC (.spT (.lf 10367216 10367216) (.lf 12215527 12658263)) (.spT (.lf 10332423 10332423) (.lf 12179809 12628499))) (.lf 20711612 20711612)) (.spT (.spC (.spT (.lf 10297954 10297954) (.lf 12150113 12591554)) (.spT (.lf 10263805 10263805) (.lf 12120464 12555976))) (.lf 20648305 20648305)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10229971 10229971) (.lf 12081451 12523065)) (.spT (.lf 10196447 10196447) (.lf 12051912 12487618))) (.lf 20586287 20586287)) (.spT (.spC (.spT (.lf 10163230 10163230) (.lf 12024358 12460801)) (.spT (.lf 10130315 10130315) (.lf 11989233 12425677))) (.lf 20525520 20525520))) (.spC (.spT (.spC (.spT (.lf 10097698 10097698) (.lf 11960014 12392928)) (.spT (.lf 10065375 10065375) (.lf 11925009 12357923))) (.lf 20465971 20465971)) (.spT (.spC (.spT (.lf 10033343 10033343) (.lf 11895952 12329506)) (.spT (.lf 10001597 10001597) (.lf 11866895 12300449))) (.lf 20407606 20407606)))) (.spC (.spC (.spT (.spC (.spT (.lf 9970133 9970133) (.lf 11835855 12264189)) (.spT (.lf 9938948 9938948) (.lf 11806973 12235306))) (.lf 20350393 20350393)) (.spT (.spC (.spT (.lf 9908038 9908038) (.lf 11775984 12199192)) (.spT (.lf 9877399 9877399) (.lf 11747290 12170498))) (.lf 20294301 20294301))) (.spC (.spT (.spC (.spT (.lf 9847028 9847028) (.lf 11718694 12140474)) (.spT (.lf 9816922 9816922) (.lf 11690097 12106159))) (.lf 20239301 20239301)) (.spT (.spC (.spT (.lf 9787076 9787076) (.lf 11656919 12078252)) (.spT (.lf 9589159 9913930) (.lf 11634240 12049904))) (.lf 20185362 20185362))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 9565773 9895934) (.lf 9565773 9895934)) (.lf 11605867 12026699)) (.spT (.spC (.lf 9542487 9867219) (.lf 9523850 9862560)) (.lf 11577615 11992797))) (.lf 20132459 20132459)) (.spT (.spC (.spT (.spC (.lf 9510402 9846524) (.spT (.lf 8620674 8620674) (.lf 9496470 9832592))) (.lf 11538686 11964954)) (.spT (.spC (.spT (.lf 8606234 8606234) (.lf 9478004 9816965)) (.spT (.lf 8591855 8591855) (.lf 9468730 9803054))) (.lf 11521882 11936948))) (.lf 20080562 20080562))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8577536 8577536) (.lf 9451441 9783330)) (.spT (.lf 8563277 8563277) (.lf 9442229 9774118))) (.lf 11499297 11903741)) (.spT (.spC (.spT (.lf 8549077 8549077) (.lf 9423912 9758561)) (.spT (.lf 8534936 8534936) (.lf 9414727 9744783))) (.lf 11465804 11881412))) (.lf 20029648 20029648)) (.spT (.spC (.spT (.spC (.spT (.lf 8520854 8520854) (.lf 9396337 9729645)) (.spT (.lf 8506830 8506830) (.lf 9382593 9715901))) (.lf 11437827 11851898)) (.spT (.spC (.spT (.lf 8492864 8492864) (.lf 9368904 9701414)) (.spT (.lf 8478956 8478956) (.lf 9359764 9687703))) (.lf 11409998 11818503))) (.lf 19979690 19979690)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8465105 8465105) (.lf 9346103 9672757)) (.spT (.lf 8451310 8451310) (.lf 9332419 9663635))) (.lf 11387785 11796846)) (.spT (.spC (.spT (.lf 8437572 8437572) (.lf 9316798 9643658)) (.spT (.lf 8423890 8423890) (.lf 9303164 9630024))) (.lf 11360064 11769125))) (.lf 19930664 19930664)) (.spT (.spC (.spT (.spC (.spT (.lf 8410264 8410264) (.lf 9292042 9619533)) (.spT (.lf 8396694 8396694) (.lf 9278444 9605935))) (.lf 11343399 11741887)) (.spT (.spC (.spT (.lf 8383178 8383178) (.lf 9266861 9588131)) (.spT (.lf 8369718 8369718) (.lf 9253300 9579090))) (.lf 11299175 11708720))) (.lf 19511154 20205801))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8356311 8356311) (.lf 9237769 9561146)) (.spT (.lf 8342959 8342959) (.lf 9224243 9547621))) (.lf 11282647 11685154)) (.spT (.spC (.spT (.lf 8329661 8329661) (.lf 9211197 9536668)) (.spT (.lf 8316416 8316416) (.lf 9202215 9523195))) (.lf 11266112 11657595))) (.lf 19454061 20200879)) (.spT (.spC (.spT (.spC (.spT (.lf 8303224 8303224) (.lf 9189040 9510977)) (.spT (.lf 8290085 8290085) (.lf 9175606 9497542))) (.lf 11233534 11634727)) (.spT (.spC (.spT (.lf 8276999 8276999) (.lf 9162215 9481325)) (.spT (.lf 8263964 8263964) (.lf 9148813 9467924))) (.lf 11206202 11612861))) (.lf 19397151 20135947))))) = true) :=
  ⟨c4_B0c_sub_5, c4_B0c_sub_6, c4_B0c_sub_7⟩
