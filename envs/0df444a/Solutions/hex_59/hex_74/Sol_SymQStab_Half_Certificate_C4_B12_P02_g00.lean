-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:42.688415+00:00
-- url     : https://prove2.me/submissions/9075999d-b9f2-4290-a757-dc15c9782a69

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_60_p0 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12203844 18146128) (.lf 14331120 21281061)) (.spT (.lf 12191938 18114233) (.lf 14317138 21246107))) (.lf 18511048 27478644)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p1 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12174096 18076640) (.lf 14296187 21203931)) (.spT (.lf 12162208 18044792) (.lf 14282225 21169028))) (.lf 18483958 27406405)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p2 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12156255 18011105) (.lf 14275235 21133813)) (.spT (.lf 12144383 17972333) (.lf 14261294 21091991))) (.lf 18456869 27334167)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p3 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12132535 17942217) (.lf 14247381 21058832)) (.spT (.lf 12120675 17903483) (.lf 14233453 21017051))) (.lf 18438862 27253137)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p4 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12108827 17873226) (.lf 14219540 20983751)) (.spT (.lf 12096979 17834530) (.lf 14205627 20942010))) (.lf 18420838 27172001)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p5 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12080232 17810865) (.lf 14185960 20914044)) (.spT (.lf 12074376 17777988) (.lf 14179084 20879662))) (.lf 18393881 27100115)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p6 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12056704 17747281) (.lf 14158331 20844416)) (.spT (.lf 12045009 17709087) (.lf 14144598 20803218))) (.lf 18366958 27028299)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p7 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12039088 17679240) (.lf 14137645 20771849)) (.spT (.lf 12005648 17618843) (.lf 14130785 20737551))) (.lf 18349022 26956553)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p8 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11994071 17584208) (.lf 14117159 20699909)) (.spT (.lf 11982426 17559821) (.lf 14103454 20672497))) (.lf 18331329 26885502)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p9 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11970736 17524767) (.lf 14089694 20634407)) (.spT (.lf 11959103 17486712) (.lf 14076001 20593329))) (.lf 18313445 26813965)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p10 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11941596 17456244) (.lf 14055396 20558313)) (.spT (.lf 11914144 17401447) (.lf 14055396 20530968))) (.lf 18286636 26742498)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p11 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11902515 17369277) (.lf 14041676 20495744)) (.spT (.lf 11890936 17345000) (.lf 14028017 20468426))) (.lf 18268786 26680025)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p12 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11879330 17310076) (.lf 14014325 20430453)) (.spT (.lf 11867763 17285822) (.lf 14000679 20403161))) (.lf 18250954 26608697)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p13 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11856179 17246204) (.lf 13987013 20360500)) (.spT (.lf 11844623 17221974) (.lf 13973380 20333235))) (.lf 18233140 26546347)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p14 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11833062 17190192) (.lf 13959741 20298416)) (.spT (.lf 11833062 17162953) (.lf 13959741 20271177))) (.lf 18215343 26475167)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_60_p15 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11821512 17130223) (.lf 13946115 20235413)) (.spT (.lf 11809978 17106040) (.lf 13932509 20208201))) (.lf 18197563 26412938)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_60 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12203844 18146128) (.lf 14331120 21281061)) (.spT (.lf 12191938 18114233) (.lf 14317138 21246107))) (.lf 18511048 27478644)) (.spT (.spC (.spT (.lf 12174096 18076640) (.lf 14296187 21203931)) (.spT (.lf 12162208 18044792) (.lf 14282225 21169028))) (.lf 18483958 27406405))) (.spC (.spT (.spC (.spT (.lf 12156255 18011105) (.lf 14275235 21133813)) (.spT (.lf 12144383 17972333) (.lf 14261294 21091991))) (.lf 18456869 27334167)) (.spT (.spC (.spT (.lf 12132535 17942217) (.lf 14247381 21058832)) (.spT (.lf 12120675 17903483) (.lf 14233453 21017051))) (.lf 18438862 27253137)))) (.spC (.spC (.spT (.spC (.spT (.lf 12108827 17873226) (.lf 14219540 20983751)) (.spT (.lf 12096979 17834530) (.lf 14205627 20942010))) (.lf 18420838 27172001)) (.spT (.spC (.spT (.lf 12080232 17810865) (.lf 14185960 20914044)) (.spT (.lf 12074376 17777988) (.lf 14179084 20879662))) (.lf 18393881 27100115))) (.spC (.spT (.spC (.spT (.lf 12056704 17747281) (.lf 14158331 20844416)) (.spT (.lf 12045009 17709087) (.lf 14144598 20803218))) (.lf 18366958 27028299)) (.spT (.spC (.spT (.lf 12039088 17679240) (.lf 14137645 20771849)) (.spT (.lf 12005648 17618843) (.lf 14130785 20737551))) (.lf 18349022 26956553))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11994071 17584208) (.lf 14117159 20699909)) (.spT (.lf 11982426 17559821) (.lf 14103454 20672497))) (.lf 18331329 26885502)) (.spT (.spC (.spT (.lf 11970736 17524767) (.lf 14089694 20634407)) (.spT (.lf 11959103 17486712) (.lf 14076001 20593329))) (.lf 18313445 26813965))) (.spC (.spT (.spC (.spT (.lf 11941596 17456244) (.lf 14055396 20558313)) (.spT (.lf 11914144 17401447) (.lf 14055396 20530968))) (.lf 18286636 26742498)) (.spT (.spC (.spT (.lf 11902515 17369277) (.lf 14041676 20495744)) (.spT (.lf 11890936 17345000) (.lf 14028017 20468426))) (.lf 18268786 26680025)))) (.spC (.spC (.spT (.spC (.spT (.lf 11879330 17310076) (.lf 14014325 20430453)) (.spT (.lf 11867763 17285822) (.lf 14000679 20403161))) (.lf 18250954 26608697)) (.spT (.spC (.spT (.lf 11856179 17246204) (.lf 13987013 20360500)) (.spT (.lf 11844623 17221974) (.lf 13973380 20333235))) (.lf 18233140 26546347))) (.spC (.spT (.spC (.spT (.lf 11833062 17190192) (.lf 13959741 20298416)) (.spT (.lf 11833062 17162953) (.lf 13959741 20271177))) (.lf 18215343 26475167)) (.spT (.spC (.spT (.lf 11821512 17130223) (.lf 13946115 20235413)) (.spT (.lf 11809978 17106040) (.lf 13932509 20208201))) (.lf 18197563 26412938)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B12_sub_60_p0 c4_B12_sub_60_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B12_sub_60_p2 c4_B12_sub_60_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B12_sub_60_p4 c4_B12_sub_60_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B12_sub_60_p6 c4_B12_sub_60_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B12_sub_60_p8 c4_B12_sub_60_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B12_sub_60_p10 c4_B12_sub_60_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B12_sub_60_p12 c4_B12_sub_60_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B12_sub_60_p14 c4_B12_sub_60_p15))))

private theorem c4_B12_sub_61_p0 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11798674 17073902) (.lf 13919173 20173093)) (.spT (.lf 11792913 17048229) (.lf 13912376 20145907))) (.lf 18180144 26351501)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p1 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11781399 17019346) (.lf 13898793 20113999)) (.spT (.lf 11775641 16986893) (.lf 13892000 20080034))) (.lf 18171271 26289392)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p2 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11764141 16961067) (.lf 13878434 20051187)) (.spT (.lf 11704202 16928645) (.lf 13871647 20017254))) (.lf 18153526 26227335)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p3 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11692783 16902849) (.lf 13858114 19988444)) (.spT (.lf 11681342 16878748) (.lf 13844554 19961325))) (.lf 18135815 26165348)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p4 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11667241 16850408) (.lf 13827841 19929263)) (.spT (.lf 11667241 16823453) (.lf 13827841 19902309))) (.lf 18118087 26103446)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p5 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11655847 16797517) (.lf 13814338 19873366)) (.spT (.lf 11644487 16773587) (.lf 13800873 19846437))) (.lf 22413378 32263529)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p6 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11635626 16743820) (.lf 13790372 19814332)) (.spT (.lf 11635626 16717042) (.lf 13790372 19787555))) (.lf 22402487 32198751)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p7 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11624269 16686482) (.lf 13776911 19753998)) (.spT (.lf 11612983 16662709) (.lf 13763536 19727247))) (.lf 22451222 32139704)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p8 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11607243 16631788) (.lf 13756733 19694810)) (.spT (.lf 11595963 16608026) (.lf 13743364 19668072))) (.lf 22440125 32074395)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p9 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11557834 16557401) (.lf 13729956 19641278)) (.spT (.lf 11584650 16557506) (.lf 13729956 19614566))) (.lf 22418232 32015463)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p10 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11546547 16484618) (.lf 13716547 19592273)) (.spT (.lf 11535315 16454283) (.lf 13703205 19558915))) (.lf 22396340 31947702)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p11 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11502931 16426005) (.lf 13696513 19529122)) (.spT (.lf 11497331 16400843) (.lf 13689845 19502449))) (.lf 22385404 31891855)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p12 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11486114 16380791) (.lf 13676489 19479370)) (.spT (.lf 11480516 16355641) (.lf 13669824 19452710))) (.lf 22374463 31836061)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p13 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11469319 16322263) (.lf 13656491 19416311)) (.spT (.lf 11463724 16303787) (.lf 13649829 19396326))) (.lf 22363543 31780295)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p14 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11458135 16278673) (.lf 13643174 19369705)) (.spT (.lf 11452545 16253560) (.lf 13636519 19343084))) (.lf 22341736 31721632)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_61_p15 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11441369 16233540) (.lf 13623212 19320049)) (.spT (.lf 11435783 16208439) (.lf 13616560 19293441))) (.lf 22330832 31665947)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_61 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11798674 17073902) (.lf 13919173 20173093)) (.spT (.lf 11792913 17048229) (.lf 13912376 20145907))) (.lf 18180144 26351501)) (.spT (.spC (.spT (.lf 11781399 17019346) (.lf 13898793 20113999)) (.spT (.lf 11775641 16986893) (.lf 13892000 20080034))) (.lf 18171271 26289392))) (.spC (.spT (.spC (.spT (.lf 11764141 16961067) (.lf 13878434 20051187)) (.spT (.lf 11704202 16928645) (.lf 13871647 20017254))) (.lf 18153526 26227335)) (.spT (.spC (.spT (.lf 11692783 16902849) (.lf 13858114 19988444)) (.spT (.lf 11681342 16878748) (.lf 13844554 19961325))) (.lf 18135815 26165348)))) (.spC (.spC (.spT (.spC (.spT (.lf 11667241 16850408) (.lf 13827841 19929263)) (.spT (.lf 11667241 16823453) (.lf 13827841 19902309))) (.lf 18118087 26103446)) (.spT (.spC (.spT (.lf 11655847 16797517) (.lf 13814338 19873366)) (.spT (.lf 11644487 16773587) (.lf 13800873 19846437))) (.lf 22413378 32263529))) (.spC (.spT (.spC (.spT (.lf 11635626 16743820) (.lf 13790372 19814332)) (.spT (.lf 11635626 16717042) (.lf 13790372 19787555))) (.lf 22402487 32198751)) (.spT (.spC (.spT (.lf 11624269 16686482) (.lf 13776911 19753998)) (.spT (.lf 11612983 16662709) (.lf 13763536 19727247))) (.lf 22451222 32139704))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11607243 16631788) (.lf 13756733 19694810)) (.spT (.lf 11595963 16608026) (.lf 13743364 19668072))) (.lf 22440125 32074395)) (.spT (.spC (.spT (.lf 11557834 16557401) (.lf 13729956 19641278)) (.spT (.lf 11584650 16557506) (.lf 13729956 19614566))) (.lf 22418232 32015463))) (.spC (.spT (.spC (.spT (.lf 11546547 16484618) (.lf 13716547 19592273)) (.spT (.lf 11535315 16454283) (.lf 13703205 19558915))) (.lf 22396340 31947702)) (.spT (.spC (.spT (.lf 11502931 16426005) (.lf 13696513 19529122)) (.spT (.lf 11497331 16400843) (.lf 13689845 19502449))) (.lf 22385404 31891855)))) (.spC (.spC (.spT (.spC (.spT (.lf 11486114 16380791) (.lf 13676489 19479370)) (.spT (.lf 11480516 16355641) (.lf 13669824 19452710))) (.lf 22374463 31836061)) (.spT (.spC (.spT (.lf 11469319 16322263) (.lf 13656491 19416311)) (.spT (.lf 11463724 16303787) (.lf 13649829 19396326))) (.lf 22363543 31780295))) (.spC (.spT (.spC (.spT (.lf 11458135 16278673) (.lf 13643174 19369705)) (.spT (.lf 11452545 16253560) (.lf 13636519 19343084))) (.lf 22341736 31721632)) (.spT (.spC (.spT (.lf 11441369 16233540) (.lf 13623212 19320049)) (.spT (.lf 11435783 16208439) (.lf 13616560 19293441))) (.lf 22330832 31665947)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B12_sub_61_p0 c4_B12_sub_61_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B12_sub_61_p2 c4_B12_sub_61_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B12_sub_61_p4 c4_B12_sub_61_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B12_sub_61_p6 c4_B12_sub_61_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B12_sub_61_p8 c4_B12_sub_61_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B12_sub_61_p10 c4_B12_sub_61_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B12_sub_61_p12 c4_B12_sub_61_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B12_sub_61_p14 c4_B12_sub_61_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12203844 18146128) (.lf 14331120 21281061)) (.spT (.lf 12191938 18114233) (.lf 14317138 21246107))) (.lf 18511048 27478644)) (.spT (.spC (.spT (.lf 12174096 18076640) (.lf 14296187 21203931)) (.spT (.lf 12162208 18044792) (.lf 14282225 21169028))) (.lf 18483958 27406405))) (.spC (.spT (.spC (.spT (.lf 12156255 18011105) (.lf 14275235 21133813)) (.spT (.lf 12144383 17972333) (.lf 14261294 21091991))) (.lf 18456869 27334167)) (.spT (.spC (.spT (.lf 12132535 17942217) (.lf 14247381 21058832)) (.spT (.lf 12120675 17903483) (.lf 14233453 21017051))) (.lf 18438862 27253137)))) (.spC (.spC (.spT (.spC (.spT (.lf 12108827 17873226) (.lf 14219540 20983751)) (.spT (.lf 12096979 17834530) (.lf 14205627 20942010))) (.lf 18420838 27172001)) (.spT (.spC (.spT (.lf 12080232 17810865) (.lf 14185960 20914044)) (.spT (.lf 12074376 17777988) (.lf 14179084 20879662))) (.lf 18393881 27100115))) (.spC (.spT (.spC (.spT (.lf 12056704 17747281) (.lf 14158331 20844416)) (.spT (.lf 12045009 17709087) (.lf 14144598 20803218))) (.lf 18366958 27028299)) (.spT (.spC (.spT (.lf 12039088 17679240) (.lf 14137645 20771849)) (.spT (.lf 12005648 17618843) (.lf 14130785 20737551))) (.lf 18349022 26956553))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11994071 17584208) (.lf 14117159 20699909)) (.spT (.lf 11982426 17559821) (.lf 14103454 20672497))) (.lf 18331329 26885502)) (.spT (.spC (.spT (.lf 11970736 17524767) (.lf 14089694 20634407)) (.spT (.lf 11959103 17486712) (.lf 14076001 20593329))) (.lf 18313445 26813965))) (.spC (.spT (.spC (.spT (.lf 11941596 17456244) (.lf 14055396 20558313)) (.spT (.lf 11914144 17401447) (.lf 14055396 20530968))) (.lf 18286636 26742498)) (.spT (.spC (.spT (.lf 11902515 17369277) (.lf 14041676 20495744)) (.spT (.lf 11890936 17345000) (.lf 14028017 20468426))) (.lf 18268786 26680025)))) (.spC (.spC (.spT (.spC (.spT (.lf 11879330 17310076) (.lf 14014325 20430453)) (.spT (.lf 11867763 17285822) (.lf 14000679 20403161))) (.lf 18250954 26608697)) (.spT (.spC (.spT (.lf 11856179 17246204) (.lf 13987013 20360500)) (.spT (.lf 11844623 17221974) (.lf 13973380 20333235))) (.lf 18233140 26546347))) (.spC (.spT (.spC (.spT (.lf 11833062 17190192) (.lf 13959741 20298416)) (.spT (.lf 11833062 17162953) (.lf 13959741 20271177))) (.lf 18215343 26475167)) (.spT (.spC (.spT (.lf 11821512 17130223) (.lf 13946115 20235413)) (.spT (.lf 11809978 17106040) (.lf 13932509 20208201))) (.lf 18197563 26412938)))))) = true) ∧
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11798674 17073902) (.lf 13919173 20173093)) (.spT (.lf 11792913 17048229) (.lf 13912376 20145907))) (.lf 18180144 26351501)) (.spT (.spC (.spT (.lf 11781399 17019346) (.lf 13898793 20113999)) (.spT (.lf 11775641 16986893) (.lf 13892000 20080034))) (.lf 18171271 26289392))) (.spC (.spT (.spC (.spT (.lf 11764141 16961067) (.lf 13878434 20051187)) (.spT (.lf 11704202 16928645) (.lf 13871647 20017254))) (.lf 18153526 26227335)) (.spT (.spC (.spT (.lf 11692783 16902849) (.lf 13858114 19988444)) (.spT (.lf 11681342 16878748) (.lf 13844554 19961325))) (.lf 18135815 26165348)))) (.spC (.spC (.spT (.spC (.spT (.lf 11667241 16850408) (.lf 13827841 19929263)) (.spT (.lf 11667241 16823453) (.lf 13827841 19902309))) (.lf 18118087 26103446)) (.spT (.spC (.spT (.lf 11655847 16797517) (.lf 13814338 19873366)) (.spT (.lf 11644487 16773587) (.lf 13800873 19846437))) (.lf 22413378 32263529))) (.spC (.spT (.spC (.spT (.lf 11635626 16743820) (.lf 13790372 19814332)) (.spT (.lf 11635626 16717042) (.lf 13790372 19787555))) (.lf 22402487 32198751)) (.spT (.spC (.spT (.lf 11624269 16686482) (.lf 13776911 19753998)) (.spT (.lf 11612983 16662709) (.lf 13763536 19727247))) (.lf 22451222 32139704))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11607243 16631788) (.lf 13756733 19694810)) (.spT (.lf 11595963 16608026) (.lf 13743364 19668072))) (.lf 22440125 32074395)) (.spT (.spC (.spT (.lf 11557834 16557401) (.lf 13729956 19641278)) (.spT (.lf 11584650 16557506) (.lf 13729956 19614566))) (.lf 22418232 32015463))) (.spC (.spT (.spC (.spT (.lf 11546547 16484618) (.lf 13716547 19592273)) (.spT (.lf 11535315 16454283) (.lf 13703205 19558915))) (.lf 22396340 31947702)) (.spT (.spC (.spT (.lf 11502931 16426005) (.lf 13696513 19529122)) (.spT (.lf 11497331 16400843) (.lf 13689845 19502449))) (.lf 22385404 31891855)))) (.spC (.spC (.spT (.spC (.spT (.lf 11486114 16380791) (.lf 13676489 19479370)) (.spT (.lf 11480516 16355641) (.lf 13669824 19452710))) (.lf 22374463 31836061)) (.spT (.spC (.spT (.lf 11469319 16322263) (.lf 13656491 19416311)) (.spT (.lf 11463724 16303787) (.lf 13649829 19396326))) (.lf 22363543 31780295))) (.spC (.spT (.spC (.spT (.lf 11458135 16278673) (.lf 13643174 19369705)) (.spT (.lf 11452545 16253560) (.lf 13636519 19343084))) (.lf 22341736 31721632)) (.spT (.spC (.spT (.lf 11441369 16233540) (.lf 13623212 19320049)) (.spT (.lf 11435783 16208439) (.lf 13616560 19293441))) (.lf 22330832 31665947)))))) = true) :=
  ⟨c4_B12_sub_60, c4_B12_sub_61⟩
