-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:23:30.707558+00:00
-- url     : https://prove2.me/submissions/4c15c9e1-b6b9-43eb-b2cc-a16a0bb02929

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

private theorem c4_B7_sub_62_p0 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13259231 17798950) (.lf 15570473 20840057)) (.spT (.lf 13246295 17771535) (.lf 15555282 20809676))) (.lf 24668477 33050162)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p1 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13233359 17742849) (.lf 15540091 20778023)) (.spT (.lf 13213984 17709372) (.lf 15517339 20740102))) (.lf 24632360 32962666)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p2 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13201114 17677654) (.lf 15502226 20705432)) (.spT (.lf 13188216 17650319) (.lf 15487079 20675140))) (.lf 24596347 32894981)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p3 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13175346 17614171) (.lf 15471966 20636039)) (.spT (.lf 13162467 17526498) (.lf 15456842 20605791))) (.lf 24560335 32807741)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p4 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13149604 17494832) (.lf 15441736 20571115)) (.spT (.lf 13130313 17469141) (.lf 15419083 20540911))) (.lf 24680541 32740078)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p5 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13118482 17502727) (.lf 15405190 20511553)) (.spT (.lf 13105771 17400742) (.lf 15390263 20466771))) (.lf 24644405 32662851)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p6 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13092960 17371253) (.lf 15375219 20434285)) (.spT (.lf 13080260 17344398) (.lf 15360306 20404459))) (.lf 24620315 32588617)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p7 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13067459 17377948) (.lf 15345273 20375071)) (.spT (.lf 13061118 17349620) (.lf 15337827 20345289))) (.lf 24584285 32511617)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p8 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13042009 17317197) (.lf 15315387 20308483)) (.spT (.lf 13042009 17294893) (.lf 15315387 20286179))) (.lf 24548317 32434707)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p9 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13010271 17267700) (.lf 15278116 20251707)) (.spT (.lf 12997627 17233481) (.lf 15263268 20214588))) (.lf 24512375 32367601)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p10 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12984952 17196761) (.lf 15248385 20174961)) (.spT (.lf 12972321 17169992) (.lf 15233552 20145295))) (.lf 24488472 32293873)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p11 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12965941 17151922) (.lf 15226059 20125762)) (.spT (.lf 12940715 17009363) (.lf 15196436 20096139))) (.lf 24452618 32226930)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p12 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12940715 17090922) (.lf 15196436 20058976)) (.spT (.lf 12928115 16960408) (.lf 15181639 20044179))) (.lf 24428808 32163158)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p13 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12856257 16985462) (.lf 15166828 20006979)) (.spT (.lf 12890326 16887875) (.lf 15137263 19962631))) (.lf 24404975 32099352)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p14 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12837436 16931267) (.lf 15144625 19948360)) (.spT (.lf 12824924 16845585) (.lf 15129865 19918839))) (.lf 24369249 32023032)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_62_p15 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12812406 16870508) (.lf 15115096 19881718)) (.spT (.lf 12799906 16843953) (.lf 15100350 19852226))) (.lf 24345462 32036393)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_62 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13259231 17798950) (.lf 15570473 20840057)) (.spT (.lf 13246295 17771535) (.lf 15555282 20809676))) (.lf 24668477 33050162)) (.spT (.spC (.spT (.lf 13233359 17742849) (.lf 15540091 20778023)) (.spT (.lf 13213984 17709372) (.lf 15517339 20740102))) (.lf 24632360 32962666))) (.spC (.spT (.spC (.spT (.lf 13201114 17677654) (.lf 15502226 20705432)) (.spT (.lf 13188216 17650319) (.lf 15487079 20675140))) (.lf 24596347 32894981)) (.spT (.spC (.spT (.lf 13175346 17614171) (.lf 15471966 20636039)) (.spT (.lf 13162467 17526498) (.lf 15456842 20605791))) (.lf 24560335 32807741)))) (.spC (.spC (.spT (.spC (.spT (.lf 13149604 17494832) (.lf 15441736 20571115)) (.spT (.lf 13130313 17469141) (.lf 15419083 20540911))) (.lf 24680541 32740078)) (.spT (.spC (.spT (.lf 13118482 17502727) (.lf 15405190 20511553)) (.spT (.lf 13105771 17400742) (.lf 15390263 20466771))) (.lf 24644405 32662851))) (.spC (.spT (.spC (.spT (.lf 13092960 17371253) (.lf 15375219 20434285)) (.spT (.lf 13080260 17344398) (.lf 15360306 20404459))) (.lf 24620315 32588617)) (.spT (.spC (.spT (.lf 13067459 17377948) (.lf 15345273 20375071)) (.spT (.lf 13061118 17349620) (.lf 15337827 20345289))) (.lf 24584285 32511617))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13042009 17317197) (.lf 15315387 20308483)) (.spT (.lf 13042009 17294893) (.lf 15315387 20286179))) (.lf 24548317 32434707)) (.spT (.spC (.spT (.lf 13010271 17267700) (.lf 15278116 20251707)) (.spT (.lf 12997627 17233481) (.lf 15263268 20214588))) (.lf 24512375 32367601))) (.spC (.spT (.spC (.spT (.lf 12984952 17196761) (.lf 15248385 20174961)) (.spT (.lf 12972321 17169992) (.lf 15233552 20145295))) (.lf 24488472 32293873)) (.spT (.spC (.spT (.lf 12965941 17151922) (.lf 15226059 20125762)) (.spT (.lf 12940715 17009363) (.lf 15196436 20096139))) (.lf 24452618 32226930)))) (.spC (.spC (.spT (.spC (.spT (.lf 12940715 17090922) (.lf 15196436 20058976)) (.spT (.lf 12928115 16960408) (.lf 15181639 20044179))) (.lf 24428808 32163158)) (.spT (.spC (.spT (.lf 12856257 16985462) (.lf 15166828 20006979)) (.spT (.lf 12890326 16887875) (.lf 15137263 19962631))) (.lf 24404975 32099352))) (.spC (.spT (.spC (.spT (.lf 12837436 16931267) (.lf 15144625 19948360)) (.spT (.lf 12824924 16845585) (.lf 15129865 19918839))) (.lf 24369249 32023032)) (.spT (.spC (.spT (.lf 12812406 16870508) (.lf 15115096 19881718)) (.spT (.lf 12799906 16843953) (.lf 15100350 19852226))) (.lf 24345462 32036393)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B7_sub_62_p0 c4_B7_sub_62_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B7_sub_62_p2 c4_B7_sub_62_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B7_sub_62_p4 c4_B7_sub_62_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B7_sub_62_p6 c4_B7_sub_62_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B7_sub_62_p8 c4_B7_sub_62_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B7_sub_62_p10 c4_B7_sub_62_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B7_sub_62_p12 c4_B7_sub_62_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B7_sub_62_p14 c4_B7_sub_62_p15))))

private theorem c4_B7_sub_63_p0 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12787358 16764915) (.lf 15085547 19829166)) (.spT (.lf 12751668 16766410) (.lf 15078184 19799717))) (.lf 24309726 31969305)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p1 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12762401 16711764) (.lf 15056104 19770035)) (.spT (.lf 12726774 16691192) (.lf 15048749 19747969))) (.lf 24285986 31905673)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p2 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12737493 16658678) (.lf 15026720 19710981)) (.spT (.lf 12701929 16630779) (.lf 15019371 19681589))) (.lf 24262292 31842127)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p3 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12689525 16611489) (.lf 15004704 19659320)) (.spT (.lf 12677109 16585108) (.lf 14990022 19629956))) (.lf 24238599 31778619)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p4 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12661830 16552811) (.lf 14971956 19593990)) (.spT (.lf 12655659 16532405) (.lf 14964659 19572101))) (.lf 24214951 31734317)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p5 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12643312 16510790) (.lf 14950060 19547521)) (.spT (.lf 12607963 16483114) (.lf 14942771 19518364))) (.lf 24267882 31737981)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p6 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12595626 16458690) (.lf 14928149 19490971)) (.spT (.lf 12583338 16432521) (.lf 14913585 19461843))) (.lf 24244136 31684067)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p7 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12571061 16384127) (.lf 14899036 19439593)) (.spT (.lf 12558785 16358011) (.lf 14884486 19410494))) (.lf 24220483 31620793)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p8 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12552724 16337468) (.lf 14877302 19388477)) (.spT (.lf 12546592 16309887) (.lf 14870034 19359406))) (.lf 24196968 31557851)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p9 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12534351 16295199) (.lf 14855527 19341742)) (.spT (.lf 12528225 16267645) (.lf 14848266 19312699))) (.lf 24173361 31513765)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p10 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12509879 16235437) (.lf 14826523 19276032)) (.spT (.lf 12474815 16193473) (.lf 14819269 19261525))) (.lf 24149772 31450684)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p11 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12442638 16164080) (.lf 14815420 19231335)) (.spT (.lf 12424465 16146921) (.lf 14793781 19209696))) (.lf 24137985 31400119)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p12 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12418401 16121314) (.lf 14786561 19182594)) (.spT (.lf 12406297 16102680) (.lf 14772150 19160976))) (.lf 24190518 31346718)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p13 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12400234 16077005) (.lf 14764930 19133807)) (.spT (.lf 12394188 16049700) (.lf 14757731 19105012))) (.lf 24166906 31293257)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p14 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12382090 16032755) (.lf 14743326 19085084)) (.spT (.lf 12370010 16014157) (.lf 14728942 19063509))) (.lf 24143317 31239857)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_63_p15 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12363973 15992761) (.lf 14721754 19040624)) (.spT (.lf 12351899 15974172) (.lf 14707377 19019059))) (.lf 24131534 31189465)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_63 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12787358 16764915) (.lf 15085547 19829166)) (.spT (.lf 12751668 16766410) (.lf 15078184 19799717))) (.lf 24309726 31969305)) (.spT (.spC (.spT (.lf 12762401 16711764) (.lf 15056104 19770035)) (.spT (.lf 12726774 16691192) (.lf 15048749 19747969))) (.lf 24285986 31905673))) (.spC (.spT (.spC (.spT (.lf 12737493 16658678) (.lf 15026720 19710981)) (.spT (.lf 12701929 16630779) (.lf 15019371 19681589))) (.lf 24262292 31842127)) (.spT (.spC (.spT (.lf 12689525 16611489) (.lf 15004704 19659320)) (.spT (.lf 12677109 16585108) (.lf 14990022 19629956))) (.lf 24238599 31778619)))) (.spC (.spC (.spT (.spC (.spT (.lf 12661830 16552811) (.lf 14971956 19593990)) (.spT (.lf 12655659 16532405) (.lf 14964659 19572101))) (.lf 24214951 31734317)) (.spT (.spC (.spT (.lf 12643312 16510790) (.lf 14950060 19547521)) (.spT (.lf 12607963 16483114) (.lf 14942771 19518364))) (.lf 24267882 31737981))) (.spC (.spT (.spC (.spT (.lf 12595626 16458690) (.lf 14928149 19490971)) (.spT (.lf 12583338 16432521) (.lf 14913585 19461843))) (.lf 24244136 31684067)) (.spT (.spC (.spT (.lf 12571061 16384127) (.lf 14899036 19439593)) (.spT (.lf 12558785 16358011) (.lf 14884486 19410494))) (.lf 24220483 31620793))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12552724 16337468) (.lf 14877302 19388477)) (.spT (.lf 12546592 16309887) (.lf 14870034 19359406))) (.lf 24196968 31557851)) (.spT (.spC (.spT (.lf 12534351 16295199) (.lf 14855527 19341742)) (.spT (.lf 12528225 16267645) (.lf 14848266 19312699))) (.lf 24173361 31513765))) (.spC (.spT (.spC (.spT (.lf 12509879 16235437) (.lf 14826523 19276032)) (.spT (.lf 12474815 16193473) (.lf 14819269 19261525))) (.lf 24149772 31450684)) (.spT (.spC (.spT (.lf 12442638 16164080) (.lf 14815420 19231335)) (.spT (.lf 12424465 16146921) (.lf 14793781 19209696))) (.lf 24137985 31400119)))) (.spC (.spC (.spT (.spC (.spT (.lf 12418401 16121314) (.lf 14786561 19182594)) (.spT (.lf 12406297 16102680) (.lf 14772150 19160976))) (.lf 24190518 31346718)) (.spT (.spC (.spT (.lf 12400234 16077005) (.lf 14764930 19133807)) (.spT (.lf 12394188 16049700) (.lf 14757731 19105012))) (.lf 24166906 31293257))) (.spC (.spT (.spC (.spT (.lf 12382090 16032755) (.lf 14743326 19085084)) (.spT (.lf 12370010 16014157) (.lf 14728942 19063509))) (.lf 24143317 31239857)) (.spT (.spC (.spT (.lf 12363973 15992761) (.lf 14721754 19040624)) (.spT (.lf 12351899 15974172) (.lf 14707377 19019059))) (.lf 24131534 31189465)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B7_sub_63_p0 c4_B7_sub_63_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B7_sub_63_p2 c4_B7_sub_63_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B7_sub_63_p4 c4_B7_sub_63_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B7_sub_63_p6 c4_B7_sub_63_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B7_sub_63_p8 c4_B7_sub_63_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B7_sub_63_p10 c4_B7_sub_63_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B7_sub_63_p12 c4_B7_sub_63_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B7_sub_63_p14 c4_B7_sub_63_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13259231 17798950) (.lf 15570473 20840057)) (.spT (.lf 13246295 17771535) (.lf 15555282 20809676))) (.lf 24668477 33050162)) (.spT (.spC (.spT (.lf 13233359 17742849) (.lf 15540091 20778023)) (.spT (.lf 13213984 17709372) (.lf 15517339 20740102))) (.lf 24632360 32962666))) (.spC (.spT (.spC (.spT (.lf 13201114 17677654) (.lf 15502226 20705432)) (.spT (.lf 13188216 17650319) (.lf 15487079 20675140))) (.lf 24596347 32894981)) (.spT (.spC (.spT (.lf 13175346 17614171) (.lf 15471966 20636039)) (.spT (.lf 13162467 17526498) (.lf 15456842 20605791))) (.lf 24560335 32807741)))) (.spC (.spC (.spT (.spC (.spT (.lf 13149604 17494832) (.lf 15441736 20571115)) (.spT (.lf 13130313 17469141) (.lf 15419083 20540911))) (.lf 24680541 32740078)) (.spT (.spC (.spT (.lf 13118482 17502727) (.lf 15405190 20511553)) (.spT (.lf 13105771 17400742) (.lf 15390263 20466771))) (.lf 24644405 32662851))) (.spC (.spT (.spC (.spT (.lf 13092960 17371253) (.lf 15375219 20434285)) (.spT (.lf 13080260 17344398) (.lf 15360306 20404459))) (.lf 24620315 32588617)) (.spT (.spC (.spT (.lf 13067459 17377948) (.lf 15345273 20375071)) (.spT (.lf 13061118 17349620) (.lf 15337827 20345289))) (.lf 24584285 32511617))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13042009 17317197) (.lf 15315387 20308483)) (.spT (.lf 13042009 17294893) (.lf 15315387 20286179))) (.lf 24548317 32434707)) (.spT (.spC (.spT (.lf 13010271 17267700) (.lf 15278116 20251707)) (.spT (.lf 12997627 17233481) (.lf 15263268 20214588))) (.lf 24512375 32367601))) (.spC (.spT (.spC (.spT (.lf 12984952 17196761) (.lf 15248385 20174961)) (.spT (.lf 12972321 17169992) (.lf 15233552 20145295))) (.lf 24488472 32293873)) (.spT (.spC (.spT (.lf 12965941 17151922) (.lf 15226059 20125762)) (.spT (.lf 12940715 17009363) (.lf 15196436 20096139))) (.lf 24452618 32226930)))) (.spC (.spC (.spT (.spC (.spT (.lf 12940715 17090922) (.lf 15196436 20058976)) (.spT (.lf 12928115 16960408) (.lf 15181639 20044179))) (.lf 24428808 32163158)) (.spT (.spC (.spT (.lf 12856257 16985462) (.lf 15166828 20006979)) (.spT (.lf 12890326 16887875) (.lf 15137263 19962631))) (.lf 24404975 32099352))) (.spC (.spT (.spC (.spT (.lf 12837436 16931267) (.lf 15144625 19948360)) (.spT (.lf 12824924 16845585) (.lf 15129865 19918839))) (.lf 24369249 32023032)) (.spT (.spC (.spT (.lf 12812406 16870508) (.lf 15115096 19881718)) (.spT (.lf 12799906 16843953) (.lf 15100350 19852226))) (.lf 24345462 32036393)))))) = true) ∧
    (evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12787358 16764915) (.lf 15085547 19829166)) (.spT (.lf 12751668 16766410) (.lf 15078184 19799717))) (.lf 24309726 31969305)) (.spT (.spC (.spT (.lf 12762401 16711764) (.lf 15056104 19770035)) (.spT (.lf 12726774 16691192) (.lf 15048749 19747969))) (.lf 24285986 31905673))) (.spC (.spT (.spC (.spT (.lf 12737493 16658678) (.lf 15026720 19710981)) (.spT (.lf 12701929 16630779) (.lf 15019371 19681589))) (.lf 24262292 31842127)) (.spT (.spC (.spT (.lf 12689525 16611489) (.lf 15004704 19659320)) (.spT (.lf 12677109 16585108) (.lf 14990022 19629956))) (.lf 24238599 31778619)))) (.spC (.spC (.spT (.spC (.spT (.lf 12661830 16552811) (.lf 14971956 19593990)) (.spT (.lf 12655659 16532405) (.lf 14964659 19572101))) (.lf 24214951 31734317)) (.spT (.spC (.spT (.lf 12643312 16510790) (.lf 14950060 19547521)) (.spT (.lf 12607963 16483114) (.lf 14942771 19518364))) (.lf 24267882 31737981))) (.spC (.spT (.spC (.spT (.lf 12595626 16458690) (.lf 14928149 19490971)) (.spT (.lf 12583338 16432521) (.lf 14913585 19461843))) (.lf 24244136 31684067)) (.spT (.spC (.spT (.lf 12571061 16384127) (.lf 14899036 19439593)) (.spT (.lf 12558785 16358011) (.lf 14884486 19410494))) (.lf 24220483 31620793))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12552724 16337468) (.lf 14877302 19388477)) (.spT (.lf 12546592 16309887) (.lf 14870034 19359406))) (.lf 24196968 31557851)) (.spT (.spC (.spT (.lf 12534351 16295199) (.lf 14855527 19341742)) (.spT (.lf 12528225 16267645) (.lf 14848266 19312699))) (.lf 24173361 31513765))) (.spC (.spT (.spC (.spT (.lf 12509879 16235437) (.lf 14826523 19276032)) (.spT (.lf 12474815 16193473) (.lf 14819269 19261525))) (.lf 24149772 31450684)) (.spT (.spC (.spT (.lf 12442638 16164080) (.lf 14815420 19231335)) (.spT (.lf 12424465 16146921) (.lf 14793781 19209696))) (.lf 24137985 31400119)))) (.spC (.spC (.spT (.spC (.spT (.lf 12418401 16121314) (.lf 14786561 19182594)) (.spT (.lf 12406297 16102680) (.lf 14772150 19160976))) (.lf 24190518 31346718)) (.spT (.spC (.spT (.lf 12400234 16077005) (.lf 14764930 19133807)) (.spT (.lf 12394188 16049700) (.lf 14757731 19105012))) (.lf 24166906 31293257))) (.spC (.spT (.spC (.spT (.lf 12382090 16032755) (.lf 14743326 19085084)) (.spT (.lf 12370010 16014157) (.lf 14728942 19063509))) (.lf 24143317 31239857)) (.spT (.spC (.spT (.lf 12363973 15992761) (.lf 14721754 19040624)) (.spT (.lf 12351899 15974172) (.lf 14707377 19019059))) (.lf 24131534 31189465)))))) = true) :=
  ⟨c4_B7_sub_62, c4_B7_sub_63⟩
