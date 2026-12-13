-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P01_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:47:28.716306+00:00
-- url     : https://prove2.me/submissions/b8bd49ed-a600-40fa-a94c-49acc1ebbb9e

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_59_p0 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12138350 18179759) (.lf 14254209 21297867)) (.spT (.lf 12126507 18148034) (.lf 14240302 21263100))) (.lf 18411704 27496955)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p1 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12114674 18109176) (.lf 14226406 21221202)) (.spT (.lf 12096936 18072073) (.lf 14205576 21179543))) (.lf 18384760 27425104)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p2 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12085131 18037200) (.lf 14191714 21141638)) (.spT (.lf 12073318 17998617) (.lf 14177841 21100020))) (.lf 18366819 27353359)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p3 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12067446 17970199) (.lf 14170946 21070093)) (.spT (.lf 12055650 17931672) (.lf 14157093 21028536))) (.lf 18339941 27272724)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p4 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12037967 17906252) (.lf 14136328 20998573)) (.spT (.lf 12037967 17864756) (.lf 14136328 20957077))) (.lf 18313040 27192107)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p5 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12014450 17833019) (.lf 14108711 20919300)) (.spT (.lf 12014450 17805382) (.lf 14108711 20891663))) (.lf 18295165 27120606)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p6 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11996847 17772214) (.lf 14088041 20853973)) (.spT (.lf 11990969 17691110) (.lf 14081138 20826363))) (.lf 18277312 27049228)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p7 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11973422 17707056) (.lf 14060532 20782797)) (.spT (.lf 11918498 17624562) (.lf 14060532 20755228))) (.lf 18250565 26968986)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p8 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11929651 17585805) (.lf 14041336 20712196)) (.spT (.lf 11945467 17561576) (.lf 14027704 20684932))) (.lf 18232872 26897952)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p9 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11922209 17529772) (.lf 14000393 20647047)) (.spT (.lf 11867520 17488915) (.lf 14000393 20606190))) (.lf 18215075 26826764)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p10 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11855937 17463021) (.lf 13986727 20577254)) (.spT (.lf 11844404 17425233) (.lf 13973121 20536436))) (.lf 18197295 26764545)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p11 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11838603 17402565) (.lf 13966279 20512244)) (.spT (.lf 11827082 17371610) (.lf 13952686 20478263))) (.lf 18179533 26693496)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p12 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11821293 17342166) (.lf 13945857 20447298)) (.spT (.lf 11804027 17305964) (.lf 13925488 20406561))) (.lf 18161788 26622517)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p13 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11798255 17278633) (.lf 13918678 20377714)) (.spT (.lf 11786755 17240956) (.lf 13905112 20337016))) (.lf 18144061 26560471)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p14 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11775245 17216113) (.lf 13891533 20309150)) (.spT (.lf 11769504 17183756) (.lf 13884760 20275284))) (.lf 18117504 26489630)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_59_p15 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11752280 17156468) (.lf 13864441 20243473)) (.spT (.lf 11746542 17130896) (.lf 13857671 20216394))) (.lf 18108658 26427705)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_59 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12138350 18179759) (.lf 14254209 21297867)) (.spT (.lf 12126507 18148034) (.lf 14240302 21263100))) (.lf 18411704 27496955)) (.spT (.spC (.spT (.lf 12114674 18109176) (.lf 14226406 21221202)) (.spT (.lf 12096936 18072073) (.lf 14205576 21179543))) (.lf 18384760 27425104))) (.spC (.spT (.spC (.spT (.lf 12085131 18037200) (.lf 14191714 21141638)) (.spT (.lf 12073318 17998617) (.lf 14177841 21100020))) (.lf 18366819 27353359)) (.spT (.spC (.spT (.lf 12067446 17970199) (.lf 14170946 21070093)) (.spT (.lf 12055650 17931672) (.lf 14157093 21028536))) (.lf 18339941 27272724)))) (.spC (.spC (.spT (.spC (.spT (.lf 12037967 17906252) (.lf 14136328 20998573)) (.spT (.lf 12037967 17864756) (.lf 14136328 20957077))) (.lf 18313040 27192107)) (.spT (.spC (.spT (.lf 12014450 17833019) (.lf 14108711 20919300)) (.spT (.lf 12014450 17805382) (.lf 14108711 20891663))) (.lf 18295165 27120606))) (.spC (.spT (.spC (.spT (.lf 11996847 17772214) (.lf 14088041 20853973)) (.spT (.lf 11990969 17691110) (.lf 14081138 20826363))) (.lf 18277312 27049228)) (.spT (.spC (.spT (.lf 11973422 17707056) (.lf 14060532 20782797)) (.spT (.lf 11918498 17624562) (.lf 14060532 20755228))) (.lf 18250565 26968986))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11929651 17585805) (.lf 14041336 20712196)) (.spT (.lf 11945467 17561576) (.lf 14027704 20684932))) (.lf 18232872 26897952)) (.spT (.spC (.spT (.lf 11922209 17529772) (.lf 14000393 20647047)) (.spT (.lf 11867520 17488915) (.lf 14000393 20606190))) (.lf 18215075 26826764))) (.spC (.spT (.spC (.spT (.lf 11855937 17463021) (.lf 13986727 20577254)) (.spT (.lf 11844404 17425233) (.lf 13973121 20536436))) (.lf 18197295 26764545)) (.spT (.spC (.spT (.lf 11838603 17402565) (.lf 13966279 20512244)) (.spT (.lf 11827082 17371610) (.lf 13952686 20478263))) (.lf 18179533 26693496)))) (.spC (.spC (.spT (.spC (.spT (.lf 11821293 17342166) (.lf 13945857 20447298)) (.spT (.lf 11804027 17305964) (.lf 13925488 20406561))) (.lf 18161788 26622517)) (.spT (.spC (.spT (.lf 11798255 17278633) (.lf 13918678 20377714)) (.spT (.lf 11786755 17240956) (.lf 13905112 20337016))) (.lf 18144061 26560471))) (.spC (.spT (.spC (.spT (.lf 11775245 17216113) (.lf 13891533 20309150)) (.spT (.lf 11769504 17183756) (.lf 13884760 20275284))) (.lf 18117504 26489630)) (.spT (.spC (.spT (.lf 11752280 17156468) (.lf 13864441 20243473)) (.spT (.lf 11746542 17130896) (.lf 13857671 20216394))) (.lf 18108658 26427705)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B13_sub_59_p0 c4_B13_sub_59_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B13_sub_59_p2 c4_B13_sub_59_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B13_sub_59_p4 c4_B13_sub_59_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B13_sub_59_p6 c4_B13_sub_59_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B13_sub_59_p8 c4_B13_sub_59_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B13_sub_59_p10 c4_B13_sub_59_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B13_sub_59_p12 c4_B13_sub_59_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B13_sub_59_p14 c4_B13_sub_59_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12138350 18179759) (.lf 14254209 21297867)) (.spT (.lf 12126507 18148034) (.lf 14240302 21263100))) (.lf 18411704 27496955)) (.spT (.spC (.spT (.lf 12114674 18109176) (.lf 14226406 21221202)) (.spT (.lf 12096936 18072073) (.lf 14205576 21179543))) (.lf 18384760 27425104))) (.spC (.spT (.spC (.spT (.lf 12085131 18037200) (.lf 14191714 21141638)) (.spT (.lf 12073318 17998617) (.lf 14177841 21100020))) (.lf 18366819 27353359)) (.spT (.spC (.spT (.lf 12067446 17970199) (.lf 14170946 21070093)) (.spT (.lf 12055650 17931672) (.lf 14157093 21028536))) (.lf 18339941 27272724)))) (.spC (.spC (.spT (.spC (.spT (.lf 12037967 17906252) (.lf 14136328 20998573)) (.spT (.lf 12037967 17864756) (.lf 14136328 20957077))) (.lf 18313040 27192107)) (.spT (.spC (.spT (.lf 12014450 17833019) (.lf 14108711 20919300)) (.spT (.lf 12014450 17805382) (.lf 14108711 20891663))) (.lf 18295165 27120606))) (.spC (.spT (.spC (.spT (.lf 11996847 17772214) (.lf 14088041 20853973)) (.spT (.lf 11990969 17691110) (.lf 14081138 20826363))) (.lf 18277312 27049228)) (.spT (.spC (.spT (.lf 11973422 17707056) (.lf 14060532 20782797)) (.spT (.lf 11918498 17624562) (.lf 14060532 20755228))) (.lf 18250565 26968986))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11929651 17585805) (.lf 14041336 20712196)) (.spT (.lf 11945467 17561576) (.lf 14027704 20684932))) (.lf 18232872 26897952)) (.spT (.spC (.spT (.lf 11922209 17529772) (.lf 14000393 20647047)) (.spT (.lf 11867520 17488915) (.lf 14000393 20606190))) (.lf 18215075 26826764))) (.spC (.spT (.spC (.spT (.lf 11855937 17463021) (.lf 13986727 20577254)) (.spT (.lf 11844404 17425233) (.lf 13973121 20536436))) (.lf 18197295 26764545)) (.spT (.spC (.spT (.lf 11838603 17402565) (.lf 13966279 20512244)) (.spT (.lf 11827082 17371610) (.lf 13952686 20478263))) (.lf 18179533 26693496)))) (.spC (.spC (.spT (.spC (.spT (.lf 11821293 17342166) (.lf 13945857 20447298)) (.spT (.lf 11804027 17305964) (.lf 13925488 20406561))) (.lf 18161788 26622517)) (.spT (.spC (.spT (.lf 11798255 17278633) (.lf 13918678 20377714)) (.spT (.lf 11786755 17240956) (.lf 13905112 20337016))) (.lf 18144061 26560471))) (.spC (.spT (.spC (.spT (.lf 11775245 17216113) (.lf 13891533 20309150)) (.spT (.lf 11769504 17183756) (.lf 13884760 20275284))) (.lf 18117504 26489630)) (.spT (.spC (.spT (.lf 11752280 17156468) (.lf 13864441 20243473)) (.spT (.lf 11746542 17130896) (.lf 13857671 20216394))) (.lf 18108658 26427705)))))) = true) :=
  c4_B13_sub_59
