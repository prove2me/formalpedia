-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:33.0847+00:00
-- url     : https://prove2.me/submissions/7ebdfbe2-b1af-47d1-ae97-c78d99dd01b1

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_61_p0 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12795288 18073193) (.lf 15025659 21242668)) (.spT (.lf 12782811 18039653) (.lf 15011007 21206038))) (.lf 19398699 27434336)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p1 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12764101 18011222) (.lf 14989036 21172972)) (.spT (.lf 12751636 17977716) (.lf 14974399 21136378))) (.lf 19379764 27358596)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p2 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12739187 17943474) (.lf 14959779 21099052)) (.spT (.lf 12732963 17974191) (.lf 14952471 21069820))) (.lf 19351385 27282927)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p3 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12714321 17875836) (.lf 14930578 21025254)) (.spT (.lf 12701892 17842427) (.lf 14915983 20988767))) (.lf 19323052 27207372)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p4 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12689451 17870608) (.lf 14901374 20955658)) (.spT (.lf 12677035 17837175) (.lf 14886794 20919206))) (.lf 19304127 27131720)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p5 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12665622 17805037) (.lf 14873391 20884293)) (.spT (.lf 12653349 17771990) (.lf 14858978 20848263))) (.lf 19275877 27065804)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p6 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12640998 17743997) (.lf 14844475 20817267)) (.spT (.lf 12628737 17703783) (.lf 14830077 20774072))) (.lf 19257062 26999942)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p7 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12610247 17627494) (.lf 14808363 20751133)) (.spT (.lf 12610247 17642208) (.lf 14808363 20708002))) (.lf 19228867 26924756)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p8 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12563092 17590153) (.lf 14786903 20680385)) (.spT (.lf 12534211 17532560) (.lf 14786903 20651672))) (.lf 19201000 26859418)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p9 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12514657 17506280) (.lf 14763835 20620527)) (.spT (.lf 12502376 17465871) (.lf 14749347 20577061))) (.lf 19182259 26793821)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p10 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12485466 17433604) (.lf 14729398 20540586)) (.spT (.lf 12473321 17407970) (.lf 14715070 20511930))) (.lf 19163540 26728325)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p11 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12467195 17378845) (.lf 14707843 20481281)) (.spT (.lf 12455067 17353249) (.lf 14693535 20452666))) (.lf 19135495 26653541)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p12 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12436790 17323426) (.lf 14671973 20418296)) (.spT (.lf 12424680 17297867) (.lf 14657687 20389723))) (.lf 23585715 32857533)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p13 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12418613 17260704) (.lf 14650530 20351050)) (.spT (.lf 12406509 17235158) (.lf 14636250 20322492))) (.lf 23574198 32798493)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p14 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12400437 17209038) (.lf 14629086 20294861)) (.spT (.lf 12388350 17176400) (.lf 14614828 20259215))) (.lf 23539694 32724085)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_61_p15 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12382301 17151384) (.lf 14607692 20232694)) (.spT (.lf 12364181 17120264) (.lf 14586315 20197065))) (.lf 23528200 32655848)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_61 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12795288 18073193) (.lf 15025659 21242668)) (.spT (.lf 12782811 18039653) (.lf 15011007 21206038))) (.lf 19398699 27434336)) (.spT (.spC (.spT (.lf 12764101 18011222) (.lf 14989036 21172972)) (.spT (.lf 12751636 17977716) (.lf 14974399 21136378))) (.lf 19379764 27358596))) (.spC (.spT (.spC (.spT (.lf 12739187 17943474) (.lf 14959779 21099052)) (.spT (.lf 12732963 17974191) (.lf 14952471 21069820))) (.lf 19351385 27282927)) (.spT (.spC (.spT (.lf 12714321 17875836) (.lf 14930578 21025254)) (.spT (.lf 12701892 17842427) (.lf 14915983 20988767))) (.lf 19323052 27207372)))) (.spC (.spC (.spT (.spC (.spT (.lf 12689451 17870608) (.lf 14901374 20955658)) (.spT (.lf 12677035 17837175) (.lf 14886794 20919206))) (.lf 19304127 27131720)) (.spT (.spC (.spT (.lf 12665622 17805037) (.lf 14873391 20884293)) (.spT (.lf 12653349 17771990) (.lf 14858978 20848263))) (.lf 19275877 27065804))) (.spC (.spT (.spC (.spT (.lf 12640998 17743997) (.lf 14844475 20817267)) (.spT (.lf 12628737 17703783) (.lf 14830077 20774072))) (.lf 19257062 26999942)) (.spT (.spC (.spT (.lf 12610247 17627494) (.lf 14808363 20751133)) (.spT (.lf 12610247 17642208) (.lf 14808363 20708002))) (.lf 19228867 26924756))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12563092 17590153) (.lf 14786903 20680385)) (.spT (.lf 12534211 17532560) (.lf 14786903 20651672))) (.lf 19201000 26859418)) (.spT (.spC (.spT (.lf 12514657 17506280) (.lf 14763835 20620527)) (.spT (.lf 12502376 17465871) (.lf 14749347 20577061))) (.lf 19182259 26793821))) (.spC (.spT (.spC (.spT (.lf 12485466 17433604) (.lf 14729398 20540586)) (.spT (.lf 12473321 17407970) (.lf 14715070 20511930))) (.lf 19163540 26728325)) (.spT (.spC (.spT (.lf 12467195 17378845) (.lf 14707843 20481281)) (.spT (.lf 12455067 17353249) (.lf 14693535 20452666))) (.lf 19135495 26653541)))) (.spC (.spC (.spT (.spC (.spT (.lf 12436790 17323426) (.lf 14671973 20418296)) (.spT (.lf 12424680 17297867) (.lf 14657687 20389723))) (.lf 23585715 32857533)) (.spT (.spC (.spT (.lf 12418613 17260704) (.lf 14650530 20351050)) (.spT (.lf 12406509 17235158) (.lf 14636250 20322492))) (.lf 23574198 32798493))) (.spC (.spT (.spC (.spT (.lf 12400437 17209038) (.lf 14629086 20294861)) (.spT (.lf 12388350 17176400) (.lf 14614828 20259215))) (.lf 23539694 32724085)) (.spT (.spC (.spT (.lf 12382301 17151384) (.lf 14607692 20232694)) (.spT (.lf 12364181 17120264) (.lf 14586315 20197065))) (.lf 23528200 32655848)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B9_sub_61_p0 c4_B9_sub_61_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B9_sub_61_p2 c4_B9_sub_61_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B9_sub_61_p4 c4_B9_sub_61_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B9_sub_61_p6 c4_B9_sub_61_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B9_sub_61_p8 c4_B9_sub_61_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B9_sub_61_p10 c4_B9_sub_61_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B9_sub_61_p12 c4_B9_sub_61_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B9_sub_61_p14 c4_B9_sub_61_p15))))

private theorem c4_B9_sub_62_p0 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12352571 17089970) (.lf 14572618 20163882)) (.spT (.lf 12340507 17064510) (.lf 14558387 20135420))) (.lf 23494629 32583542)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p1 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12340507 17043239) (.lf 14558387 20114149)) (.spT (.lf 12271643 16960990) (.lf 14544170 20085714))) (.lf 23471685 32521680)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p2 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12259694 16933598) (.lf 14530008 20055280)) (.spT (.lf 12247710 16908243) (.lf 14515804 20026873))) (.lf 23448830 32450730)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p3 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12235749 16875870) (.lf 14501629 19991454)) (.spT (.lf 12223777 16850539) (.lf 14487439 19963075))) (.lf 23425931 32388989)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p4 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12223824 16829492) (.lf 14487495 19942040)) (.spT (.lf 12211863 16790011) (.lf 14473319 19899513))) (.lf 23403099 32327491)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p5 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12193945 16770396) (.lf 14452083 19875336)) (.spT (.lf 12193945 16742059) (.lf 14452083 19846999))) (.lf 23391671 32268908)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p6 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12182043 16714715) (.lf 14437977 19816624)) (.spT (.lf 12170100 16689447) (.lf 14423822 19788315))) (.lf 23368839 32198099)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p7 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12152223 16664974) (.lf 14402635 19759290)) (.spT (.lf 12152223 16643752) (.lf 14402635 19738068))) (.lf 23357434 32148870)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p8 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12134364 16613657) (.lf 14381468 19703425)) (.spT (.lf 12134364 16592466) (.lf 14381468 19682234))) (.lf 23323107 32074798)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p9 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12122485 16566526) (.lf 14367389 19653270)) (.spT (.lf 12116528 16539802) (.lf 14360329 19625029))) (.lf 23311725 32025665)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p10 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12110768 16513051) (.lf 14353502 19596811)) (.spT (.lf 12098987 16488126) (.lf 14339540 19568886))) (.lf 23288959 31964321)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p11 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12087183 16469862) (.lf 14325550 19547617)) (.spT (.lf 12047461 16417009) (.lf 14311601 19519719))) (.lf 23413493 31903060)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p12 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12019463 16395658) (.lf 14311547 19498356)) (.spT (.lf 12007760 16370808) (.lf 14297611 19470486))) (.lf 23390606 31841722)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p13 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11996048 16344812) (.lf 14283666 19441466)) (.spT (.lf 11990199 16318465) (.lf 14276702 19413609))) (.lf 23379185 31792733)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p14 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11978495 16297247) (.lf 14262766 19389370)) (.spT (.lf 11972649 16270913) (.lf 14255805 19361527))) (.lf 23367764 31734604)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_62_p15 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11966809 16225619) (.lf 14248851 19342556)) (.spT (.lf 11960969 16199324) (.lf 14241897 19314739))) (.lf 23344966 31682699)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_62 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12352571 17089970) (.lf 14572618 20163882)) (.spT (.lf 12340507 17064510) (.lf 14558387 20135420))) (.lf 23494629 32583542)) (.spT (.spC (.spT (.lf 12340507 17043239) (.lf 14558387 20114149)) (.spT (.lf 12271643 16960990) (.lf 14544170 20085714))) (.lf 23471685 32521680))) (.spC (.spT (.spC (.spT (.lf 12259694 16933598) (.lf 14530008 20055280)) (.spT (.lf 12247710 16908243) (.lf 14515804 20026873))) (.lf 23448830 32450730)) (.spT (.spC (.spT (.lf 12235749 16875870) (.lf 14501629 19991454)) (.spT (.lf 12223777 16850539) (.lf 14487439 19963075))) (.lf 23425931 32388989)))) (.spC (.spC (.spT (.spC (.spT (.lf 12223824 16829492) (.lf 14487495 19942040)) (.spT (.lf 12211863 16790011) (.lf 14473319 19899513))) (.lf 23403099 32327491)) (.spT (.spC (.spT (.lf 12193945 16770396) (.lf 14452083 19875336)) (.spT (.lf 12193945 16742059) (.lf 14452083 19846999))) (.lf 23391671 32268908))) (.spC (.spT (.spC (.spT (.lf 12182043 16714715) (.lf 14437977 19816624)) (.spT (.lf 12170100 16689447) (.lf 14423822 19788315))) (.lf 23368839 32198099)) (.spT (.spC (.spT (.lf 12152223 16664974) (.lf 14402635 19759290)) (.spT (.lf 12152223 16643752) (.lf 14402635 19738068))) (.lf 23357434 32148870))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12134364 16613657) (.lf 14381468 19703425)) (.spT (.lf 12134364 16592466) (.lf 14381468 19682234))) (.lf 23323107 32074798)) (.spT (.spC (.spT (.lf 12122485 16566526) (.lf 14367389 19653270)) (.spT (.lf 12116528 16539802) (.lf 14360329 19625029))) (.lf 23311725 32025665))) (.spC (.spT (.spC (.spT (.lf 12110768 16513051) (.lf 14353502 19596811)) (.spT (.lf 12098987 16488126) (.lf 14339540 19568886))) (.lf 23288959 31964321)) (.spT (.spC (.spT (.lf 12087183 16469862) (.lf 14325550 19547617)) (.spT (.lf 12047461 16417009) (.lf 14311601 19519719))) (.lf 23413493 31903060)))) (.spC (.spC (.spT (.spC (.spT (.lf 12019463 16395658) (.lf 14311547 19498356)) (.spT (.lf 12007760 16370808) (.lf 14297611 19470486))) (.lf 23390606 31841722)) (.spT (.spC (.spT (.lf 11996048 16344812) (.lf 14283666 19441466)) (.spT (.lf 11990199 16318465) (.lf 14276702 19413609))) (.lf 23379185 31792733))) (.spC (.spT (.spC (.spT (.lf 11978495 16297247) (.lf 14262766 19389370)) (.spT (.lf 11972649 16270913) (.lf 14255805 19361527))) (.lf 23367764 31734604)) (.spT (.spC (.spT (.lf 11966809 16225619) (.lf 14248851 19342556)) (.spT (.lf 11960969 16199324) (.lf 14241897 19314739))) (.lf 23344966 31682699)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B9_sub_62_p0 c4_B9_sub_62_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B9_sub_62_p2 c4_B9_sub_62_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B9_sub_62_p4 c4_B9_sub_62_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B9_sub_62_p6 c4_B9_sub_62_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B9_sub_62_p8 c4_B9_sub_62_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B9_sub_62_p10 c4_B9_sub_62_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B9_sub_62_p12 c4_B9_sub_62_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B9_sub_62_p14 c4_B9_sub_62_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12795288 18073193) (.lf 15025659 21242668)) (.spT (.lf 12782811 18039653) (.lf 15011007 21206038))) (.lf 19398699 27434336)) (.spT (.spC (.spT (.lf 12764101 18011222) (.lf 14989036 21172972)) (.spT (.lf 12751636 17977716) (.lf 14974399 21136378))) (.lf 19379764 27358596))) (.spC (.spT (.spC (.spT (.lf 12739187 17943474) (.lf 14959779 21099052)) (.spT (.lf 12732963 17974191) (.lf 14952471 21069820))) (.lf 19351385 27282927)) (.spT (.spC (.spT (.lf 12714321 17875836) (.lf 14930578 21025254)) (.spT (.lf 12701892 17842427) (.lf 14915983 20988767))) (.lf 19323052 27207372)))) (.spC (.spC (.spT (.spC (.spT (.lf 12689451 17870608) (.lf 14901374 20955658)) (.spT (.lf 12677035 17837175) (.lf 14886794 20919206))) (.lf 19304127 27131720)) (.spT (.spC (.spT (.lf 12665622 17805037) (.lf 14873391 20884293)) (.spT (.lf 12653349 17771990) (.lf 14858978 20848263))) (.lf 19275877 27065804))) (.spC (.spT (.spC (.spT (.lf 12640998 17743997) (.lf 14844475 20817267)) (.spT (.lf 12628737 17703783) (.lf 14830077 20774072))) (.lf 19257062 26999942)) (.spT (.spC (.spT (.lf 12610247 17627494) (.lf 14808363 20751133)) (.spT (.lf 12610247 17642208) (.lf 14808363 20708002))) (.lf 19228867 26924756))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12563092 17590153) (.lf 14786903 20680385)) (.spT (.lf 12534211 17532560) (.lf 14786903 20651672))) (.lf 19201000 26859418)) (.spT (.spC (.spT (.lf 12514657 17506280) (.lf 14763835 20620527)) (.spT (.lf 12502376 17465871) (.lf 14749347 20577061))) (.lf 19182259 26793821))) (.spC (.spT (.spC (.spT (.lf 12485466 17433604) (.lf 14729398 20540586)) (.spT (.lf 12473321 17407970) (.lf 14715070 20511930))) (.lf 19163540 26728325)) (.spT (.spC (.spT (.lf 12467195 17378845) (.lf 14707843 20481281)) (.spT (.lf 12455067 17353249) (.lf 14693535 20452666))) (.lf 19135495 26653541)))) (.spC (.spC (.spT (.spC (.spT (.lf 12436790 17323426) (.lf 14671973 20418296)) (.spT (.lf 12424680 17297867) (.lf 14657687 20389723))) (.lf 23585715 32857533)) (.spT (.spC (.spT (.lf 12418613 17260704) (.lf 14650530 20351050)) (.spT (.lf 12406509 17235158) (.lf 14636250 20322492))) (.lf 23574198 32798493))) (.spC (.spT (.spC (.spT (.lf 12400437 17209038) (.lf 14629086 20294861)) (.spT (.lf 12388350 17176400) (.lf 14614828 20259215))) (.lf 23539694 32724085)) (.spT (.spC (.spT (.lf 12382301 17151384) (.lf 14607692 20232694)) (.spT (.lf 12364181 17120264) (.lf 14586315 20197065))) (.lf 23528200 32655848)))))) = true) ∧
    (evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12352571 17089970) (.lf 14572618 20163882)) (.spT (.lf 12340507 17064510) (.lf 14558387 20135420))) (.lf 23494629 32583542)) (.spT (.spC (.spT (.lf 12340507 17043239) (.lf 14558387 20114149)) (.spT (.lf 12271643 16960990) (.lf 14544170 20085714))) (.lf 23471685 32521680))) (.spC (.spT (.spC (.spT (.lf 12259694 16933598) (.lf 14530008 20055280)) (.spT (.lf 12247710 16908243) (.lf 14515804 20026873))) (.lf 23448830 32450730)) (.spT (.spC (.spT (.lf 12235749 16875870) (.lf 14501629 19991454)) (.spT (.lf 12223777 16850539) (.lf 14487439 19963075))) (.lf 23425931 32388989)))) (.spC (.spC (.spT (.spC (.spT (.lf 12223824 16829492) (.lf 14487495 19942040)) (.spT (.lf 12211863 16790011) (.lf 14473319 19899513))) (.lf 23403099 32327491)) (.spT (.spC (.spT (.lf 12193945 16770396) (.lf 14452083 19875336)) (.spT (.lf 12193945 16742059) (.lf 14452083 19846999))) (.lf 23391671 32268908))) (.spC (.spT (.spC (.spT (.lf 12182043 16714715) (.lf 14437977 19816624)) (.spT (.lf 12170100 16689447) (.lf 14423822 19788315))) (.lf 23368839 32198099)) (.spT (.spC (.spT (.lf 12152223 16664974) (.lf 14402635 19759290)) (.spT (.lf 12152223 16643752) (.lf 14402635 19738068))) (.lf 23357434 32148870))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12134364 16613657) (.lf 14381468 19703425)) (.spT (.lf 12134364 16592466) (.lf 14381468 19682234))) (.lf 23323107 32074798)) (.spT (.spC (.spT (.lf 12122485 16566526) (.lf 14367389 19653270)) (.spT (.lf 12116528 16539802) (.lf 14360329 19625029))) (.lf 23311725 32025665))) (.spC (.spT (.spC (.spT (.lf 12110768 16513051) (.lf 14353502 19596811)) (.spT (.lf 12098987 16488126) (.lf 14339540 19568886))) (.lf 23288959 31964321)) (.spT (.spC (.spT (.lf 12087183 16469862) (.lf 14325550 19547617)) (.spT (.lf 12047461 16417009) (.lf 14311601 19519719))) (.lf 23413493 31903060)))) (.spC (.spC (.spT (.spC (.spT (.lf 12019463 16395658) (.lf 14311547 19498356)) (.spT (.lf 12007760 16370808) (.lf 14297611 19470486))) (.lf 23390606 31841722)) (.spT (.spC (.spT (.lf 11996048 16344812) (.lf 14283666 19441466)) (.spT (.lf 11990199 16318465) (.lf 14276702 19413609))) (.lf 23379185 31792733))) (.spC (.spT (.spC (.spT (.lf 11978495 16297247) (.lf 14262766 19389370)) (.spT (.lf 11972649 16270913) (.lf 14255805 19361527))) (.lf 23367764 31734604)) (.spT (.spC (.spT (.lf 11966809 16225619) (.lf 14248851 19342556)) (.spT (.lf 11960969 16199324) (.lf 14241897 19314739))) (.lf 23344966 31682699)))))) = true) :=
  ⟨c4_B9_sub_61, c4_B9_sub_62⟩
