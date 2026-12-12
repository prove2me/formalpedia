-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:27:27.16217+00:00
-- url     : https://prove2.me/submissions/e9de9004-d543-4d2b-8375-adb9c1efc28f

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_105_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39555016 44639671) (.lf 44706773 50489972)) (.spT (.lf 39535702 44511551) (.lf 44684944 50358995))) (.spC (.spT (.lf 39516388 44383558) (.lf 44663114 50228146)) (.spT (.lf 39477836 44258539) (.lf 44619541 50097424)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_105_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39458653 44218227) (.lf 44597860 49967170)) (.spT (.lf 39458653 44109346) (.lf 44597860 49858289))) (.spC (.spT (.lf 39420138 43984374) (.lf 44554329 49727705)) (.spT (.lf 39400890 43878403) (.lf 44532574 49618930)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_105_p2 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39313866 43748675) (.lf 44532520 49489195)) (.spT (.lf 39381623 43642859) (.lf 44510797 49380579))) (.spC (.spT (.lf 39362403 43536831) (.lf 44489074 49271751)) (.spT (.lf 39275511 43428215) (.lf 44489074 49163135)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_105_p3 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39237268 43303884) (.lf 44445755 49033219)) (.spT (.lf 39324076 43282182) (.lf 44445755 48924709))) (.spC (.spT (.lf 39218109 43176405) (.lf 44424053 48816178)) (.spT (.lf 39218109 43067948) (.lf 44424053 48707721)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_105_p4 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39199025 42963081) (.lf 44402435 48600109)) (.spT (.lf 39199025 42876358) (.lf 44402435 48513385))) (.spC (.spT (.lf 39199025 42767953) (.lf 44402435 48404981)) (.spT (.lf 39266566 42662301) (.lf 44380755 48296577)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_105_p5 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39266529 42662137) (.lf 44380712 48209726)) (.spT (.lf 39247346 42556443) (.lf 44359031 48101322))) (.spC (.spT (.lf 39266547 42467176) (.lf 44380733 48014768)) (.spT (.lf 39247374 42361533) (.lf 44359063 47906416)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_105_p6 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39247412 42275259) (.lf 44359105 47820147)) (.spT (.lf 39223235 42185913) (.lf 44380765 47733508))) (.spC (.spT (.lf 39223244 42099209) (.lf 44380776 47646806)) (.spT (.lf 39223244 42012528) (.lf 44380776 47560125)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_105_p7 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39223244 41969187) (.lf 44380776 47473444)) (.spT (.lf 39266585 41925847) (.lf 44380776 47386763))) (.spC (.spT (.lf 39266585 41839166) (.lf 44380776 47300081)) (.spT (.lf 39285758 41749818) (.lf 44402446 47213400)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_105 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39555016 44639671) (.lf 44706773 50489972)) (.spT (.lf 39535702 44511551) (.lf 44684944 50358995))) (.spC (.spT (.lf 39516388 44383558) (.lf 44663114 50228146)) (.spT (.lf 39477836 44258539) (.lf 44619541 50097424)))) (.spC (.spC (.spT (.lf 39458653 44218227) (.lf 44597860 49967170)) (.spT (.lf 39458653 44109346) (.lf 44597860 49858289))) (.spC (.spT (.lf 39420138 43984374) (.lf 44554329 49727705)) (.spT (.lf 39400890 43878403) (.lf 44532574 49618930))))) (.spC (.spC (.spC (.spT (.lf 39313866 43748675) (.lf 44532520 49489195)) (.spT (.lf 39381623 43642859) (.lf 44510797 49380579))) (.spC (.spT (.lf 39362403 43536831) (.lf 44489074 49271751)) (.spT (.lf 39275511 43428215) (.lf 44489074 49163135)))) (.spC (.spC (.spT (.lf 39237268 43303884) (.lf 44445755 49033219)) (.spT (.lf 39324076 43282182) (.lf 44445755 48924709))) (.spC (.spT (.lf 39218109 43176405) (.lf 44424053 48816178)) (.spT (.lf 39218109 43067948) (.lf 44424053 48707721)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39199025 42963081) (.lf 44402435 48600109)) (.spT (.lf 39199025 42876358) (.lf 44402435 48513385))) (.spC (.spT (.lf 39199025 42767953) (.lf 44402435 48404981)) (.spT (.lf 39266566 42662301) (.lf 44380755 48296577)))) (.spC (.spC (.spT (.lf 39266529 42662137) (.lf 44380712 48209726)) (.spT (.lf 39247346 42556443) (.lf 44359031 48101322))) (.spC (.spT (.lf 39266547 42467176) (.lf 44380733 48014768)) (.spT (.lf 39247374 42361533) (.lf 44359063 47906416))))) (.spC (.spC (.spC (.spT (.lf 39247412 42275259) (.lf 44359105 47820147)) (.spT (.lf 39223235 42185913) (.lf 44380765 47733508))) (.spC (.spT (.lf 39223244 42099209) (.lf 44380776 47646806)) (.spT (.lf 39223244 42012528) (.lf 44380776 47560125)))) (.spC (.spC (.spT (.lf 39223244 41969187) (.lf 44380776 47473444)) (.spT (.lf 39266585 41925847) (.lf 44380776 47386763))) (.spC (.spT (.lf 39266585 41839166) (.lf 44380776 47300081)) (.spT (.lf 39285758 41749818) (.lf 44402446 47213400))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B11_sub_105_p0 c4_B11_sub_105_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B11_sub_105_p2 c4_B11_sub_105_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B11_sub_105_p4 c4_B11_sub_105_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B11_sub_105_p6 c4_B11_sub_105_p7)))

private theorem c4_B11_sub_106_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39284776 41666499) (.lf 44401336 47129945)) (.spT (.lf 39284776 41579778) (.lf 44401336 47043223))) (.spC (.spT (.lf 39303958 41512090) (.lf 44423017 46978203)) (.spT (.lf 39303958 41425326) (.lf 44423017 46891440)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_106_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39323168 41422612) (.lf 44444729 46804591)) (.spT (.lf 39342369 41354880) (.lf 44466430 46739487))) (.spC (.spT (.lf 39342369 41289743) (.lf 44466430 46674350)) (.spT (.lf 39361589 41200222) (.lf 44488153 46587459)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_106_p2 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39380743 41132570) (.lf 44509802 46522429)) (.spT (.lf 39356484 41064738) (.lf 44531535 46457229))) (.spC (.spT (.lf 39399971 40999517) (.lf 44531535 46392008)) (.spT (.lf 39419219 40909865) (.lf 44553290 46304989)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_106_p3 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39438457 40928954) (.lf 44575034 46239651)) (.spT (.lf 39457714 40861065) (.lf 44596799 46174356))) (.spC (.spT (.lf 39477000 40814896) (.lf 44618596 46130783)) (.spT (.lf 39496285 40746908) (.lf 44640393 46065392)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_106_p4 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39534331 40676440) (.lf 44683393 46000047)) (.spT (.lf 39553634 40608386) (.lf 44705212 45934593))) (.spC (.spT (.lf 39529288 40540254) (.lf 44727062 45869064)) (.spT (.lf 39592299 40493951) (.lf 44748912 45825364)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_106_p5 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39611631 40425744) (.lf 44770762 45759761)) (.spT (.lf 39562805 40376790) (.lf 44814505 45716018))) (.spC (.spT (.lf 39669684 40396119) (.lf 44836376 45650382)) (.spT (.lf 39708443 40347179) (.lf 44880183 45606575)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_106_p6 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39727993 40278493) (.lf 44902280 45540478)) (.spT (.lf 39766809 40229480) (.lf 44946151 45496607))) (.spC (.spT (.lf 39805663 40180420) (.lf 44990065 45452693)) (.spT (.lf 39825109 40133887) (.lf 45012044 45408736)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_106_p7 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39863972 40084858) (.lf 45055969 45364854)) (.spT (.lf 39902921 40035677) (.lf 45099990 45320832))) (.spC (.spT (.lf 39897784 40030583) (.lf 45144012 45276811)) (.spT (.lf 39936765 39981350) (.lf 45188119 45232703)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_106 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39284776 41666499) (.lf 44401336 47129945)) (.spT (.lf 39284776 41579778) (.lf 44401336 47043223))) (.spC (.spT (.lf 39303958 41512090) (.lf 44423017 46978203)) (.spT (.lf 39303958 41425326) (.lf 44423017 46891440)))) (.spC (.spC (.spT (.lf 39323168 41422612) (.lf 44444729 46804591)) (.spT (.lf 39342369 41354880) (.lf 44466430 46739487))) (.spC (.spT (.lf 39342369 41289743) (.lf 44466430 46674350)) (.spT (.lf 39361589 41200222) (.lf 44488153 46587459))))) (.spC (.spC (.spC (.spT (.lf 39380743 41132570) (.lf 44509802 46522429)) (.spT (.lf 39356484 41064738) (.lf 44531535 46457229))) (.spC (.spT (.lf 39399971 40999517) (.lf 44531535 46392008)) (.spT (.lf 39419219 40909865) (.lf 44553290 46304989)))) (.spC (.spC (.spT (.lf 39438457 40928954) (.lf 44575034 46239651)) (.spT (.lf 39457714 40861065) (.lf 44596799 46174356))) (.spC (.spT (.lf 39477000 40814896) (.lf 44618596 46130783)) (.spT (.lf 39496285 40746908) (.lf 44640393 46065392)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39534331 40676440) (.lf 44683393 46000047)) (.spT (.lf 39553634 40608386) (.lf 44705212 45934593))) (.spC (.spT (.lf 39529288 40540254) (.lf 44727062 45869064)) (.spT (.lf 39592299 40493951) (.lf 44748912 45825364)))) (.spC (.spC (.spT (.lf 39611631 40425744) (.lf 44770762 45759761)) (.spT (.lf 39562805 40376790) (.lf 44814505 45716018))) (.spC (.spT (.lf 39669684 40396119) (.lf 44836376 45650382)) (.spT (.lf 39708443 40347179) (.lf 44880183 45606575))))) (.spC (.spC (.spC (.spT (.lf 39727993 40278493) (.lf 44902280 45540478)) (.spT (.lf 39766809 40229480) (.lf 44946151 45496607))) (.spC (.spT (.lf 39805663 40180420) (.lf 44990065 45452693)) (.spT (.lf 39825109 40133887) (.lf 45012044 45408736)))) (.spC (.spC (.spT (.lf 39863972 40084858) (.lf 45055969 45364854)) (.spT (.lf 39902921 40035677) (.lf 45099990 45320832))) (.spC (.spT (.lf 39897784 40030583) (.lf 45144012 45276811)) (.spT (.lf 39936765 39981350) (.lf 45188119 45232703))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B11_sub_106_p0 c4_B11_sub_106_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B11_sub_106_p2 c4_B11_sub_106_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B11_sub_106_p4 c4_B11_sub_106_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B11_sub_106_p6 c4_B11_sub_106_p7)))

private theorem c4_B11_sub_107_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65417342 73855746) (.lf 75777555 85547986)) (.spT (.lf 65289698 73398019) (.lf 75629696 85067445))) (.spC (.spT (.lf 65226125 73004068) (.lf 75556055 84662131)) (.spT (.lf 65162428 72720168) (.lf 75482270 84219420)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_107_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65098917 72363959) (.lf 75408700 83852004)) (.spT (.lf 65098917 71922112) (.lf 75408700 83410156))) (.spC (.spT (.lf 65035406 71565688) (.lf 75335131 83042524)) (.spT (.lf 64971895 71503039) (.lf 75261561 82674677)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_107_p2 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64972018 71173783) (.lf 75261705 82345442)) (.spT (.lf 64940294 70811749) (.lf 75224956 81977953))) (.spC (.spT (.lf 64940263 70480871) (.lf 75224920 81647070)) (.spT (.lf 64908569 70119190) (.lf 75188207 81279940)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_107_p3 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64908616 69825908) (.lf 75188261 80986666)) (.spT (.lf 64908616 69532204) (.lf 75188261 80692962))) (.spC (.spT (.lf 64940325 69526680) (.lf 75224992 80399042)) (.spT (.lf 64940325 69232832) (.lf 75224992 80105195)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_107_p4 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64970410 68939417) (.lf 75259842 79816816)) (.spT (.lf 65033858 68671559) (.lf 75333338 79559581))) (.spC (.spT (.lf 65033905 68413974) (.lf 75333392 79302004)) (.spT (.lf 65065675 68151042) (.lf 75370194 79044391)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_107_p5 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65129123 67919788) (.lf 75443690 78823759)) (.spT (.lf 65192756 67946134) (.lf 75517401 78565769))) (.spC (.spT (.lf 65224573 67756493) (.lf 75554257 78381310)) (.spT (.lf 65352090 67514154) (.lf 75701968 78159743)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_107_p6 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65383131 67287520) (.lf 75737926 77938166)) (.spT (.lf 65479001 67049798) (.lf 75848979 77716060))) (.spC (.spT (.lf 65542977 67002359) (.lf 75923086 77530756)) (.spT (.lf 65639034 66801479) (.lf 76034356 77345306)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_107_p7 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65735515 66599641) (.lf 76146117 77158966)) (.spT (.lf 65864030 66430129) (.lf 76294985 77010097))) (.spC (.spT (.lf 65992545 66335269) (.lf 76443853 76861229)) (.spT (.lf 66121563 66240038) (.lf 76593303 76711779)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_107 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 65417342 73855746) (.lf 75777555 85547986)) (.spT (.lf 65289698 73398019) (.lf 75629696 85067445))) (.spC (.spT (.lf 65226125 73004068) (.lf 75556055 84662131)) (.spT (.lf 65162428 72720168) (.lf 75482270 84219420)))) (.spC (.spC (.spT (.lf 65098917 72363959) (.lf 75408700 83852004)) (.spT (.lf 65098917 71922112) (.lf 75408700 83410156))) (.spC (.spT (.lf 65035406 71565688) (.lf 75335131 83042524)) (.spT (.lf 64971895 71503039) (.lf 75261561 82674677))))) (.spC (.spC (.spC (.spT (.lf 64972018 71173783) (.lf 75261705 82345442)) (.spT (.lf 64940294 70811749) (.lf 75224956 81977953))) (.spC (.spT (.lf 64940263 70480871) (.lf 75224920 81647070)) (.spT (.lf 64908569 70119190) (.lf 75188207 81279940)))) (.spC (.spC (.spT (.lf 64908616 69825908) (.lf 75188261 80986666)) (.spT (.lf 64908616 69532204) (.lf 75188261 80692962))) (.spC (.spT (.lf 64940325 69526680) (.lf 75224992 80399042)) (.spT (.lf 64940325 69232832) (.lf 75224992 80105195)))))) (.spC (.spC (.spC (.spC (.spT (.lf 64970410 68939417) (.lf 75259842 79816816)) (.spT (.lf 65033858 68671559) (.lf 75333338 79559581))) (.spC (.spT (.lf 65033905 68413974) (.lf 75333392 79302004)) (.spT (.lf 65065675 68151042) (.lf 75370194 79044391)))) (.spC (.spC (.spT (.lf 65129123 67919788) (.lf 75443690 78823759)) (.spT (.lf 65192756 67946134) (.lf 75517401 78565769))) (.spC (.spT (.lf 65224573 67756493) (.lf 75554257 78381310)) (.spT (.lf 65352090 67514154) (.lf 75701968 78159743))))) (.spC (.spC (.spC (.spT (.lf 65383131 67287520) (.lf 75737926 77938166)) (.spT (.lf 65479001 67049798) (.lf 75848979 77716060))) (.spC (.spT (.lf 65542977 67002359) (.lf 75923086 77530756)) (.spT (.lf 65639034 66801479) (.lf 76034356 77345306)))) (.spC (.spC (.spT (.lf 65735515 66599641) (.lf 76146117 77158966)) (.spT (.lf 65864030 66430129) (.lf 76294985 77010097))) (.spC (.spT (.lf 65992545 66335269) (.lf 76443853 76861229)) (.spT (.lf 66121563 66240038) (.lf 76593303 76711779))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B11_sub_107_p0 c4_B11_sub_107_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B11_sub_107_p2 c4_B11_sub_107_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B11_sub_107_p4 c4_B11_sub_107_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B11_sub_107_p6 c4_B11_sub_107_p7)))

private theorem c4_B11_sub_108_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 117192325 131415511) (.lf 137620345 155069008)) (.spT (.lf 116735435 130969100) (.lf 137083813 153459414))) (.spC (.spT (.lf 116736324 129100463) (.lf 137084857 152126435)) (.spT (.lf 116508768 128210071) (.lf 136817635 150656715)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_108_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 116394767 126959794) (.lf 136683763 149384473)) (.spT (.lf 116394767 126225652) (.lf 136683763 148116411))) (.spC (.spT (.lf 116337934 125103973) (.lf 136617023 146984043)) (.spT (.lf 116394767 123958702) (.lf 136683763 145849461)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_108_p2 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 116506107 123017313) (.lf 136814511 144929012)) (.spT (.lf 116619883 122328136) (.lf 157276356 165391900))) (.spC (.spT (.lf 116733658 121637651) (.lf 157697534 164475691)) (.spT (.lf 116807797 121038516) (.lf 157891919 163465256)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_108_p3 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 117034494 120193729) (.lf 158198350 162702810)) (.spT (.lf 117378039 119727244) (.lf 158662729 161821438))) (.spC (.spT (.lf 117721585 119058712) (.lf 159397732 161005484)) (.spT (.lf 118067147 118658071) (.lf 159865632 160456556)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_108 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 117192325 131415511) (.lf 137620345 155069008)) (.spT (.lf 116735435 130969100) (.lf 137083813 153459414))) (.spC (.spT (.lf 116736324 129100463) (.lf 137084857 152126435)) (.spT (.lf 116508768 128210071) (.lf 136817635 150656715)))) (.spC (.spC (.spT (.lf 116394767 126959794) (.lf 136683763 149384473)) (.spT (.lf 116394767 126225652) (.lf 136683763 148116411))) (.spC (.spT (.lf 116337934 125103973) (.lf 136617023 146984043)) (.spT (.lf 116394767 123958702) (.lf 136683763 145849461))))) (.spC (.spC (.spC (.spT (.lf 116506107 123017313) (.lf 136814511 144929012)) (.spT (.lf 116619883 122328136) (.lf 157276356 165391900))) (.spC (.spT (.lf 116733658 121637651) (.lf 157697534 164475691)) (.spT (.lf 116807797 121038516) (.lf 157891919 163465256)))) (.spC (.spC (.spT (.lf 117034494 120193729) (.lf 158198350 162702810)) (.spT (.lf 117378039 119727244) (.lf 158662729 161821438))) (.spC (.spT (.lf 117721585 119058712) (.lf 159397732 161005484)) (.spT (.lf 118067147 118658071) (.lf 159865632 160456556)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B11_sub_108_p0 c4_B11_sub_108_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B11_sub_108_p2 c4_B11_sub_108_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39555016 44639671) (.lf 44706773 50489972)) (.spT (.lf 39535702 44511551) (.lf 44684944 50358995))) (.spC (.spT (.lf 39516388 44383558) (.lf 44663114 50228146)) (.spT (.lf 39477836 44258539) (.lf 44619541 50097424)))) (.spC (.spC (.spT (.lf 39458653 44218227) (.lf 44597860 49967170)) (.spT (.lf 39458653 44109346) (.lf 44597860 49858289))) (.spC (.spT (.lf 39420138 43984374) (.lf 44554329 49727705)) (.spT (.lf 39400890 43878403) (.lf 44532574 49618930))))) (.spC (.spC (.spC (.spT (.lf 39313866 43748675) (.lf 44532520 49489195)) (.spT (.lf 39381623 43642859) (.lf 44510797 49380579))) (.spC (.spT (.lf 39362403 43536831) (.lf 44489074 49271751)) (.spT (.lf 39275511 43428215) (.lf 44489074 49163135)))) (.spC (.spC (.spT (.lf 39237268 43303884) (.lf 44445755 49033219)) (.spT (.lf 39324076 43282182) (.lf 44445755 48924709))) (.spC (.spT (.lf 39218109 43176405) (.lf 44424053 48816178)) (.spT (.lf 39218109 43067948) (.lf 44424053 48707721)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39199025 42963081) (.lf 44402435 48600109)) (.spT (.lf 39199025 42876358) (.lf 44402435 48513385))) (.spC (.spT (.lf 39199025 42767953) (.lf 44402435 48404981)) (.spT (.lf 39266566 42662301) (.lf 44380755 48296577)))) (.spC (.spC (.spT (.lf 39266529 42662137) (.lf 44380712 48209726)) (.spT (.lf 39247346 42556443) (.lf 44359031 48101322))) (.spC (.spT (.lf 39266547 42467176) (.lf 44380733 48014768)) (.spT (.lf 39247374 42361533) (.lf 44359063 47906416))))) (.spC (.spC (.spC (.spT (.lf 39247412 42275259) (.lf 44359105 47820147)) (.spT (.lf 39223235 42185913) (.lf 44380765 47733508))) (.spC (.spT (.lf 39223244 42099209) (.lf 44380776 47646806)) (.spT (.lf 39223244 42012528) (.lf 44380776 47560125)))) (.spC (.spC (.spT (.lf 39223244 41969187) (.lf 44380776 47473444)) (.spT (.lf 39266585 41925847) (.lf 44380776 47386763))) (.spC (.spT (.lf 39266585 41839166) (.lf 44380776 47300081)) (.spT (.lf 39285758 41749818) (.lf 44402446 47213400))))))) = true) ∧
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39284776 41666499) (.lf 44401336 47129945)) (.spT (.lf 39284776 41579778) (.lf 44401336 47043223))) (.spC (.spT (.lf 39303958 41512090) (.lf 44423017 46978203)) (.spT (.lf 39303958 41425326) (.lf 44423017 46891440)))) (.spC (.spC (.spT (.lf 39323168 41422612) (.lf 44444729 46804591)) (.spT (.lf 39342369 41354880) (.lf 44466430 46739487))) (.spC (.spT (.lf 39342369 41289743) (.lf 44466430 46674350)) (.spT (.lf 39361589 41200222) (.lf 44488153 46587459))))) (.spC (.spC (.spC (.spT (.lf 39380743 41132570) (.lf 44509802 46522429)) (.spT (.lf 39356484 41064738) (.lf 44531535 46457229))) (.spC (.spT (.lf 39399971 40999517) (.lf 44531535 46392008)) (.spT (.lf 39419219 40909865) (.lf 44553290 46304989)))) (.spC (.spC (.spT (.lf 39438457 40928954) (.lf 44575034 46239651)) (.spT (.lf 39457714 40861065) (.lf 44596799 46174356))) (.spC (.spT (.lf 39477000 40814896) (.lf 44618596 46130783)) (.spT (.lf 39496285 40746908) (.lf 44640393 46065392)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39534331 40676440) (.lf 44683393 46000047)) (.spT (.lf 39553634 40608386) (.lf 44705212 45934593))) (.spC (.spT (.lf 39529288 40540254) (.lf 44727062 45869064)) (.spT (.lf 39592299 40493951) (.lf 44748912 45825364)))) (.spC (.spC (.spT (.lf 39611631 40425744) (.lf 44770762 45759761)) (.spT (.lf 39562805 40376790) (.lf 44814505 45716018))) (.spC (.spT (.lf 39669684 40396119) (.lf 44836376 45650382)) (.spT (.lf 39708443 40347179) (.lf 44880183 45606575))))) (.spC (.spC (.spC (.spT (.lf 39727993 40278493) (.lf 44902280 45540478)) (.spT (.lf 39766809 40229480) (.lf 44946151 45496607))) (.spC (.spT (.lf 39805663 40180420) (.lf 44990065 45452693)) (.spT (.lf 39825109 40133887) (.lf 45012044 45408736)))) (.spC (.spC (.spT (.lf 39863972 40084858) (.lf 45055969 45364854)) (.spT (.lf 39902921 40035677) (.lf 45099990 45320832))) (.spC (.spT (.lf 39897784 40030583) (.lf 45144012 45276811)) (.spT (.lf 39936765 39981350) (.lf 45188119 45232703))))))) = true) ∧
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 65417342 73855746) (.lf 75777555 85547986)) (.spT (.lf 65289698 73398019) (.lf 75629696 85067445))) (.spC (.spT (.lf 65226125 73004068) (.lf 75556055 84662131)) (.spT (.lf 65162428 72720168) (.lf 75482270 84219420)))) (.spC (.spC (.spT (.lf 65098917 72363959) (.lf 75408700 83852004)) (.spT (.lf 65098917 71922112) (.lf 75408700 83410156))) (.spC (.spT (.lf 65035406 71565688) (.lf 75335131 83042524)) (.spT (.lf 64971895 71503039) (.lf 75261561 82674677))))) (.spC (.spC (.spC (.spT (.lf 64972018 71173783) (.lf 75261705 82345442)) (.spT (.lf 64940294 70811749) (.lf 75224956 81977953))) (.spC (.spT (.lf 64940263 70480871) (.lf 75224920 81647070)) (.spT (.lf 64908569 70119190) (.lf 75188207 81279940)))) (.spC (.spC (.spT (.lf 64908616 69825908) (.lf 75188261 80986666)) (.spT (.lf 64908616 69532204) (.lf 75188261 80692962))) (.spC (.spT (.lf 64940325 69526680) (.lf 75224992 80399042)) (.spT (.lf 64940325 69232832) (.lf 75224992 80105195)))))) (.spC (.spC (.spC (.spC (.spT (.lf 64970410 68939417) (.lf 75259842 79816816)) (.spT (.lf 65033858 68671559) (.lf 75333338 79559581))) (.spC (.spT (.lf 65033905 68413974) (.lf 75333392 79302004)) (.spT (.lf 65065675 68151042) (.lf 75370194 79044391)))) (.spC (.spC (.spT (.lf 65129123 67919788) (.lf 75443690 78823759)) (.spT (.lf 65192756 67946134) (.lf 75517401 78565769))) (.spC (.spT (.lf 65224573 67756493) (.lf 75554257 78381310)) (.spT (.lf 65352090 67514154) (.lf 75701968 78159743))))) (.spC (.spC (.spC (.spT (.lf 65383131 67287520) (.lf 75737926 77938166)) (.spT (.lf 65479001 67049798) (.lf 75848979 77716060))) (.spC (.spT (.lf 65542977 67002359) (.lf 75923086 77530756)) (.spT (.lf 65639034 66801479) (.lf 76034356 77345306)))) (.spC (.spC (.spT (.lf 65735515 66599641) (.lf 76146117 77158966)) (.spT (.lf 65864030 66430129) (.lf 76294985 77010097))) (.spC (.spT (.lf 65992545 66335269) (.lf 76443853 76861229)) (.spT (.lf 66121563 66240038) (.lf 76593303 76711779))))))) = true) ∧
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 117192325 131415511) (.lf 137620345 155069008)) (.spT (.lf 116735435 130969100) (.lf 137083813 153459414))) (.spC (.spT (.lf 116736324 129100463) (.lf 137084857 152126435)) (.spT (.lf 116508768 128210071) (.lf 136817635 150656715)))) (.spC (.spC (.spT (.lf 116394767 126959794) (.lf 136683763 149384473)) (.spT (.lf 116394767 126225652) (.lf 136683763 148116411))) (.spC (.spT (.lf 116337934 125103973) (.lf 136617023 146984043)) (.spT (.lf 116394767 123958702) (.lf 136683763 145849461))))) (.spC (.spC (.spC (.spT (.lf 116506107 123017313) (.lf 136814511 144929012)) (.spT (.lf 116619883 122328136) (.lf 157276356 165391900))) (.spC (.spT (.lf 116733658 121637651) (.lf 157697534 164475691)) (.spT (.lf 116807797 121038516) (.lf 157891919 163465256)))) (.spC (.spC (.spT (.lf 117034494 120193729) (.lf 158198350 162702810)) (.spT (.lf 117378039 119727244) (.lf 158662729 161821438))) (.spC (.spT (.lf 117721585 119058712) (.lf 159397732 161005484)) (.spT (.lf 118067147 118658071) (.lf 159865632 160456556)))))) = true) :=
  ⟨c4_B11_sub_105, c4_B11_sub_106, c4_B11_sub_107, c4_B11_sub_108⟩
