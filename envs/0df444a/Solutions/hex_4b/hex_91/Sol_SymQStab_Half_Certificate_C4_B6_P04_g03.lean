-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:28:40.773798+00:00
-- url     : https://prove2.me/submissions/8f8072a4-11af-4a15-bb79-0f8131279ee1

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_110_p0 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45697584 45697584) (.lf 47379547 49301051)) (.spT (.lf 45663114 45663114) (.lf 47379547 49231681))) (.spC (.spT (.lf 45629813 45629813) (.lf 47356424 49162311)) (.spT (.lf 45597675 45597675) (.lf 47356424 49092942)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_110_p1 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45566696 45566696) (.lf 47356401 49023391)) (.spT (.lf 45536870 45536870) (.lf 47356401 48954021))) (.spC (.spT (.lf 45508192 45508192) (.lf 47356401 48907843)) (.spT (.lf 45480656 45480656) (.lf 47356401 48838473)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_110_p2 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45454258 45454258) (.lf 47356424 48768979)) (.spT (.lf 45428993 45428993) (.lf 47356424 48722732))) (.spC (.spT (.lf 45404858 45404858) (.lf 47379547 48676508)) (.spT (.lf 45381848 45381848) (.lf 47379547 48607105)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_110_p3 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45359958 45359958) (.lf 47379547 48560824)) (.spT (.lf 45339186 45339186) (.lf 47379547 48491421))) (.spC (.spT (.lf 45319528 45319528) (.lf 47402693 48445107)) (.spT (.lf 45300980 45300980) (.lf 47402693 48398815)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_110_p4 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45283539 45283539) (.lf 47425376 48353403)) (.spT (.lf 45267203 45267203) (.lf 47425376 48307089))) (.spC (.spT (.lf 45251968 45251968) (.lf 47448533 48260786)) (.spT (.lf 45237832 45237832) (.lf 47471701 48214450)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_110_p5 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45224792 45224792) (.lf 47471690 48168102)) (.spT (.lf 45212847 45212847) (.lf 47494870 48121743))) (.spC (.spT (.lf 45201994 45201994) (.lf 47518094 48075316)) (.spT (.lf 45192231 45192231) (.lf 47541297 48052114)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_110_p6 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45183558 45183558) (.lf 47564590 48005528)) (.spT (.lf 45175972 45175972) (.lf 47564590 47959078))) (.spC (.spT (.lf 45169472 45169472) (.lf 47611039 47935876)) (.spT (.lf 45164057 45164057) (.lf 47611039 47889380)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_110_p7 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45159726 45159726) (.lf 47657489 47866224)) (.spT (.lf 45156478 45156478) (.lf 47680760 47819683))) (.spC (.spT (.lf 45154313 45154313) (.lf 47704064 47796379)) (.spT (.lf 45153231 45153231) (.lf 47727368 47749770)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_110 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45697584 45697584) (.lf 47379547 49301051)) (.spT (.lf 45663114 45663114) (.lf 47379547 49231681))) (.spC (.spT (.lf 45629813 45629813) (.lf 47356424 49162311)) (.spT (.lf 45597675 45597675) (.lf 47356424 49092942)))) (.spC (.spC (.spT (.lf 45566696 45566696) (.lf 47356401 49023391)) (.spT (.lf 45536870 45536870) (.lf 47356401 48954021))) (.spC (.spT (.lf 45508192 45508192) (.lf 47356401 48907843)) (.spT (.lf 45480656 45480656) (.lf 47356401 48838473))))) (.spC (.spC (.spC (.spT (.lf 45454258 45454258) (.lf 47356424 48768979)) (.spT (.lf 45428993 45428993) (.lf 47356424 48722732))) (.spC (.spT (.lf 45404858 45404858) (.lf 47379547 48676508)) (.spT (.lf 45381848 45381848) (.lf 47379547 48607105)))) (.spC (.spC (.spT (.lf 45359958 45359958) (.lf 47379547 48560824)) (.spT (.lf 45339186 45339186) (.lf 47379547 48491421))) (.spC (.spT (.lf 45319528 45319528) (.lf 47402693 48445107)) (.spT (.lf 45300980 45300980) (.lf 47402693 48398815)))))) (.spC (.spC (.spC (.spC (.spT (.lf 45283539 45283539) (.lf 47425376 48353403)) (.spT (.lf 45267203 45267203) (.lf 47425376 48307089))) (.spC (.spT (.lf 45251968 45251968) (.lf 47448533 48260786)) (.spT (.lf 45237832 45237832) (.lf 47471701 48214450)))) (.spC (.spC (.spT (.lf 45224792 45224792) (.lf 47471690 48168102)) (.spT (.lf 45212847 45212847) (.lf 47494870 48121743))) (.spC (.spT (.lf 45201994 45201994) (.lf 47518094 48075316)) (.spT (.lf 45192231 45192231) (.lf 47541297 48052114))))) (.spC (.spC (.spC (.spT (.lf 45183558 45183558) (.lf 47564590 48005528)) (.spT (.lf 45175972 45175972) (.lf 47564590 47959078))) (.spC (.spT (.lf 45169472 45169472) (.lf 47611039 47935876)) (.spT (.lf 45164057 45164057) (.lf 47611039 47889380)))) (.spC (.spC (.spT (.lf 45159726 45159726) (.lf 47657489 47866224)) (.spT (.lf 45156478 45156478) (.lf 47680760 47819683))) (.spC (.spT (.lf 45154313 45154313) (.lf 47704064 47796379)) (.spT (.lf 45153231 45153231) (.lf 47727368 47749770))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B6_sub_110_p0 c4_B6_sub_110_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B6_sub_110_p2 c4_B6_sub_110_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B6_sub_110_p4 c4_B6_sub_110_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B6_sub_110_p6 c4_B6_sub_110_p7)))

private theorem c4_B6_sub_111_p0 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70493391 76463848) (.lf 81657502 88584884)) (.spT (.lf 70355842 76009504) (.lf 81498170 88106889))) (.spC (.spT (.lf 70218562 75675311) (.lf 81339149 87749091)) (.spT (.lf 70150057 75329992) (.lf 81259794 87391992)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_111_p1 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70013644 74998356) (.lf 81101778 87036901)) (.spT (.lf 69945339 74970539) (.lf 81022655 86680844))) (.spC (.spT (.lf 69808727 74637431) (.lf 80864407 86324865)) (.spT (.lf 69740620 74333265) (.lf 80785515 86009296)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_111_p2 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69672711 74029055) (.lf 80706851 85693718)) (.spT (.lf 69604738 73725482) (.lf 80628113 85378764))) (.spC (.spT (.lf 69536831 73461689) (.lf 80549451 85103602)) (.spT (.lf 69502877 73192058) (.lf 80510120 84828287)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_111_p3 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69435037 72889077) (.lf 80431536 84513947)) (.spT (.lf 69401149 72659226) (.lf 80392282 84278423))) (.spC (.spT (.lf 69367229 72390012) (.lf 80352989 84003530)) (.spT (.lf 69333375 72160385) (.lf 80313773 83768235)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_111_p4 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69334876 72247791) (.lf 80315512 83542159)) (.spT (.lf 69301037 72018118) (.lf 80276315 83306975))) (.spC (.spT (.lf 69301037 71782934) (.lf 80276315 83071790)) (.spT (.lf 69301037 71586947) (.lf 80276315 82875803)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_111_p5 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69301037 71390710) (.lf 80276315 82679567)) (.spT (.lf 69334892 71189113) (.lf 80315531 82483484))) (.spC (.spT (.lf 69334876 70993071) (.lf 80315512 82287440)) (.spT (.lf 69368747 70948318) (.lf 80354748 82091261)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_111_p6 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69402470 70784940) (.lf 80393811 81933300)) (.spT (.lf 69470246 70617034) (.lf 80472321 81776281))) (.spC (.spT (.lf 69627418 70459861) (.lf 80472321 81619109)) (.spT (.lf 69572108 70325504) (.lf 80590316 81501114)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_111_p7 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69606063 70162569) (.lf 80629647 81343634)) (.spT (.lf 69674104 70191048) (.lf 80708464 81225408))) (.spC (.spT (.lf 69742145 70061893) (.lf 80787281 81107029)) (.spT (.lf 69844406 69927241) (.lf 80905738 80988573)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_111 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 70493391 76463848) (.lf 81657502 88584884)) (.spT (.lf 70355842 76009504) (.lf 81498170 88106889))) (.spC (.spT (.lf 70218562 75675311) (.lf 81339149 87749091)) (.spT (.lf 70150057 75329992) (.lf 81259794 87391992)))) (.spC (.spC (.spT (.lf 70013644 74998356) (.lf 81101778 87036901)) (.spT (.lf 69945339 74970539) (.lf 81022655 86680844))) (.spC (.spT (.lf 69808727 74637431) (.lf 80864407 86324865)) (.spT (.lf 69740620 74333265) (.lf 80785515 86009296))))) (.spC (.spC (.spC (.spT (.lf 69672711 74029055) (.lf 80706851 85693718)) (.spT (.lf 69604738 73725482) (.lf 80628113 85378764))) (.spC (.spT (.lf 69536831 73461689) (.lf 80549451 85103602)) (.spT (.lf 69502877 73192058) (.lf 80510120 84828287)))) (.spC (.spC (.spT (.lf 69435037 72889077) (.lf 80431536 84513947)) (.spT (.lf 69401149 72659226) (.lf 80392282 84278423))) (.spC (.spT (.lf 69367229 72390012) (.lf 80352989 84003530)) (.spT (.lf 69333375 72160385) (.lf 80313773 83768235)))))) (.spC (.spC (.spC (.spC (.spT (.lf 69334876 72247791) (.lf 80315512 83542159)) (.spT (.lf 69301037 72018118) (.lf 80276315 83306975))) (.spC (.spT (.lf 69301037 71782934) (.lf 80276315 83071790)) (.spT (.lf 69301037 71586947) (.lf 80276315 82875803)))) (.spC (.spC (.spT (.lf 69301037 71390710) (.lf 80276315 82679567)) (.spT (.lf 69334892 71189113) (.lf 80315531 82483484))) (.spC (.spT (.lf 69334876 70993071) (.lf 80315512 82287440)) (.spT (.lf 69368747 70948318) (.lf 80354748 82091261))))) (.spC (.spC (.spC (.spT (.lf 69402470 70784940) (.lf 80393811 81933300)) (.spT (.lf 69470246 70617034) (.lf 80472321 81776281))) (.spC (.spT (.lf 69627418 70459861) (.lf 80472321 81619109)) (.spT (.lf 69572108 70325504) (.lf 80590316 81501114)))) (.spC (.spC (.spT (.lf 69606063 70162569) (.lf 80629647 81343634)) (.spT (.lf 69674104 70191048) (.lf 80708464 81225408))) (.spC (.spT (.lf 69742145 70061893) (.lf 80787281 81107029)) (.spT (.lf 69844406 69927241) (.lf 80905738 80988573))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B6_sub_111_p0 c4_B6_sub_111_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B6_sub_111_p2 c4_B6_sub_111_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B6_sub_111_p4 c4_B6_sub_111_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B6_sub_111_p6 c4_B6_sub_111_p7)))

private theorem c4_B6_sub_112_p0 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 126261938 136554789) (.lf 148270899 160880484)) (.spT (.lf 125769689 135204491) (.lf 147692845 159435348))) (.spC (.spT (.lf 124827415 134412057) (.lf 147261835 157996961)) (.spT (.lf 125035624 133331726) (.lf 146830825 156847600)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_112_p1 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 124791886 132087598) (.lf 146544600 155557631)) (.spT (.lf 124384079 131108748) (.lf 146401491 154555861))) (.spC (.spT (.lf 124141615 130368953) (.lf 146116107 153484978)) (.spT (.lf 124305487 129749137) (.lf 145973416 152557483)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_112_p2 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 123962539 128920756) (.lf 145905333 151718464)) (.spT (.lf 123962539 128350813) (.lf 145905333 150863550))) (.spC (.spT (.lf 124247451 127851671) (.lf 145905264 150079426)) (.spT (.lf 124083655 126974194) (.lf 146047889 149508927)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_112_p3 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 124204654 126594155) (.lf 146190305 148865334)) (.spT (.lf 124386683 125990181) (.lf 146404555 148293999))) (.spC (.spT (.lf 124629863 125517236) (.lf 146690782 147864660)) (.spT (.lf 124873519 125330433) (.lf 146977567 147434482)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_112 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 126261938 136554789) (.lf 148270899 160880484)) (.spT (.lf 125769689 135204491) (.lf 147692845 159435348))) (.spC (.spT (.lf 124827415 134412057) (.lf 147261835 157996961)) (.spT (.lf 125035624 133331726) (.lf 146830825 156847600)))) (.spC (.spC (.spT (.lf 124791886 132087598) (.lf 146544600 155557631)) (.spT (.lf 124384079 131108748) (.lf 146401491 154555861))) (.spC (.spT (.lf 124141615 130368953) (.lf 146116107 153484978)) (.spT (.lf 124305487 129749137) (.lf 145973416 152557483))))) (.spC (.spC (.spC (.spT (.lf 123962539 128920756) (.lf 145905333 151718464)) (.spT (.lf 123962539 128350813) (.lf 145905333 150863550))) (.spC (.spT (.lf 124247451 127851671) (.lf 145905264 150079426)) (.spT (.lf 124083655 126974194) (.lf 146047889 149508927)))) (.spC (.spC (.spT (.lf 124204654 126594155) (.lf 146190305 148865334)) (.spT (.lf 124386683 125990181) (.lf 146404555 148293999))) (.spC (.spT (.lf 124629863 125517236) (.lf 146690782 147864660)) (.spT (.lf 124873519 125330433) (.lf 146977567 147434482)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B6_sub_112_p0 c4_B6_sub_112_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B6_sub_112_p2 c4_B6_sub_112_p3))

private theorem c4_B6_sub_113_p0 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 236104840 256217970) (.lf 279827958 303220322)) (.spT (.lf 234724110 251583575) (.lf 278191537 298311060))) (.spC (.spT (.lf 233813677 248519247) (.lf 277112506 293983018)) (.spT (.lf 233357455 244823006) (.lf 276571799 290198067)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_113_p1 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 233018838 241948082) (.lf 276170475 286717905)) (.spT (.lf 233360341 239724360) (.lf 276575219 284019610))) (.spC (.spT (.lf 233816570 237205072) (.lf 277115934 281586920)) (.spT (.lf 234730808 235678695) (.lf 278199477 279690722)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_113 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 236104840 256217970) (.lf 279827958 303220322)) (.spT (.lf 234724110 251583575) (.lf 278191537 298311060))) (.spC (.spT (.lf 233813677 248519247) (.lf 277112506 293983018)) (.spT (.lf 233357455 244823006) (.lf 276571799 290198067)))) (.spC (.spC (.spT (.lf 233018838 241948082) (.lf 276170475 286717905)) (.spT (.lf 233360341 239724360) (.lf 276575219 284019610))) (.spC (.spT (.lf 233816570 237205072) (.lf 277115934 281586920)) (.spT (.lf 234730808 235678695) (.lf 278199477 279690722))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B6_sub_113_p0 c4_B6_sub_113_p1)

private theorem c4_B6_sub_114_p0 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 450788862 487824325) (.lf 450788862 484742761)) (.lf 620620945 674429947)) (.spT (.spC (.lf 447719288 474879086) (.lf 447719288 470944053)) (.lf 616394927 651884386))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_114_p1 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 449366296 463566180) (.lf 448488627 460933174)) (.lf 616838457 638319739)) (.spT (.lf 449911841 455765699) (.lf 620459818 627359983))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_114 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 450788862 487824325) (.lf 450788862 484742761)) (.lf 620620945 674429947)) (.spT (.spC (.lf 447719288 474879086) (.lf 447719288 470944053)) (.lf 616394927 651884386))) (.spC (.spT (.spC (.lf 449366296 463566180) (.lf 448488627 460933174)) (.lf 616838457 638319739)) (.spT (.lf 449911841 455765699) (.lf 620459818 627359983)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B6_sub_114_p0 c4_B6_sub_114_p1)

private theorem c4_B6_sub_115_p0 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 786904284 856422906) (.lf 868308175 946306370)) (.spT (.lf 782311457 830758178) (.lf 863240229 917588006))) (.lf 1177265213 1273783311)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_115_p1 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 783069468 811539570) (.lf 864076654 895922056)) (.spT (.lf 786904284 795896164) (.lf 868308175 878995970))) (.lf 1183572186 1214132459)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_115 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 786904284 856422906) (.lf 868308175 946306370)) (.spT (.lf 782311457 830758178) (.lf 863240229 917588006))) (.lf 1177265213 1273783311)) (.spT (.spC (.spT (.lf 783069468 811539570) (.lf 864076654 895922056)) (.spT (.lf 786904284 795896164) (.lf 868308175 878995970))) (.lf 1183572186 1214132459))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B6_sub_115_p0 c4_B6_sub_115_p1)

theorem c4_B6_sub_116 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1476930025 1608049071) (.lf 1762174021 1918648089)) (.spT (.lf 1484134561 1526591425) (.lf 1770769992 1822781370))) (.spC (.spT (.lf 2024191315 2216281727) (.lf 2267261907 2492879298)) (.spT (.lf 2040869011 2102922272) (.lf 2292527251 2362969120)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45697584 45697584) (.lf 47379547 49301051)) (.spT (.lf 45663114 45663114) (.lf 47379547 49231681))) (.spC (.spT (.lf 45629813 45629813) (.lf 47356424 49162311)) (.spT (.lf 45597675 45597675) (.lf 47356424 49092942)))) (.spC (.spC (.spT (.lf 45566696 45566696) (.lf 47356401 49023391)) (.spT (.lf 45536870 45536870) (.lf 47356401 48954021))) (.spC (.spT (.lf 45508192 45508192) (.lf 47356401 48907843)) (.spT (.lf 45480656 45480656) (.lf 47356401 48838473))))) (.spC (.spC (.spC (.spT (.lf 45454258 45454258) (.lf 47356424 48768979)) (.spT (.lf 45428993 45428993) (.lf 47356424 48722732))) (.spC (.spT (.lf 45404858 45404858) (.lf 47379547 48676508)) (.spT (.lf 45381848 45381848) (.lf 47379547 48607105)))) (.spC (.spC (.spT (.lf 45359958 45359958) (.lf 47379547 48560824)) (.spT (.lf 45339186 45339186) (.lf 47379547 48491421))) (.spC (.spT (.lf 45319528 45319528) (.lf 47402693 48445107)) (.spT (.lf 45300980 45300980) (.lf 47402693 48398815)))))) (.spC (.spC (.spC (.spC (.spT (.lf 45283539 45283539) (.lf 47425376 48353403)) (.spT (.lf 45267203 45267203) (.lf 47425376 48307089))) (.spC (.spT (.lf 45251968 45251968) (.lf 47448533 48260786)) (.spT (.lf 45237832 45237832) (.lf 47471701 48214450)))) (.spC (.spC (.spT (.lf 45224792 45224792) (.lf 47471690 48168102)) (.spT (.lf 45212847 45212847) (.lf 47494870 48121743))) (.spC (.spT (.lf 45201994 45201994) (.lf 47518094 48075316)) (.spT (.lf 45192231 45192231) (.lf 47541297 48052114))))) (.spC (.spC (.spC (.spT (.lf 45183558 45183558) (.lf 47564590 48005528)) (.spT (.lf 45175972 45175972) (.lf 47564590 47959078))) (.spC (.spT (.lf 45169472 45169472) (.lf 47611039 47935876)) (.spT (.lf 45164057 45164057) (.lf 47611039 47889380)))) (.spC (.spC (.spT (.lf 45159726 45159726) (.lf 47657489 47866224)) (.spT (.lf 45156478 45156478) (.lf 47680760 47819683))) (.spC (.spT (.lf 45154313 45154313) (.lf 47704064 47796379)) (.spT (.lf 45153231 45153231) (.lf 47727368 47749770))))))) = true) ∧
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 70493391 76463848) (.lf 81657502 88584884)) (.spT (.lf 70355842 76009504) (.lf 81498170 88106889))) (.spC (.spT (.lf 70218562 75675311) (.lf 81339149 87749091)) (.spT (.lf 70150057 75329992) (.lf 81259794 87391992)))) (.spC (.spC (.spT (.lf 70013644 74998356) (.lf 81101778 87036901)) (.spT (.lf 69945339 74970539) (.lf 81022655 86680844))) (.spC (.spT (.lf 69808727 74637431) (.lf 80864407 86324865)) (.spT (.lf 69740620 74333265) (.lf 80785515 86009296))))) (.spC (.spC (.spC (.spT (.lf 69672711 74029055) (.lf 80706851 85693718)) (.spT (.lf 69604738 73725482) (.lf 80628113 85378764))) (.spC (.spT (.lf 69536831 73461689) (.lf 80549451 85103602)) (.spT (.lf 69502877 73192058) (.lf 80510120 84828287)))) (.spC (.spC (.spT (.lf 69435037 72889077) (.lf 80431536 84513947)) (.spT (.lf 69401149 72659226) (.lf 80392282 84278423))) (.spC (.spT (.lf 69367229 72390012) (.lf 80352989 84003530)) (.spT (.lf 69333375 72160385) (.lf 80313773 83768235)))))) (.spC (.spC (.spC (.spC (.spT (.lf 69334876 72247791) (.lf 80315512 83542159)) (.spT (.lf 69301037 72018118) (.lf 80276315 83306975))) (.spC (.spT (.lf 69301037 71782934) (.lf 80276315 83071790)) (.spT (.lf 69301037 71586947) (.lf 80276315 82875803)))) (.spC (.spC (.spT (.lf 69301037 71390710) (.lf 80276315 82679567)) (.spT (.lf 69334892 71189113) (.lf 80315531 82483484))) (.spC (.spT (.lf 69334876 70993071) (.lf 80315512 82287440)) (.spT (.lf 69368747 70948318) (.lf 80354748 82091261))))) (.spC (.spC (.spC (.spT (.lf 69402470 70784940) (.lf 80393811 81933300)) (.spT (.lf 69470246 70617034) (.lf 80472321 81776281))) (.spC (.spT (.lf 69627418 70459861) (.lf 80472321 81619109)) (.spT (.lf 69572108 70325504) (.lf 80590316 81501114)))) (.spC (.spC (.spT (.lf 69606063 70162569) (.lf 80629647 81343634)) (.spT (.lf 69674104 70191048) (.lf 80708464 81225408))) (.spC (.spT (.lf 69742145 70061893) (.lf 80787281 81107029)) (.spT (.lf 69844406 69927241) (.lf 80905738 80988573))))))) = true) ∧
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 126261938 136554789) (.lf 148270899 160880484)) (.spT (.lf 125769689 135204491) (.lf 147692845 159435348))) (.spC (.spT (.lf 124827415 134412057) (.lf 147261835 157996961)) (.spT (.lf 125035624 133331726) (.lf 146830825 156847600)))) (.spC (.spC (.spT (.lf 124791886 132087598) (.lf 146544600 155557631)) (.spT (.lf 124384079 131108748) (.lf 146401491 154555861))) (.spC (.spT (.lf 124141615 130368953) (.lf 146116107 153484978)) (.spT (.lf 124305487 129749137) (.lf 145973416 152557483))))) (.spC (.spC (.spC (.spT (.lf 123962539 128920756) (.lf 145905333 151718464)) (.spT (.lf 123962539 128350813) (.lf 145905333 150863550))) (.spC (.spT (.lf 124247451 127851671) (.lf 145905264 150079426)) (.spT (.lf 124083655 126974194) (.lf 146047889 149508927)))) (.spC (.spC (.spT (.lf 124204654 126594155) (.lf 146190305 148865334)) (.spT (.lf 124386683 125990181) (.lf 146404555 148293999))) (.spC (.spT (.lf 124629863 125517236) (.lf 146690782 147864660)) (.spT (.lf 124873519 125330433) (.lf 146977567 147434482)))))) = true) ∧
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 236104840 256217970) (.lf 279827958 303220322)) (.spT (.lf 234724110 251583575) (.lf 278191537 298311060))) (.spC (.spT (.lf 233813677 248519247) (.lf 277112506 293983018)) (.spT (.lf 233357455 244823006) (.lf 276571799 290198067)))) (.spC (.spC (.spT (.lf 233018838 241948082) (.lf 276170475 286717905)) (.spT (.lf 233360341 239724360) (.lf 276575219 284019610))) (.spC (.spT (.lf 233816570 237205072) (.lf 277115934 281586920)) (.spT (.lf 234730808 235678695) (.lf 278199477 279690722))))) = true) ∧
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 450788862 487824325) (.lf 450788862 484742761)) (.lf 620620945 674429947)) (.spT (.spC (.lf 447719288 474879086) (.lf 447719288 470944053)) (.lf 616394927 651884386))) (.spC (.spT (.spC (.lf 449366296 463566180) (.lf 448488627 460933174)) (.lf 616838457 638319739)) (.spT (.lf 449911841 455765699) (.lf 620459818 627359983)))) = true) ∧
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 786904284 856422906) (.lf 868308175 946306370)) (.spT (.lf 782311457 830758178) (.lf 863240229 917588006))) (.lf 1177265213 1273783311)) (.spT (.spC (.spT (.lf 783069468 811539570) (.lf 864076654 895922056)) (.spT (.lf 786904284 795896164) (.lf 868308175 878995970))) (.lf 1183572186 1214132459))) = true) ∧
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1476930025 1608049071) (.lf 1762174021 1918648089)) (.spT (.lf 1484134561 1526591425) (.lf 1770769992 1822781370))) (.spC (.spT (.lf 2024191315 2216281727) (.lf 2267261907 2492879298)) (.spT (.lf 2040869011 2102922272) (.lf 2292527251 2362969120)))) = true) :=
  ⟨c4_B6_sub_110, c4_B6_sub_111, c4_B6_sub_112, c4_B6_sub_113, c4_B6_sub_114, c4_B6_sub_115, c4_B6_sub_116⟩
