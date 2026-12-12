-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P05_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:11:26.85137+00:00
-- url     : https://prove2.me/submissions/a7a2cd38-efdf-4ecf-9193-f9cef85d8bca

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_116_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45555244 45555244) (.lf 48557262 51336567)) (.spT (.lf 45481863 45481863) (.lf 48509866 51218077))) (.spC (.spT (.lf 45409916 45409916) (.lf 48462412 51146855)) (.spT (.lf 45339388 45339388) (.lf 48415132 51028654)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_116_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45270264 45270264) (.lf 48344441 50910775)) (.spT (.lf 45202531 45202531) (.lf 48297253 50816399))) (.spC (.spT (.lf 45136175 45136175) (.lf 48250111 50722114)) (.spT (.lf 45071185 45071185) (.lf 48203015 50627922)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_116_p2 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45007546 45007546) (.lf 48156066 50534036)) (.spT (.lf 44945248 44945248) (.lf 48109062 50440027))) (.spC (.spT (.lf 44884277 44884277) (.lf 48062092 50346041)) (.spT (.lf 44824622 44824622) (.lf 48015156 50252170)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_116_p3 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44766272 44766272) (.lf 47991734 50181835)) (.spT (.lf 44709216 44709216) (.lf 47944890 50088147))) (.spC (.spT (.lf 44653443 44653443) (.lf 47898114 49994585)) (.spT (.lf 44598943 44598943) (.lf 47874727 49924421)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_116_p4 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44545705 44545705) (.lf 47828389 49831584)) (.spT (.lf 44493719 44493719) (.lf 47805035 49761523))) (.spC (.spT (.lf 44442976 44442976) (.lf 47758373 49668222)) (.spT (.lf 44393466 44393466) (.lf 47735065 49598298)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_116_p5 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44345181 44345181) (.lf 47711802 49528442)) (.spT (.lf 44298112 44298112) (.lf 47665232 49458585))) (.spC (.spT (.lf 44252249 44252249) (.lf 47641946 49388729)) (.spT (.lf 44207585 44207585) (.lf 47618695 49318975)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_116_p6 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44164111 44164111) (.lf 47595534 49249663)) (.spT (.lf 44121820 44121820) (.lf 47572294 49179943))) (.spC (.spT (.lf 44080704 44080704) (.lf 47549088 49110291)) (.spT (.lf 44040756 44040756) (.lf 47525882 49040673)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_116_p7 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44001969 44001969) (.lf 47502733 48971247)) (.spT (.lf 43964335 43964335) (.lf 47479549 48901697))) (.spC (.spT (.lf 43927849 43927849) (.lf 47456366 48855307)) (.spT (.lf 43892503 43892503) (.lf 47433194 48785791)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_116 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45555244 45555244) (.lf 48557262 51336567)) (.spT (.lf 45481863 45481863) (.lf 48509866 51218077))) (.spC (.spT (.lf 45409916 45409916) (.lf 48462412 51146855)) (.spT (.lf 45339388 45339388) (.lf 48415132 51028654)))) (.spC (.spC (.spT (.lf 45270264 45270264) (.lf 48344441 50910775)) (.spT (.lf 45202531 45202531) (.lf 48297253 50816399))) (.spC (.spT (.lf 45136175 45136175) (.lf 48250111 50722114)) (.spT (.lf 45071185 45071185) (.lf 48203015 50627922))))) (.spC (.spC (.spC (.spT (.lf 45007546 45007546) (.lf 48156066 50534036)) (.spT (.lf 44945248 44945248) (.lf 48109062 50440027))) (.spC (.spT (.lf 44884277 44884277) (.lf 48062092 50346041)) (.spT (.lf 44824622 44824622) (.lf 48015156 50252170)))) (.spC (.spC (.spT (.lf 44766272 44766272) (.lf 47991734 50181835)) (.spT (.lf 44709216 44709216) (.lf 47944890 50088147))) (.spC (.spT (.lf 44653443 44653443) (.lf 47898114 49994585)) (.spT (.lf 44598943 44598943) (.lf 47874727 49924421)))))) (.spC (.spC (.spC (.spC (.spT (.lf 44545705 44545705) (.lf 47828389 49831584)) (.spT (.lf 44493719 44493719) (.lf 47805035 49761523))) (.spC (.spT (.lf 44442976 44442976) (.lf 47758373 49668222)) (.spT (.lf 44393466 44393466) (.lf 47735065 49598298)))) (.spC (.spC (.spT (.lf 44345181 44345181) (.lf 47711802 49528442)) (.spT (.lf 44298112 44298112) (.lf 47665232 49458585))) (.spC (.spT (.lf 44252249 44252249) (.lf 47641946 49388729)) (.spT (.lf 44207585 44207585) (.lf 47618695 49318975))))) (.spC (.spC (.spC (.spT (.lf 44164111 44164111) (.lf 47595534 49249663)) (.spT (.lf 44121820 44121820) (.lf 47572294 49179943))) (.spC (.spT (.lf 44080704 44080704) (.lf 47549088 49110291)) (.spT (.lf 44040756 44040756) (.lf 47525882 49040673)))) (.spC (.spC (.spT (.lf 44001969 44001969) (.lf 47502733 48971247)) (.spT (.lf 43964335 43964335) (.lf 47479549 48901697))) (.spC (.spT (.lf 43927849 43927849) (.lf 47456366 48855307)) (.spT (.lf 43892503 43892503) (.lf 47433194 48785791))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B4_sub_116_p0 c4_B4_sub_116_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B4_sub_116_p2 c4_B4_sub_116_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B4_sub_116_p4 c4_B4_sub_116_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B4_sub_116_p6 c4_B4_sub_116_p7)))

private theorem c4_B4_sub_117_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43858291 43858291) (.lf 47412659 48721438)) (.spT (.lf 43825207 43825207) (.lf 47412659 48675136))) (.spC (.spT (.lf 43793247 43793247) (.lf 47389520 48605729)) (.spT (.lf 43762403 43762403) (.lf 47389520 48559450)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_117_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43732671 43732671) (.lf 47366380 48513126)) (.spT (.lf 43704045 43704045) (.lf 47366380 48443742))) (.spC (.spT (.lf 43676521 43676521) (.lf 47343252 48397475)) (.spT (.lf 43650093 43650093) (.lf 47343252 48351241)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_117_p2 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43624758 43624758) (.lf 47343275 48305052)) (.spT (.lf 43600510 43600510) (.lf 47343275 48258819))) (.spC (.spT (.lf 43577346 43577346) (.lf 47320169 48212619)) (.spT (.lf 43555262 43555262) (.lf 47320169 48166408)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_117_p3 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43534254 43534254) (.lf 47320169 48120197)) (.spT (.lf 43514318 43514318) (.lf 47320169 48073986))) (.spC (.spT (.lf 43495451 43495451) (.lf 47320169 48027774)) (.spT (.lf 43477649 43477649) (.lf 47320169 48004669)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_117_p4 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43460910 43460910) (.lf 47320169 47958334)) (.spT (.lf 43445232 43445232) (.lf 47320169 47912123))) (.spC (.spT (.lf 43430610 43430610) (.lf 47343275 47889028)) (.spT (.lf 43417043 43417043) (.lf 47343275 47842795)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_117_p5 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43404528 43404528) (.lf 47343286 47819666)) (.spT (.lf 43393063 43393063) (.lf 47343286 47773433))) (.spC (.spT (.lf 43382647 43382647) (.lf 47366403 47750327)) (.spT (.lf 43373278 43373278) (.lf 47366403 47704071)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_117_p6 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43364953 43364953) (.lf 47389430 47681101)) (.spT (.lf 43357673 43357673) (.lf 47389430 47657961))) (.spC (.spT (.lf 43351434 43351434) (.lf 47412569 47634833)) (.spT (.lf 43346237 43346237) (.lf 47412569 47611683)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_117_p7 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43342080 43342080) (.lf 47435708 47588521)) (.spT (.lf 43338963 43338963) (.lf 47458870 47565359))) (.spC (.spT (.lf 43336886 43336886) (.lf 47482078 47542174)) (.spT (.lf 43335847 43335847) (.lf 47482078 47518990)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_117 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43858291 43858291) (.lf 47412659 48721438)) (.spT (.lf 43825207 43825207) (.lf 47412659 48675136))) (.spC (.spT (.lf 43793247 43793247) (.lf 47389520 48605729)) (.spT (.lf 43762403 43762403) (.lf 47389520 48559450)))) (.spC (.spC (.spT (.lf 43732671 43732671) (.lf 47366380 48513126)) (.spT (.lf 43704045 43704045) (.lf 47366380 48443742))) (.spC (.spT (.lf 43676521 43676521) (.lf 47343252 48397475)) (.spT (.lf 43650093 43650093) (.lf 47343252 48351241))))) (.spC (.spC (.spC (.spT (.lf 43624758 43624758) (.lf 47343275 48305052)) (.spT (.lf 43600510 43600510) (.lf 47343275 48258819))) (.spC (.spT (.lf 43577346 43577346) (.lf 47320169 48212619)) (.spT (.lf 43555262 43555262) (.lf 47320169 48166408)))) (.spC (.spC (.spT (.lf 43534254 43534254) (.lf 47320169 48120197)) (.spT (.lf 43514318 43514318) (.lf 47320169 48073986))) (.spC (.spT (.lf 43495451 43495451) (.lf 47320169 48027774)) (.spT (.lf 43477649 43477649) (.lf 47320169 48004669)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43460910 43460910) (.lf 47320169 47958334)) (.spT (.lf 43445232 43445232) (.lf 47320169 47912123))) (.spC (.spT (.lf 43430610 43430610) (.lf 47343275 47889028)) (.spT (.lf 43417043 43417043) (.lf 47343275 47842795)))) (.spC (.spC (.spT (.lf 43404528 43404528) (.lf 47343286 47819666)) (.spT (.lf 43393063 43393063) (.lf 47343286 47773433))) (.spC (.spT (.lf 43382647 43382647) (.lf 47366403 47750327)) (.spT (.lf 43373278 43373278) (.lf 47366403 47704071))))) (.spC (.spC (.spC (.spT (.lf 43364953 43364953) (.lf 47389430 47681101)) (.spT (.lf 43357673 43357673) (.lf 47389430 47657961))) (.spC (.spT (.lf 43351434 43351434) (.lf 47412569 47634833)) (.spT (.lf 43346237 43346237) (.lf 47412569 47611683)))) (.spC (.spC (.spT (.lf 43342080 43342080) (.lf 47435708 47588521)) (.spT (.lf 43338963 43338963) (.lf 47458870 47565359))) (.spC (.spT (.lf 43336886 43336886) (.lf 47482078 47542174)) (.spT (.lf 43335847 43335847) (.lf 47482078 47518990))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B4_sub_117_p0 c4_B4_sub_117_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B4_sub_117_p2 c4_B4_sub_117_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B4_sub_117_p4 c4_B4_sub_117_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B4_sub_117_p6 c4_B4_sub_117_p7)))

private theorem c4_B4_sub_118_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 75430323 75430323) (.lf 82235540 86947371)) (.spT (.lf 75191864 75191864) (.lf 82075080 86626452))) (.spC (.spT (.lf 74962762 74962762) (.lf 81914620 86305533)) (.spT (.lf 74742837 74742837) (.lf 81754787 85945908)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_118_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 74531916 74531916) (.lf 81596817 85669148)) (.spT (.lf 74329837 74329837) (.lf 81437604 85310918))) (.spC (.spT (.lf 74136444 74136444) (.lf 81278390 85032295)) (.spT (.lf 73951592 73951592) (.lf 81199094 84754759)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_118_p2 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73775142 73775142) (.lf 81040725 84477822)) (.spT (.lf 73606962 73606962) (.lf 80961661 84201097))) (.spC (.spT (.lf 73446927 73446927) (.lf 80803687 83924681)) (.spT (.lf 73294922 73294922) (.lf 80724777 83687952)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_118_p3 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73150835 73150835) (.lf 80646328 83452452)) (.spT (.lf 73014563 73014563) (.lf 80567572 83216183))) (.spC (.spT (.lf 72886008 72886008) (.lf 80488970 83019523)) (.spT (.lf 72765078 72765078) (.lf 80488970 82823017)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_118_p4 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72651688 72651688) (.lf 80375499 82596744)) (.spT (.lf 72545759 72545759) (.lf 80336272 82400611))) (.spC (.spT (.lf 72447216 72447216) (.lf 80297046 82204439)) (.spT (.lf 72355991 72355991) (.lf 80257838 82047609)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_118_p5 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72272021 72272021) (.lf 80257876 81890951)) (.spT (.lf 72195248 72195248) (.lf 80257876 81734197))) (.spC (.spT (.lf 72125619 72125619) (.lf 80218707 81577558)) (.spT (.lf 72063086 72063086) (.lf 80218707 81420881)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_118_p6 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72007608 72007608) (.lf 80257819 81303450)) (.spT (.lf 71959146 71959146) (.lf 80257819 81185884))) (.spC (.spT (.lf 71917668 71917668) (.lf 80257800 81029150)) (.spT (.lf 71883146 71883146) (.lf 80297007 80950735)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_118_p7 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71855555 71855555) (.lf 80336196 80832997)) (.spT (.lf 71834879 71834879) (.lf 80414649 80754544))) (.spC (.spT (.lf 71821102 71821102) (.lf 80453952 80676014)) (.spT (.lf 71814216 71814216) (.lf 80532559 80597407)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_118 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 75430323 75430323) (.lf 82235540 86947371)) (.spT (.lf 75191864 75191864) (.lf 82075080 86626452))) (.spC (.spT (.lf 74962762 74962762) (.lf 81914620 86305533)) (.spT (.lf 74742837 74742837) (.lf 81754787 85945908)))) (.spC (.spC (.spT (.lf 74531916 74531916) (.lf 81596817 85669148)) (.spT (.lf 74329837 74329837) (.lf 81437604 85310918))) (.spC (.spT (.lf 74136444 74136444) (.lf 81278390 85032295)) (.spT (.lf 73951592 73951592) (.lf 81199094 84754759))))) (.spC (.spC (.spC (.spT (.lf 73775142 73775142) (.lf 81040725 84477822)) (.spT (.lf 73606962 73606962) (.lf 80961661 84201097))) (.spC (.spT (.lf 73446927 73446927) (.lf 80803687 83924681)) (.spT (.lf 73294922 73294922) (.lf 80724777 83687952)))) (.spC (.spC (.spT (.lf 73150835 73150835) (.lf 80646328 83452452)) (.spT (.lf 73014563 73014563) (.lf 80567572 83216183))) (.spC (.spT (.lf 72886008 72886008) (.lf 80488970 83019523)) (.spT (.lf 72765078 72765078) (.lf 80488970 82823017)))))) (.spC (.spC (.spC (.spC (.spT (.lf 72651688 72651688) (.lf 80375499 82596744)) (.spT (.lf 72545759 72545759) (.lf 80336272 82400611))) (.spC (.spT (.lf 72447216 72447216) (.lf 80297046 82204439)) (.spT (.lf 72355991 72355991) (.lf 80257838 82047609)))) (.spC (.spC (.spT (.lf 72272021 72272021) (.lf 80257876 81890951)) (.spT (.lf 72195248 72195248) (.lf 80257876 81734197))) (.spC (.spT (.lf 72125619 72125619) (.lf 80218707 81577558)) (.spT (.lf 72063086 72063086) (.lf 80218707 81420881))))) (.spC (.spC (.spC (.spT (.lf 72007608 72007608) (.lf 80257819 81303450)) (.spT (.lf 71959146 71959146) (.lf 80257819 81185884))) (.spC (.spT (.lf 71917668 71917668) (.lf 80257800 81029150)) (.spT (.lf 71883146 71883146) (.lf 80297007 80950735)))) (.spC (.spC (.spT (.lf 71855555 71855555) (.lf 80336196 80832997)) (.spT (.lf 71834879 71834879) (.lf 80414649 80754544))) (.spC (.spT (.lf 71821102 71821102) (.lf 80453952 80676014)) (.spT (.lf 71814216 71814216) (.lf 80532559 80597407))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B4_sub_118_p0 c4_B4_sub_118_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B4_sub_118_p2 c4_B4_sub_118_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B4_sub_118_p4 c4_B4_sub_118_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B4_sub_118_p6 c4_B4_sub_118_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45555244 45555244) (.lf 48557262 51336567)) (.spT (.lf 45481863 45481863) (.lf 48509866 51218077))) (.spC (.spT (.lf 45409916 45409916) (.lf 48462412 51146855)) (.spT (.lf 45339388 45339388) (.lf 48415132 51028654)))) (.spC (.spC (.spT (.lf 45270264 45270264) (.lf 48344441 50910775)) (.spT (.lf 45202531 45202531) (.lf 48297253 50816399))) (.spC (.spT (.lf 45136175 45136175) (.lf 48250111 50722114)) (.spT (.lf 45071185 45071185) (.lf 48203015 50627922))))) (.spC (.spC (.spC (.spT (.lf 45007546 45007546) (.lf 48156066 50534036)) (.spT (.lf 44945248 44945248) (.lf 48109062 50440027))) (.spC (.spT (.lf 44884277 44884277) (.lf 48062092 50346041)) (.spT (.lf 44824622 44824622) (.lf 48015156 50252170)))) (.spC (.spC (.spT (.lf 44766272 44766272) (.lf 47991734 50181835)) (.spT (.lf 44709216 44709216) (.lf 47944890 50088147))) (.spC (.spT (.lf 44653443 44653443) (.lf 47898114 49994585)) (.spT (.lf 44598943 44598943) (.lf 47874727 49924421)))))) (.spC (.spC (.spC (.spC (.spT (.lf 44545705 44545705) (.lf 47828389 49831584)) (.spT (.lf 44493719 44493719) (.lf 47805035 49761523))) (.spC (.spT (.lf 44442976 44442976) (.lf 47758373 49668222)) (.spT (.lf 44393466 44393466) (.lf 47735065 49598298)))) (.spC (.spC (.spT (.lf 44345181 44345181) (.lf 47711802 49528442)) (.spT (.lf 44298112 44298112) (.lf 47665232 49458585))) (.spC (.spT (.lf 44252249 44252249) (.lf 47641946 49388729)) (.spT (.lf 44207585 44207585) (.lf 47618695 49318975))))) (.spC (.spC (.spC (.spT (.lf 44164111 44164111) (.lf 47595534 49249663)) (.spT (.lf 44121820 44121820) (.lf 47572294 49179943))) (.spC (.spT (.lf 44080704 44080704) (.lf 47549088 49110291)) (.spT (.lf 44040756 44040756) (.lf 47525882 49040673)))) (.spC (.spC (.spT (.lf 44001969 44001969) (.lf 47502733 48971247)) (.spT (.lf 43964335 43964335) (.lf 47479549 48901697))) (.spC (.spT (.lf 43927849 43927849) (.lf 47456366 48855307)) (.spT (.lf 43892503 43892503) (.lf 47433194 48785791))))))) = true) ∧
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43858291 43858291) (.lf 47412659 48721438)) (.spT (.lf 43825207 43825207) (.lf 47412659 48675136))) (.spC (.spT (.lf 43793247 43793247) (.lf 47389520 48605729)) (.spT (.lf 43762403 43762403) (.lf 47389520 48559450)))) (.spC (.spC (.spT (.lf 43732671 43732671) (.lf 47366380 48513126)) (.spT (.lf 43704045 43704045) (.lf 47366380 48443742))) (.spC (.spT (.lf 43676521 43676521) (.lf 47343252 48397475)) (.spT (.lf 43650093 43650093) (.lf 47343252 48351241))))) (.spC (.spC (.spC (.spT (.lf 43624758 43624758) (.lf 47343275 48305052)) (.spT (.lf 43600510 43600510) (.lf 47343275 48258819))) (.spC (.spT (.lf 43577346 43577346) (.lf 47320169 48212619)) (.spT (.lf 43555262 43555262) (.lf 47320169 48166408)))) (.spC (.spC (.spT (.lf 43534254 43534254) (.lf 47320169 48120197)) (.spT (.lf 43514318 43514318) (.lf 47320169 48073986))) (.spC (.spT (.lf 43495451 43495451) (.lf 47320169 48027774)) (.spT (.lf 43477649 43477649) (.lf 47320169 48004669)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43460910 43460910) (.lf 47320169 47958334)) (.spT (.lf 43445232 43445232) (.lf 47320169 47912123))) (.spC (.spT (.lf 43430610 43430610) (.lf 47343275 47889028)) (.spT (.lf 43417043 43417043) (.lf 47343275 47842795)))) (.spC (.spC (.spT (.lf 43404528 43404528) (.lf 47343286 47819666)) (.spT (.lf 43393063 43393063) (.lf 47343286 47773433))) (.spC (.spT (.lf 43382647 43382647) (.lf 47366403 47750327)) (.spT (.lf 43373278 43373278) (.lf 47366403 47704071))))) (.spC (.spC (.spC (.spT (.lf 43364953 43364953) (.lf 47389430 47681101)) (.spT (.lf 43357673 43357673) (.lf 47389430 47657961))) (.spC (.spT (.lf 43351434 43351434) (.lf 47412569 47634833)) (.spT (.lf 43346237 43346237) (.lf 47412569 47611683)))) (.spC (.spC (.spT (.lf 43342080 43342080) (.lf 47435708 47588521)) (.spT (.lf 43338963 43338963) (.lf 47458870 47565359))) (.spC (.spT (.lf 43336886 43336886) (.lf 47482078 47542174)) (.spT (.lf 43335847 43335847) (.lf 47482078 47518990))))))) = true) ∧
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 75430323 75430323) (.lf 82235540 86947371)) (.spT (.lf 75191864 75191864) (.lf 82075080 86626452))) (.spC (.spT (.lf 74962762 74962762) (.lf 81914620 86305533)) (.spT (.lf 74742837 74742837) (.lf 81754787 85945908)))) (.spC (.spC (.spT (.lf 74531916 74531916) (.lf 81596817 85669148)) (.spT (.lf 74329837 74329837) (.lf 81437604 85310918))) (.spC (.spT (.lf 74136444 74136444) (.lf 81278390 85032295)) (.spT (.lf 73951592 73951592) (.lf 81199094 84754759))))) (.spC (.spC (.spC (.spT (.lf 73775142 73775142) (.lf 81040725 84477822)) (.spT (.lf 73606962 73606962) (.lf 80961661 84201097))) (.spC (.spT (.lf 73446927 73446927) (.lf 80803687 83924681)) (.spT (.lf 73294922 73294922) (.lf 80724777 83687952)))) (.spC (.spC (.spT (.lf 73150835 73150835) (.lf 80646328 83452452)) (.spT (.lf 73014563 73014563) (.lf 80567572 83216183))) (.spC (.spT (.lf 72886008 72886008) (.lf 80488970 83019523)) (.spT (.lf 72765078 72765078) (.lf 80488970 82823017)))))) (.spC (.spC (.spC (.spC (.spT (.lf 72651688 72651688) (.lf 80375499 82596744)) (.spT (.lf 72545759 72545759) (.lf 80336272 82400611))) (.spC (.spT (.lf 72447216 72447216) (.lf 80297046 82204439)) (.spT (.lf 72355991 72355991) (.lf 80257838 82047609)))) (.spC (.spC (.spT (.lf 72272021 72272021) (.lf 80257876 81890951)) (.spT (.lf 72195248 72195248) (.lf 80257876 81734197))) (.spC (.spT (.lf 72125619 72125619) (.lf 80218707 81577558)) (.spT (.lf 72063086 72063086) (.lf 80218707 81420881))))) (.spC (.spC (.spC (.spT (.lf 72007608 72007608) (.lf 80257819 81303450)) (.spT (.lf 71959146 71959146) (.lf 80257819 81185884))) (.spC (.spT (.lf 71917668 71917668) (.lf 80257800 81029150)) (.spT (.lf 71883146 71883146) (.lf 80297007 80950735)))) (.spC (.spC (.spT (.lf 71855555 71855555) (.lf 80336196 80832997)) (.spT (.lf 71834879 71834879) (.lf 80414649 80754544))) (.spC (.spT (.lf 71821102 71821102) (.lf 80453952 80676014)) (.spT (.lf 71814216 71814216) (.lf 80532559 80597407))))))) = true) :=
  ⟨c4_B4_sub_116, c4_B4_sub_117, c4_B4_sub_118⟩
