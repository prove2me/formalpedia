-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:08:14.764992+00:00
-- url     : https://prove2.me/submissions/9a739f79-ce69-4077-ba49-33ddf4e38d53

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

private theorem c4_B7_sub_106_p0 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41280057 45332598) (.lf 46759710 51268889)) (.spT (.lf 41259910 45221391) (.lf 46736889 51154786))) (.spC (.spT (.lf 41199471 45093092) (.lf 46668427 51017794)) (.spT (.lf 41199471 45001942) (.lf 46668427 50926645)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_106_p1 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41230204 44873842) (.lf 46600143 50789876)) (.spT (.lf 41139189 44782826) (.lf 46600143 50698860))) (.spC (.spT (.lf 41169868 44745998) (.lf 46531947 50562492)) (.spT (.lf 41078985 44564233) (.lf 46531947 50471609)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_106_p2 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41109844 44550931) (.lf 46464106 50358945)) (.spT (.lf 41089771 44440330) (.lf 46441418 50245507))) (.spC (.spT (.lf 41069697 44329706) (.lf 46418731 50132047)) (.spT (.lf 41029590 44244710) (.lf 46373400 50041385)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_106_p3 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41009654 44134531) (.lf 46350867 49928390)) (.spT (.lf 40964389 44044002) (.lf 46350867 49837861))) (.spC (.spT (.lf 40969625 43936574) (.lf 46305625 49724777)) (.spT (.lf 40924405 43891309) (.lf 46305625 49634292)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_106_p4 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40929829 43761817) (.lf 46260646 49544398)) (.spT (.lf 40884653 43716641) (.lf 46260646 49454045))) (.spC (.spT (.lf 40909844 43674288) (.lf 46238058 49363736)) (.spT (.lf 40889878 43586800) (.lf 46215492 49273472)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_106_p5 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40869942 43499440) (.lf 46192958 49183339)) (.spT (.lf 40869942 43409219) (.lf 46192958 49093119))) (.spC (.spT (.lf 40849986 43321752) (.lf 46170403 49002876)) (.spT (.lf 40830039 43234349) (.lf 46147859 48912699)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_106_p6 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40830039 43166816) (.lf 46147859 48845166)) (.spT (.lf 45708507 45708507) (.lf 46125326 48755033))) (.spC (.spT (.lf 45665912 45665912) (.lf 46125337 48664967)) (.spT (.lf 45624528 45624528) (.lf 46125337 48597400)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_106_p7 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45584346 45584346) (.lf 46102826 48507411)) (.spT (.lf 45545358 45545358) (.lf 46102826 48439877))) (.spC (.spT (.lf 45507560 45507560) (.lf 46102826 48372344)) (.spT (.lf 45470943 45470943) (.lf 46080315 48282299)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_106 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41280057 45332598) (.lf 46759710 51268889)) (.spT (.lf 41259910 45221391) (.lf 46736889 51154786))) (.spC (.spT (.lf 41199471 45093092) (.lf 46668427 51017794)) (.spT (.lf 41199471 45001942) (.lf 46668427 50926645)))) (.spC (.spC (.spT (.lf 41230204 44873842) (.lf 46600143 50789876)) (.spT (.lf 41139189 44782826) (.lf 46600143 50698860))) (.spC (.spT (.lf 41169868 44745998) (.lf 46531947 50562492)) (.spT (.lf 41078985 44564233) (.lf 46531947 50471609))))) (.spC (.spC (.spC (.spT (.lf 41109844 44550931) (.lf 46464106 50358945)) (.spT (.lf 41089771 44440330) (.lf 46441418 50245507))) (.spC (.spT (.lf 41069697 44329706) (.lf 46418731 50132047)) (.spT (.lf 41029590 44244710) (.lf 46373400 50041385)))) (.spC (.spC (.spT (.lf 41009654 44134531) (.lf 46350867 49928390)) (.spT (.lf 40964389 44044002) (.lf 46350867 49837861))) (.spC (.spT (.lf 40969625 43936574) (.lf 46305625 49724777)) (.spT (.lf 40924405 43891309) (.lf 46305625 49634292)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40929829 43761817) (.lf 46260646 49544398)) (.spT (.lf 40884653 43716641) (.lf 46260646 49454045))) (.spC (.spT (.lf 40909844 43674288) (.lf 46238058 49363736)) (.spT (.lf 40889878 43586800) (.lf 46215492 49273472)))) (.spC (.spC (.spT (.lf 40869942 43499440) (.lf 46192958 49183339)) (.spT (.lf 40869942 43409219) (.lf 46192958 49093119))) (.spC (.spT (.lf 40849986 43321752) (.lf 46170403 49002876)) (.spT (.lf 40830039 43234349) (.lf 46147859 48912699))))) (.spC (.spC (.spC (.spT (.lf 40830039 43166816) (.lf 46147859 48845166)) (.spT (.lf 45708507 45708507) (.lf 46125326 48755033))) (.spC (.spT (.lf 45665912 45665912) (.lf 46125337 48664967)) (.spT (.lf 45624528 45624528) (.lf 46125337 48597400)))) (.spC (.spC (.spT (.lf 45584346 45584346) (.lf 46102826 48507411)) (.spT (.lf 45545358 45545358) (.lf 46102826 48439877))) (.spC (.spT (.lf 45507560 45507560) (.lf 46102826 48372344)) (.spT (.lf 45470943 45470943) (.lf 46080315 48282299))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B7_sub_106_p0 c4_B7_sub_106_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B7_sub_106_p2 c4_B7_sub_106_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B7_sub_106_p4 c4_B7_sub_106_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B7_sub_106_p6 c4_B7_sub_106_p7)))

private theorem c4_B7_sub_107_p0 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45435501 45435501) (.lf 46080710 48218757)) (.spT (.lf 45401227 45401227) (.lf 46080710 48151256))) (.spC (.spT (.lf 45368117 45368117) (.lf 46080710 48083689)) (.spT (.lf 45336164 45336164) (.lf 46080710 47993687)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_107_p1 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45305363 45305363) (.lf 46103210 47948621)) (.spT (.lf 45275708 45275708) (.lf 46103210 47881120))) (.spC (.spT (.lf 45247194 45247194) (.lf 46103221 47813575)) (.spT (.lf 45219816 45219816) (.lf 46103221 47746041)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_107_p2 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45193569 45193569) (.lf 46103221 47678507)) (.spT (.lf 45168450 45168450) (.lf 46125732 47633484))) (.spC (.spT (.lf 45144453 45144453) (.lf 46125710 47565972)) (.spT (.lf 45121575 45121575) (.lf 46125710 47498372)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_107_p3 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45099811 45099811) (.lf 46148244 47453481)) (.spT (.lf 45079158 45079158) (.lf 46148244 47385881))) (.spC (.spT (.lf 45059612 45059612) (.lf 46170755 47340837)) (.spT (.lf 45041171 45041171) (.lf 46193310 47295726)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_107_p4 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45023830 45023830) (.lf 46193146 47228004)) (.spT (.lf 45007587 45007587) (.lf 46215712 47182871))) (.spC (.spT (.lf 44992439 44992439) (.lf 46238289 47137705)) (.spT (.lf 44978384 44978384) (.lf 46260866 47092551)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_107_p5 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44965420 44965420) (.lf 46283444 47047484)) (.spT (.lf 44953543 44953543) (.lf 46283444 46979686))) (.spC (.spT (.lf 44942752 44942752) (.lf 46306021 46934488)) (.spT (.lf 44933046 44933046) (.lf 46351264 46911866)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_107_p6 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44924422 44924422) (.lf 46373930 46866756)) (.spT (.lf 44916879 44916879) (.lf 46396573 46821469))) (.spC (.spT (.lf 44910416 44910416) (.lf 46419250 46776126)) (.spT (.lf 44905032 44905032) (.lf 46441927 46730773)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_107_p7 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44900726 44900726) (.lf 46464504 46708229)) (.spT (.lf 44897497 44897497) (.lf 46509879 46662854))) (.spC (.spT (.lf 44895345 44895345) (.lf 46532633 46640133)) (.spT (.lf 44894269 44894269) (.lf 46555354 46594690)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_107 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45435501 45435501) (.lf 46080710 48218757)) (.spT (.lf 45401227 45401227) (.lf 46080710 48151256))) (.spC (.spT (.lf 45368117 45368117) (.lf 46080710 48083689)) (.spT (.lf 45336164 45336164) (.lf 46080710 47993687)))) (.spC (.spC (.spT (.lf 45305363 45305363) (.lf 46103210 47948621)) (.spT (.lf 45275708 45275708) (.lf 46103210 47881120))) (.spC (.spT (.lf 45247194 45247194) (.lf 46103221 47813575)) (.spT (.lf 45219816 45219816) (.lf 46103221 47746041))))) (.spC (.spC (.spC (.spT (.lf 45193569 45193569) (.lf 46103221 47678507)) (.spT (.lf 45168450 45168450) (.lf 46125732 47633484))) (.spC (.spT (.lf 45144453 45144453) (.lf 46125710 47565972)) (.spT (.lf 45121575 45121575) (.lf 46125710 47498372)))) (.spC (.spC (.spT (.lf 45099811 45099811) (.lf 46148244 47453481)) (.spT (.lf 45079158 45079158) (.lf 46148244 47385881))) (.spC (.spT (.lf 45059612 45059612) (.lf 46170755 47340837)) (.spT (.lf 45041171 45041171) (.lf 46193310 47295726)))))) (.spC (.spC (.spC (.spC (.spT (.lf 45023830 45023830) (.lf 46193146 47228004)) (.spT (.lf 45007587 45007587) (.lf 46215712 47182871))) (.spC (.spT (.lf 44992439 44992439) (.lf 46238289 47137705)) (.spT (.lf 44978384 44978384) (.lf 46260866 47092551)))) (.spC (.spC (.spT (.lf 44965420 44965420) (.lf 46283444 47047484)) (.spT (.lf 44953543 44953543) (.lf 46283444 46979686))) (.spC (.spT (.lf 44942752 44942752) (.lf 46306021 46934488)) (.spT (.lf 44933046 44933046) (.lf 46351264 46911866))))) (.spC (.spC (.spC (.spT (.lf 44924422 44924422) (.lf 46373930 46866756)) (.spT (.lf 44916879 44916879) (.lf 46396573 46821469))) (.spC (.spT (.lf 44910416 44910416) (.lf 46419250 46776126)) (.spT (.lf 44905032 44905032) (.lf 46441927 46730773)))) (.spC (.spC (.spT (.lf 44900726 44900726) (.lf 46464504 46708229)) (.spT (.lf 44897497 44897497) (.lf 46509879 46662854))) (.spC (.spT (.lf 44895345 44895345) (.lf 46532633 46640133)) (.spT (.lf 44894269 44894269) (.lf 46555354 46594690))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B7_sub_107_p0 c4_B7_sub_107_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B7_sub_107_p2 c4_B7_sub_107_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B7_sub_107_p4 c4_B7_sub_107_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B7_sub_107_p6 c4_B7_sub_107_p7)))

private theorem c4_B7_sub_108_p0 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68389171 75071210) (.lf 79220035 86830434)) (.spT (.lf 68289040 74740462) (.lf 79104046 86482469))) (.spC (.spT (.lf 68155793 74300324) (.lf 78949697 86019420)) (.spT (.lf 68089299 73965149) (.lf 78872673 85672811)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_108_p1 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67957024 73643683) (.lf 78719449 85328601)) (.spT (.lf 67890660 73270722) (.lf 78642575 84944229))) (.spC (.spT (.lf 67824296 72898136) (.lf 78565700 84560232)) (.spT (.lf 67758126 72602916) (.lf 78489051 84253634)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_108_p2 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67692487 72309448) (.lf 78413017 83948880)) (.spT (.lf 67626413 72282390) (.lf 78336479 83604460))) (.spC (.spT (.lf 67593425 72020367) (.lf 78298266 83336913)) (.spT (.lf 67560436 71720187) (.lf 78260053 83031210)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_108_p3 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67494476 71425284) (.lf 78183646 82725264)) (.spT (.lf 67494476 71158055) (.lf 78183646 82458035))) (.spC (.spT (.lf 67461519 70896287) (.lf 78145470 82190749)) (.spT (.lf 67461519 70667345) (.lf 78145470 81961808)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_108_p4 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67428434 70414853) (.lf 78107145 81703777)) (.spT (.lf 67461358 70180512) (.lf 78145283 81474947))) (.spC (.spT (.lf 67461358 70256993) (.lf 78145283 81246174)) (.spT (.lf 67461358 70028052) (.lf 78145283 81017232)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_108_p5 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67494346 69793345) (.lf 78183496 80787899)) (.spT (.lf 67494346 69602468) (.lf 78183496 80597022))) (.spC (.spT (.lf 67527270 69406339) (.lf 78221635 80406256)) (.spT (.lf 67593247 69204527) (.lf 78298060 80215192)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_108_p6 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67626301 69044420) (.lf 78336348 80060469)) (.spT (.lf 67692342 69033812) (.lf 78412849 79907469))) (.spC (.spT (.lf 67725427 68837097) (.lf 78451174 79716068)) (.spT (.lf 67791598 68673168) (.lf 78527824 79562768)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_108_p7 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67857833 68509078) (.lf 78604549 79409318)) (.spT (.lf 67957283 68377903) (.lf 78719748 79294119))) (.spC (.spT (.lf 68056830 68362138) (.lf 78835060 79140369)) (.spT (.lf 68156571 68230804) (.lf 78950598 79024831)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_108 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 68389171 75071210) (.lf 79220035 86830434)) (.spT (.lf 68289040 74740462) (.lf 79104046 86482469))) (.spC (.spT (.lf 68155793 74300324) (.lf 78949697 86019420)) (.spT (.lf 68089299 73965149) (.lf 78872673 85672811)))) (.spC (.spC (.spT (.lf 67957024 73643683) (.lf 78719449 85328601)) (.spT (.lf 67890660 73270722) (.lf 78642575 84944229))) (.spC (.spT (.lf 67824296 72898136) (.lf 78565700 84560232)) (.spT (.lf 67758126 72602916) (.lf 78489051 84253634))))) (.spC (.spC (.spC (.spT (.lf 67692487 72309448) (.lf 78413017 83948880)) (.spT (.lf 67626413 72282390) (.lf 78336479 83604460))) (.spC (.spT (.lf 67593425 72020367) (.lf 78298266 83336913)) (.spT (.lf 67560436 71720187) (.lf 78260053 83031210)))) (.spC (.spC (.spT (.lf 67494476 71425284) (.lf 78183646 82725264)) (.spT (.lf 67494476 71158055) (.lf 78183646 82458035))) (.spC (.spT (.lf 67461519 70896287) (.lf 78145470 82190749)) (.spT (.lf 67461519 70667345) (.lf 78145470 81961808)))))) (.spC (.spC (.spC (.spC (.spT (.lf 67428434 70414853) (.lf 78107145 81703777)) (.spT (.lf 67461358 70180512) (.lf 78145283 81474947))) (.spC (.spT (.lf 67461358 70256993) (.lf 78145283 81246174)) (.spT (.lf 67461358 70028052) (.lf 78145283 81017232)))) (.spC (.spC (.spT (.lf 67494346 69793345) (.lf 78183496 80787899)) (.spT (.lf 67494346 69602468) (.lf 78183496 80597022))) (.spC (.spT (.lf 67527270 69406339) (.lf 78221635 80406256)) (.spT (.lf 67593247 69204527) (.lf 78298060 80215192))))) (.spC (.spC (.spC (.spT (.lf 67626301 69044420) (.lf 78336348 80060469)) (.spT (.lf 67692342 69033812) (.lf 78412849 79907469))) (.spC (.spT (.lf 67725427 68837097) (.lf 78451174 79716068)) (.spT (.lf 67791598 68673168) (.lf 78527824 79562768)))) (.spC (.spC (.spT (.lf 67857833 68509078) (.lf 78604549 79409318)) (.spT (.lf 67957283 68377903) (.lf 78719748 79294119))) (.spC (.spT (.lf 68056830 68362138) (.lf 78835060 79140369)) (.spT (.lf 68156571 68230804) (.lf 78950598 79024831))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B7_sub_108_p0 c4_B7_sub_108_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B7_sub_108_p2 c4_B7_sub_108_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B7_sub_108_p4 c4_B7_sub_108_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B7_sub_108_p6 c4_B7_sub_108_p7)))

private theorem c4_B7_sub_109_p0 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 122427046 133966201) (.lf 143767541 157553063)) (.spT (.lf 122068723 132772887) (.lf 143346758 156290714))) (.spC (.spT (.lf 121829841 131836805) (.lf 143066236 154749757)) (.spT (.lf 120916395 130648835) (.lf 142647913 153494790)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_109_p1 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 121238985 129514704) (.lf 142372386 152316531)) (.spT (.lf 121120645 128494703) (.lf 142233418 151274274))) (.spC (.spT (.lf 121002565 127754520) (.lf 142094755 150234354)) (.spT (.lf 120666088 126794145) (.lf 142025373 149263003)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_109_p2 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 120884398 126196886) (.lf 141955991 148377510)) (.spT (.lf 120666088 125284076) (.lf 142025373 147475541))) (.spC (.spT (.lf 121002565 124787560) (.lf 142094755 146712337)) (.spT (.lf 121120732 124072327) (.lf 142233520 146018515)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_109_p3 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 121298445 123689952) (.lf 142442210 145390133)) (.spT (.lf 121197773 123031233) (.lf 142651172 144763248))) (.spC (.spT (.lf 121434487 122710172) (.lf 142929788 144205472)) (.spT (.lf 121790600 122227987) (.lf 143348937 143786323)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_109 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 122427046 133966201) (.lf 143767541 157553063)) (.spT (.lf 122068723 132772887) (.lf 143346758 156290714))) (.spC (.spT (.lf 121829841 131836805) (.lf 143066236 154749757)) (.spT (.lf 120916395 130648835) (.lf 142647913 153494790)))) (.spC (.spC (.spT (.lf 121238985 129514704) (.lf 142372386 152316531)) (.spT (.lf 121120645 128494703) (.lf 142233418 151274274))) (.spC (.spT (.lf 121002565 127754520) (.lf 142094755 150234354)) (.spT (.lf 120666088 126794145) (.lf 142025373 149263003))))) (.spC (.spC (.spC (.spT (.lf 120884398 126196886) (.lf 141955991 148377510)) (.spT (.lf 120666088 125284076) (.lf 142025373 147475541))) (.spC (.spT (.lf 121002565 124787560) (.lf 142094755 146712337)) (.spT (.lf 121120732 124072327) (.lf 142233520 146018515)))) (.spC (.spC (.spT (.lf 121298445 123689952) (.lf 142442210 145390133)) (.spT (.lf 121197773 123031233) (.lf 142651172 144763248))) (.spC (.spT (.lf 121434487 122710172) (.lf 142929788 144205472)) (.spT (.lf 121790600 122227987) (.lf 143348937 143786323)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B7_sub_109_p0 c4_B7_sub_109_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B7_sub_109_p2 c4_B7_sub_109_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41280057 45332598) (.lf 46759710 51268889)) (.spT (.lf 41259910 45221391) (.lf 46736889 51154786))) (.spC (.spT (.lf 41199471 45093092) (.lf 46668427 51017794)) (.spT (.lf 41199471 45001942) (.lf 46668427 50926645)))) (.spC (.spC (.spT (.lf 41230204 44873842) (.lf 46600143 50789876)) (.spT (.lf 41139189 44782826) (.lf 46600143 50698860))) (.spC (.spT (.lf 41169868 44745998) (.lf 46531947 50562492)) (.spT (.lf 41078985 44564233) (.lf 46531947 50471609))))) (.spC (.spC (.spC (.spT (.lf 41109844 44550931) (.lf 46464106 50358945)) (.spT (.lf 41089771 44440330) (.lf 46441418 50245507))) (.spC (.spT (.lf 41069697 44329706) (.lf 46418731 50132047)) (.spT (.lf 41029590 44244710) (.lf 46373400 50041385)))) (.spC (.spC (.spT (.lf 41009654 44134531) (.lf 46350867 49928390)) (.spT (.lf 40964389 44044002) (.lf 46350867 49837861))) (.spC (.spT (.lf 40969625 43936574) (.lf 46305625 49724777)) (.spT (.lf 40924405 43891309) (.lf 46305625 49634292)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40929829 43761817) (.lf 46260646 49544398)) (.spT (.lf 40884653 43716641) (.lf 46260646 49454045))) (.spC (.spT (.lf 40909844 43674288) (.lf 46238058 49363736)) (.spT (.lf 40889878 43586800) (.lf 46215492 49273472)))) (.spC (.spC (.spT (.lf 40869942 43499440) (.lf 46192958 49183339)) (.spT (.lf 40869942 43409219) (.lf 46192958 49093119))) (.spC (.spT (.lf 40849986 43321752) (.lf 46170403 49002876)) (.spT (.lf 40830039 43234349) (.lf 46147859 48912699))))) (.spC (.spC (.spC (.spT (.lf 40830039 43166816) (.lf 46147859 48845166)) (.spT (.lf 45708507 45708507) (.lf 46125326 48755033))) (.spC (.spT (.lf 45665912 45665912) (.lf 46125337 48664967)) (.spT (.lf 45624528 45624528) (.lf 46125337 48597400)))) (.spC (.spC (.spT (.lf 45584346 45584346) (.lf 46102826 48507411)) (.spT (.lf 45545358 45545358) (.lf 46102826 48439877))) (.spC (.spT (.lf 45507560 45507560) (.lf 46102826 48372344)) (.spT (.lf 45470943 45470943) (.lf 46080315 48282299))))))) = true) ∧
    (evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45435501 45435501) (.lf 46080710 48218757)) (.spT (.lf 45401227 45401227) (.lf 46080710 48151256))) (.spC (.spT (.lf 45368117 45368117) (.lf 46080710 48083689)) (.spT (.lf 45336164 45336164) (.lf 46080710 47993687)))) (.spC (.spC (.spT (.lf 45305363 45305363) (.lf 46103210 47948621)) (.spT (.lf 45275708 45275708) (.lf 46103210 47881120))) (.spC (.spT (.lf 45247194 45247194) (.lf 46103221 47813575)) (.spT (.lf 45219816 45219816) (.lf 46103221 47746041))))) (.spC (.spC (.spC (.spT (.lf 45193569 45193569) (.lf 46103221 47678507)) (.spT (.lf 45168450 45168450) (.lf 46125732 47633484))) (.spC (.spT (.lf 45144453 45144453) (.lf 46125710 47565972)) (.spT (.lf 45121575 45121575) (.lf 46125710 47498372)))) (.spC (.spC (.spT (.lf 45099811 45099811) (.lf 46148244 47453481)) (.spT (.lf 45079158 45079158) (.lf 46148244 47385881))) (.spC (.spT (.lf 45059612 45059612) (.lf 46170755 47340837)) (.spT (.lf 45041171 45041171) (.lf 46193310 47295726)))))) (.spC (.spC (.spC (.spC (.spT (.lf 45023830 45023830) (.lf 46193146 47228004)) (.spT (.lf 45007587 45007587) (.lf 46215712 47182871))) (.spC (.spT (.lf 44992439 44992439) (.lf 46238289 47137705)) (.spT (.lf 44978384 44978384) (.lf 46260866 47092551)))) (.spC (.spC (.spT (.lf 44965420 44965420) (.lf 46283444 47047484)) (.spT (.lf 44953543 44953543) (.lf 46283444 46979686))) (.spC (.spT (.lf 44942752 44942752) (.lf 46306021 46934488)) (.spT (.lf 44933046 44933046) (.lf 46351264 46911866))))) (.spC (.spC (.spC (.spT (.lf 44924422 44924422) (.lf 46373930 46866756)) (.spT (.lf 44916879 44916879) (.lf 46396573 46821469))) (.spC (.spT (.lf 44910416 44910416) (.lf 46419250 46776126)) (.spT (.lf 44905032 44905032) (.lf 46441927 46730773)))) (.spC (.spC (.spT (.lf 44900726 44900726) (.lf 46464504 46708229)) (.spT (.lf 44897497 44897497) (.lf 46509879 46662854))) (.spC (.spT (.lf 44895345 44895345) (.lf 46532633 46640133)) (.spT (.lf 44894269 44894269) (.lf 46555354 46594690))))))) = true) ∧
    (evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 68389171 75071210) (.lf 79220035 86830434)) (.spT (.lf 68289040 74740462) (.lf 79104046 86482469))) (.spC (.spT (.lf 68155793 74300324) (.lf 78949697 86019420)) (.spT (.lf 68089299 73965149) (.lf 78872673 85672811)))) (.spC (.spC (.spT (.lf 67957024 73643683) (.lf 78719449 85328601)) (.spT (.lf 67890660 73270722) (.lf 78642575 84944229))) (.spC (.spT (.lf 67824296 72898136) (.lf 78565700 84560232)) (.spT (.lf 67758126 72602916) (.lf 78489051 84253634))))) (.spC (.spC (.spC (.spT (.lf 67692487 72309448) (.lf 78413017 83948880)) (.spT (.lf 67626413 72282390) (.lf 78336479 83604460))) (.spC (.spT (.lf 67593425 72020367) (.lf 78298266 83336913)) (.spT (.lf 67560436 71720187) (.lf 78260053 83031210)))) (.spC (.spC (.spT (.lf 67494476 71425284) (.lf 78183646 82725264)) (.spT (.lf 67494476 71158055) (.lf 78183646 82458035))) (.spC (.spT (.lf 67461519 70896287) (.lf 78145470 82190749)) (.spT (.lf 67461519 70667345) (.lf 78145470 81961808)))))) (.spC (.spC (.spC (.spC (.spT (.lf 67428434 70414853) (.lf 78107145 81703777)) (.spT (.lf 67461358 70180512) (.lf 78145283 81474947))) (.spC (.spT (.lf 67461358 70256993) (.lf 78145283 81246174)) (.spT (.lf 67461358 70028052) (.lf 78145283 81017232)))) (.spC (.spC (.spT (.lf 67494346 69793345) (.lf 78183496 80787899)) (.spT (.lf 67494346 69602468) (.lf 78183496 80597022))) (.spC (.spT (.lf 67527270 69406339) (.lf 78221635 80406256)) (.spT (.lf 67593247 69204527) (.lf 78298060 80215192))))) (.spC (.spC (.spC (.spT (.lf 67626301 69044420) (.lf 78336348 80060469)) (.spT (.lf 67692342 69033812) (.lf 78412849 79907469))) (.spC (.spT (.lf 67725427 68837097) (.lf 78451174 79716068)) (.spT (.lf 67791598 68673168) (.lf 78527824 79562768)))) (.spC (.spC (.spT (.lf 67857833 68509078) (.lf 78604549 79409318)) (.spT (.lf 67957283 68377903) (.lf 78719748 79294119))) (.spC (.spT (.lf 68056830 68362138) (.lf 78835060 79140369)) (.spT (.lf 68156571 68230804) (.lf 78950598 79024831))))))) = true) ∧
    (evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 122427046 133966201) (.lf 143767541 157553063)) (.spT (.lf 122068723 132772887) (.lf 143346758 156290714))) (.spC (.spT (.lf 121829841 131836805) (.lf 143066236 154749757)) (.spT (.lf 120916395 130648835) (.lf 142647913 153494790)))) (.spC (.spC (.spT (.lf 121238985 129514704) (.lf 142372386 152316531)) (.spT (.lf 121120645 128494703) (.lf 142233418 151274274))) (.spC (.spT (.lf 121002565 127754520) (.lf 142094755 150234354)) (.spT (.lf 120666088 126794145) (.lf 142025373 149263003))))) (.spC (.spC (.spC (.spT (.lf 120884398 126196886) (.lf 141955991 148377510)) (.spT (.lf 120666088 125284076) (.lf 142025373 147475541))) (.spC (.spT (.lf 121002565 124787560) (.lf 142094755 146712337)) (.spT (.lf 121120732 124072327) (.lf 142233520 146018515)))) (.spC (.spC (.spT (.lf 121298445 123689952) (.lf 142442210 145390133)) (.spT (.lf 121197773 123031233) (.lf 142651172 144763248))) (.spC (.spT (.lf 121434487 122710172) (.lf 142929788 144205472)) (.spT (.lf 121790600 122227987) (.lf 143348937 143786323)))))) = true) :=
  ⟨c4_B7_sub_106, c4_B7_sub_107, c4_B7_sub_108, c4_B7_sub_109⟩
