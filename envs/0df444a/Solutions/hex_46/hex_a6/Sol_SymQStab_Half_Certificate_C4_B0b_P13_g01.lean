-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P13_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:15:21.125066+00:00
-- url     : https://prove2.me/submissions/475950d1-e37f-43cb-aa04-07cbce0bb7b5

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_211_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14671376 14671376) (.lf 15934051 15962335)) (.spT (.lf 14669269 14669269) (.lf 15934051 15962335))) (.lf 21085027 21085027)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_211_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14667185 14667185) (.lf 15934051 15962335)) (.spT (.lf 14665124 14665124) (.lf 15926270 15954554))) (.lf 21079037 21079037)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_211_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26216793 26216793) (.lf 28740958 28801342)) (.spT (.lf 26209345 26209345) (.lf 28740958 28787308))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_211_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14663086 14663086) (.lf 15926274 15954567)) (.spT (.lf 14661071 14661071) (.lf 15926274 15954567))) (.lf 21073178 21073178)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_211_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14659078 14659078) (.lf 15926274 15954567)) (.spT (.lf 14657108 14657108) (.lf 15918498 15946791))) (.lf 21067450 21067450)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_211_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26202060 26202060) (.lf 28726931 28787308)) (.spT (.lf 26194939 26194939) (.lf 28726931 28773281))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_211_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14655161 14655161) (.lf 15918501 15944305)) (.spT (.lf 14653237 14653237) (.lf 15918501 15944305))) (.lf 21061853 21061853)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_211_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14651335 14651335) (.lf 15918498 15945557)) (.spT (.lf 14649456 14649456) (.lf 15910729 15937788))) (.lf 21056387 21056387)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_211_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26187979 26187979) (.lf 28712911 28761759)) (.spT (.lf 26181182 26181182) (.lf 28712911 28761759))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_211_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14647600 14647600) (.lf 15910729 15936537)) (.spT (.lf 14645766 14645766) (.lf 15910729 15936537))) (.lf 21051051 21051051)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_211_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14643955 14643955) (.lf 15910725 15936533)) (.spT (.lf 14642166 14642166) (.lf 15902960 15928768))) (.lf 21045845 21045845)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_211_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26174547 26174547) (.lf 28698891 28747732)) (.spT (.lf 26168074 26168074) (.lf 28698891 28747732))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_211 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14671376 14671376) (.lf 15934051 15962335)) (.spT (.lf 14669269 14669269) (.lf 15934051 15962335))) (.lf 21085027 21085027)) (.spT (.spC (.spT (.lf 14667185 14667185) (.lf 15934051 15962335)) (.spT (.lf 14665124 14665124) (.lf 15926270 15954554))) (.lf 21079037 21079037))) (.spC (.spT (.lf 26216793 26216793) (.lf 28740958 28801342)) (.spT (.lf 26209345 26209345) (.lf 28740958 28787308)))) (.spT (.spC (.spT (.spC (.spT (.lf 14663086 14663086) (.lf 15926274 15954567)) (.spT (.lf 14661071 14661071) (.lf 15926274 15954567))) (.lf 21073178 21073178)) (.spT (.spC (.spT (.lf 14659078 14659078) (.lf 15926274 15954567)) (.spT (.lf 14657108 14657108) (.lf 15918498 15946791))) (.lf 21067450 21067450))) (.spC (.spT (.lf 26202060 26202060) (.lf 28726931 28787308)) (.spT (.lf 26194939 26194939) (.lf 28726931 28773281))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14655161 14655161) (.lf 15918501 15944305)) (.spT (.lf 14653237 14653237) (.lf 15918501 15944305))) (.lf 21061853 21061853)) (.spT (.spC (.spT (.lf 14651335 14651335) (.lf 15918498 15945557)) (.spT (.lf 14649456 14649456) (.lf 15910729 15937788))) (.lf 21056387 21056387))) (.spC (.spT (.lf 26187979 26187979) (.lf 28712911 28761759)) (.spT (.lf 26181182 26181182) (.lf 28712911 28761759)))) (.spT (.spC (.spT (.spC (.spT (.lf 14647600 14647600) (.lf 15910729 15936537)) (.spT (.lf 14645766 14645766) (.lf 15910729 15936537))) (.lf 21051051 21051051)) (.spT (.spC (.spT (.lf 14643955 14643955) (.lf 15910725 15936533)) (.spT (.lf 14642166 14642166) (.lf 15902960 15928768))) (.lf 21045845 21045845))) (.spC (.spT (.lf 26174547 26174547) (.lf 28698891 28747732)) (.spT (.lf 26168074 26168074) (.lf 28698891 28747732)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩) (by decide +kernel) c4_B0b_sub_211_p0 c4_B0b_sub_211_p1) c4_B0b_sub_211_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩) (by decide +kernel) c4_B0b_sub_211_p3 c4_B0b_sub_211_p4) c4_B0b_sub_211_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩) (by decide +kernel) c4_B0b_sub_211_p6 c4_B0b_sub_211_p7) c4_B0b_sub_211_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩) (by decide +kernel) c4_B0b_sub_211_p9 c4_B0b_sub_211_p10) c4_B0b_sub_211_p11)))

private theorem c4_B0b_sub_212_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14640400 14640400) (.lf 15902956 15928774)) (.spT (.lf 14638657 14638657) (.lf 15902956 15928774))) (.lf 21040768 21040768)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_212_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14636936 14636936) (.lf 15902956 15928774)) (.spT (.lf 14635238 14635238) (.lf 15902956 15921009))) (.lf 21035822 21035822)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_212_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26161763 26161763) (.lf 28684871 28733711)) (.spT (.lf 26155612 26155612) (.lf 28684871 28733711))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_212_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14633562 14633562) (.lf 15895191 15921014)) (.spT (.lf 14631909 14631909) (.lf 15895191 15921014))) (.lf 21031005 21031005)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_212_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14630278 14630278) (.lf 15895191 15913252)) (.spT (.lf 14628670 14628670) (.lf 15895191 15913252))) (.lf 21026317 21026317)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_212_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26149623 26149623) (.lf 28684864 28719698)) (.spT (.lf 26143794 26143794) (.lf 28670865 28719698))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_212_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14627084 14627084) (.lf 15895191 15913260)) (.spT (.lf 14625520 14625520) (.lf 15895191 15913260))) (.lf 21021758 21021758)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_212_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14623979 14623979) (.lf 15887433 15905503)) (.spT (.lf 14622460 14622460) (.lf 15887433 15905503))) (.lf 21017328 21017328)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_212_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26138125 26138125) (.lf 28670865 28705698)) (.spT (.lf 26132617 26132617) (.lf 28670865 28705698))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_212_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14620964 14620964) (.lf 15887430 15903010)) (.spT (.lf 14619490 14619490) (.lf 15887430 15903010))) (.lf 21013027 21013027)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_212_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14618038 14618038) (.lf 15887430 15903010)) (.spT (.lf 14616609 14616609) (.lf 15879676 15903010))) (.lf 21008854 21008854)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_212_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26127269 26127269) (.lf 28656872 28694199)) (.spT (.lf 26122081 26122081) (.lf 28656872 28694199))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_212 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14640400 14640400) (.lf 15902956 15928774)) (.spT (.lf 14638657 14638657) (.lf 15902956 15928774))) (.lf 21040768 21040768)) (.spT (.spC (.spT (.lf 14636936 14636936) (.lf 15902956 15928774)) (.spT (.lf 14635238 14635238) (.lf 15902956 15921009))) (.lf 21035822 21035822))) (.spC (.spT (.lf 26161763 26161763) (.lf 28684871 28733711)) (.spT (.lf 26155612 26155612) (.lf 28684871 28733711)))) (.spT (.spC (.spT (.spC (.spT (.lf 14633562 14633562) (.lf 15895191 15921014)) (.spT (.lf 14631909 14631909) (.lf 15895191 15921014))) (.lf 21031005 21031005)) (.spT (.spC (.spT (.lf 14630278 14630278) (.lf 15895191 15913252)) (.spT (.lf 14628670 14628670) (.lf 15895191 15913252))) (.lf 21026317 21026317))) (.spC (.spT (.lf 26149623 26149623) (.lf 28684864 28719698)) (.spT (.lf 26143794 26143794) (.lf 28670865 28719698))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14627084 14627084) (.lf 15895191 15913260)) (.spT (.lf 14625520 14625520) (.lf 15895191 15913260))) (.lf 21021758 21021758)) (.spT (.spC (.spT (.lf 14623979 14623979) (.lf 15887433 15905503)) (.spT (.lf 14622460 14622460) (.lf 15887433 15905503))) (.lf 21017328 21017328))) (.spC (.spT (.lf 26138125 26138125) (.lf 28670865 28705698)) (.spT (.lf 26132617 26132617) (.lf 28670865 28705698)))) (.spT (.spC (.spT (.spC (.spT (.lf 14620964 14620964) (.lf 15887430 15903010)) (.spT (.lf 14619490 14619490) (.lf 15887430 15903010))) (.lf 21013027 21013027)) (.spT (.spC (.spT (.lf 14618038 14618038) (.lf 15887430 15903010)) (.spT (.lf 14616609 14616609) (.lf 15879676 15903010))) (.lf 21008854 21008854))) (.spC (.spT (.lf 26127269 26127269) (.lf 28656872 28694199)) (.spT (.lf 26122081 26122081) (.lf 28656872 28694199)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩) (by decide +kernel) c4_B0b_sub_212_p0 c4_B0b_sub_212_p1) c4_B0b_sub_212_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩) (by decide +kernel) c4_B0b_sub_212_p3 c4_B0b_sub_212_p4) c4_B0b_sub_212_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩) (by decide +kernel) c4_B0b_sub_212_p6 c4_B0b_sub_212_p7) c4_B0b_sub_212_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩) (by decide +kernel) c4_B0b_sub_212_p9 c4_B0b_sub_212_p10) c4_B0b_sub_212_p11)))

private theorem c4_B0b_sub_213_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14615202 14615202) (.lf 15879755 15895369)) (.spT (.lf 14613817 14613817) (.lf 15879755 15895369))) (.lf 21004809 21004809)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_213_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14612455 14612455) (.lf 15879751 15895369)) (.spT (.lf 14611114 14611114) (.lf 15879751 15895369))) (.lf 21000893 21000893)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_213_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26117052 26117052) (.lf 28643023 28680376)) (.spT (.lf 26112182 26112182) (.lf 28643023 28680376))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_213_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14609796 14609796) (.lf 15879751 15895369)) (.spT (.lf 14608501 14608501) (.lf 15872001 15887619))) (.lf 20997105 20997105)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_213_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14607227 14607227) (.lf 15872001 15886371)) (.spT (.lf 14605976 14605976) (.lf 15872001 15886371))) (.lf 20993444 20993444)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_213_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26107472 26107472) (.lf 28643016 28680362)) (.spT (.lf 26102920 26102920) (.lf 28629037 28666383))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_213_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14604747 14604747) (.lf 15871998 15887619)) (.spT (.lf 14603540 14603540) (.lf 15871998 15887619))) (.lf 20989911 20989911)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_213_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14602355 14602355) (.lf 15871998 15886367)) (.spT (.lf 14601193 14601193) (.lf 15864251 15878621))) (.lf 20986505 20986505)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_213_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26098527 26098527) (.lf 28629037 28666383)) (.spT (.lf 26094293 26094293) (.lf 28629037 28652404))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_213_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14600052 14600052) (.lf 15864255 15878629)) (.spT (.lf 14598934 14598934) (.lf 15864255 15878629))) (.lf 20983227 20983227)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_213_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14597838 14597838) (.lf 15864255 15878629)) (.spT (.lf 14596764 14596764) (.lf 15864255 15878629))) (.lf 20980076 20980076)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_213_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26090217 26090217) (.lf 28629037 28652404)) (.spT (.lf 26086299 26086299) (.lf 28615065 28638432))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_213 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14615202 14615202) (.lf 15879755 15895369)) (.spT (.lf 14613817 14613817) (.lf 15879755 15895369))) (.lf 21004809 21004809)) (.spT (.spC (.spT (.lf 14612455 14612455) (.lf 15879751 15895369)) (.spT (.lf 14611114 14611114) (.lf 15879751 15895369))) (.lf 21000893 21000893))) (.spC (.spT (.lf 26117052 26117052) (.lf 28643023 28680376)) (.spT (.lf 26112182 26112182) (.lf 28643023 28680376)))) (.spT (.spC (.spT (.spC (.spT (.lf 14609796 14609796) (.lf 15879751 15895369)) (.spT (.lf 14608501 14608501) (.lf 15872001 15887619))) (.lf 20997105 20997105)) (.spT (.spC (.spT (.lf 14607227 14607227) (.lf 15872001 15886371)) (.spT (.lf 14605976 14605976) (.lf 15872001 15886371))) (.lf 20993444 20993444))) (.spC (.spT (.lf 26107472 26107472) (.lf 28643016 28680362)) (.spT (.lf 26102920 26102920) (.lf 28629037 28666383))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14604747 14604747) (.lf 15871998 15887619)) (.spT (.lf 14603540 14603540) (.lf 15871998 15887619))) (.lf 20989911 20989911)) (.spT (.spC (.spT (.lf 14602355 14602355) (.lf 15871998 15886367)) (.spT (.lf 14601193 14601193) (.lf 15864251 15878621))) (.lf 20986505 20986505))) (.spC (.spT (.lf 26098527 26098527) (.lf 28629037 28666383)) (.spT (.lf 26094293 26094293) (.lf 28629037 28652404)))) (.spT (.spC (.spT (.spC (.spT (.lf 14600052 14600052) (.lf 15864255 15878629)) (.spT (.lf 14598934 14598934) (.lf 15864255 15878629))) (.lf 20983227 20983227)) (.spT (.spC (.spT (.lf 14597838 14597838) (.lf 15864255 15878629)) (.spT (.lf 14596764 14596764) (.lf 15864255 15878629))) (.lf 20980076 20980076))) (.spC (.spT (.lf 26090217 26090217) (.lf 28629037 28652404)) (.spT (.lf 26086299 26086299) (.lf 28615065 28638432)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩) (by decide +kernel) c4_B0b_sub_213_p0 c4_B0b_sub_213_p1) c4_B0b_sub_213_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩) (by decide +kernel) c4_B0b_sub_213_p3 c4_B0b_sub_213_p4) c4_B0b_sub_213_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩) (by decide +kernel) c4_B0b_sub_213_p6 c4_B0b_sub_213_p7) c4_B0b_sub_213_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩) (by decide +kernel) c4_B0b_sub_213_p9 c4_B0b_sub_213_p10) c4_B0b_sub_213_p11)))

private theorem c4_B0b_sub_214_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14595712 14595712) (.lf 15864255 15878628)) (.spT (.lf 14594682 14594682) (.lf 15856513 15870886))) (.lf 20977052 20977052)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_214_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14593674 14593674) (.lf 15856513 15870886)) (.spT (.lf 14592688 14592688) (.lf 15856513 15870886))) (.lf 20974155 20974155)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_214_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26082539 26082539) (.lf 28615065 28638427)) (.spT (.lf 26078937 26078937) (.lf 28615065 28638427))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_214_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14591725 14591725) (.lf 15856513 15870886)) (.spT (.lf 14590783 14590783) (.lf 15856513 15870886))) (.lf 20971385 20971385)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_214_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14589863 14589863) (.lf 15856513 15870886)) (.spT (.lf 14588966 14588966) (.lf 15856513 15870886))) (.lf 20968742 20968742)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_214_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26075492 26075492) (.lf 28615065 28638427)) (.spT (.lf 26072206 26072206) (.lf 28601099 28624461))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_214_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14588090 14588090) (.lf 15856509 15868394)) (.spT (.lf 14587237 14587237) (.lf 15856509 15868394))) (.lf 20966225 20966225)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_214_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14586405 14586405) (.lf 15848770 15860655)) (.spT (.lf 14585596 14585596) (.lf 15848770 15860655))) (.lf 20963835 20963835)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_214_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26069076 26069076) (.lf 28601099 28626949)) (.spT (.lf 26066104 26066104) (.lf 28601099 28626949))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_214_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14584808 14584808) (.lf 15848770 15863148)) (.spT (.lf 14584042 14584042) (.lf 15848770 15863148))) (.lf 20961571 20961571)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_214_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14583299 14583299) (.lf 15848770 15863148)) (.spT (.lf 14582577 14582577) (.lf 15848770 15855409))) (.lf 20959433 20959433)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_214_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26063289 26063289) (.lf 28601092 28624454)) (.spT (.lf 26060631 26060631) (.lf 28587134 28610496))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_214 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14595712 14595712) (.lf 15864255 15878628)) (.spT (.lf 14594682 14594682) (.lf 15856513 15870886))) (.lf 20977052 20977052)) (.spT (.spC (.spT (.lf 14593674 14593674) (.lf 15856513 15870886)) (.spT (.lf 14592688 14592688) (.lf 15856513 15870886))) (.lf 20974155 20974155))) (.spC (.spT (.lf 26082539 26082539) (.lf 28615065 28638427)) (.spT (.lf 26078937 26078937) (.lf 28615065 28638427)))) (.spT (.spC (.spT (.spC (.spT (.lf 14591725 14591725) (.lf 15856513 15870886)) (.spT (.lf 14590783 14590783) (.lf 15856513 15870886))) (.lf 20971385 20971385)) (.spT (.spC (.spT (.lf 14589863 14589863) (.lf 15856513 15870886)) (.spT (.lf 14588966 14588966) (.lf 15856513 15870886))) (.lf 20968742 20968742))) (.spC (.spT (.lf 26075492 26075492) (.lf 28615065 28638427)) (.spT (.lf 26072206 26072206) (.lf 28601099 28624461))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14588090 14588090) (.lf 15856509 15868394)) (.spT (.lf 14587237 14587237) (.lf 15856509 15868394))) (.lf 20966225 20966225)) (.spT (.spC (.spT (.lf 14586405 14586405) (.lf 15848770 15860655)) (.spT (.lf 14585596 14585596) (.lf 15848770 15860655))) (.lf 20963835 20963835))) (.spC (.spT (.lf 26069076 26069076) (.lf 28601099 28626949)) (.spT (.lf 26066104 26066104) (.lf 28601099 28626949)))) (.spT (.spC (.spT (.spC (.spT (.lf 14584808 14584808) (.lf 15848770 15863148)) (.spT (.lf 14584042 14584042) (.lf 15848770 15863148))) (.lf 20961571 20961571)) (.spT (.spC (.spT (.lf 14583299 14583299) (.lf 15848770 15863148)) (.spT (.lf 14582577 14582577) (.lf 15848770 15855409))) (.lf 20959433 20959433))) (.spC (.spT (.lf 26063289 26063289) (.lf 28601092 28624454)) (.spT (.lf 26060631 26060631) (.lf 28587134 28610496)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩) (by decide +kernel) c4_B0b_sub_214_p0 c4_B0b_sub_214_p1) c4_B0b_sub_214_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩) (by decide +kernel) c4_B0b_sub_214_p3 c4_B0b_sub_214_p4) c4_B0b_sub_214_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩) (by decide +kernel) c4_B0b_sub_214_p6 c4_B0b_sub_214_p7) c4_B0b_sub_214_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩) (by decide +kernel) c4_B0b_sub_214_p9 c4_B0b_sub_214_p10) c4_B0b_sub_214_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14671376 14671376) (.lf 15934051 15962335)) (.spT (.lf 14669269 14669269) (.lf 15934051 15962335))) (.lf 21085027 21085027)) (.spT (.spC (.spT (.lf 14667185 14667185) (.lf 15934051 15962335)) (.spT (.lf 14665124 14665124) (.lf 15926270 15954554))) (.lf 21079037 21079037))) (.spC (.spT (.lf 26216793 26216793) (.lf 28740958 28801342)) (.spT (.lf 26209345 26209345) (.lf 28740958 28787308)))) (.spT (.spC (.spT (.spC (.spT (.lf 14663086 14663086) (.lf 15926274 15954567)) (.spT (.lf 14661071 14661071) (.lf 15926274 15954567))) (.lf 21073178 21073178)) (.spT (.spC (.spT (.lf 14659078 14659078) (.lf 15926274 15954567)) (.spT (.lf 14657108 14657108) (.lf 15918498 15946791))) (.lf 21067450 21067450))) (.spC (.spT (.lf 26202060 26202060) (.lf 28726931 28787308)) (.spT (.lf 26194939 26194939) (.lf 28726931 28773281))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14655161 14655161) (.lf 15918501 15944305)) (.spT (.lf 14653237 14653237) (.lf 15918501 15944305))) (.lf 21061853 21061853)) (.spT (.spC (.spT (.lf 14651335 14651335) (.lf 15918498 15945557)) (.spT (.lf 14649456 14649456) (.lf 15910729 15937788))) (.lf 21056387 21056387))) (.spC (.spT (.lf 26187979 26187979) (.lf 28712911 28761759)) (.spT (.lf 26181182 26181182) (.lf 28712911 28761759)))) (.spT (.spC (.spT (.spC (.spT (.lf 14647600 14647600) (.lf 15910729 15936537)) (.spT (.lf 14645766 14645766) (.lf 15910729 15936537))) (.lf 21051051 21051051)) (.spT (.spC (.spT (.lf 14643955 14643955) (.lf 15910725 15936533)) (.spT (.lf 14642166 14642166) (.lf 15902960 15928768))) (.lf 21045845 21045845))) (.spC (.spT (.lf 26174547 26174547) (.lf 28698891 28747732)) (.spT (.lf 26168074 26168074) (.lf 28698891 28747732)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14640400 14640400) (.lf 15902956 15928774)) (.spT (.lf 14638657 14638657) (.lf 15902956 15928774))) (.lf 21040768 21040768)) (.spT (.spC (.spT (.lf 14636936 14636936) (.lf 15902956 15928774)) (.spT (.lf 14635238 14635238) (.lf 15902956 15921009))) (.lf 21035822 21035822))) (.spC (.spT (.lf 26161763 26161763) (.lf 28684871 28733711)) (.spT (.lf 26155612 26155612) (.lf 28684871 28733711)))) (.spT (.spC (.spT (.spC (.spT (.lf 14633562 14633562) (.lf 15895191 15921014)) (.spT (.lf 14631909 14631909) (.lf 15895191 15921014))) (.lf 21031005 21031005)) (.spT (.spC (.spT (.lf 14630278 14630278) (.lf 15895191 15913252)) (.spT (.lf 14628670 14628670) (.lf 15895191 15913252))) (.lf 21026317 21026317))) (.spC (.spT (.lf 26149623 26149623) (.lf 28684864 28719698)) (.spT (.lf 26143794 26143794) (.lf 28670865 28719698))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14627084 14627084) (.lf 15895191 15913260)) (.spT (.lf 14625520 14625520) (.lf 15895191 15913260))) (.lf 21021758 21021758)) (.spT (.spC (.spT (.lf 14623979 14623979) (.lf 15887433 15905503)) (.spT (.lf 14622460 14622460) (.lf 15887433 15905503))) (.lf 21017328 21017328))) (.spC (.spT (.lf 26138125 26138125) (.lf 28670865 28705698)) (.spT (.lf 26132617 26132617) (.lf 28670865 28705698)))) (.spT (.spC (.spT (.spC (.spT (.lf 14620964 14620964) (.lf 15887430 15903010)) (.spT (.lf 14619490 14619490) (.lf 15887430 15903010))) (.lf 21013027 21013027)) (.spT (.spC (.spT (.lf 14618038 14618038) (.lf 15887430 15903010)) (.spT (.lf 14616609 14616609) (.lf 15879676 15903010))) (.lf 21008854 21008854))) (.spC (.spT (.lf 26127269 26127269) (.lf 28656872 28694199)) (.spT (.lf 26122081 26122081) (.lf 28656872 28694199)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14615202 14615202) (.lf 15879755 15895369)) (.spT (.lf 14613817 14613817) (.lf 15879755 15895369))) (.lf 21004809 21004809)) (.spT (.spC (.spT (.lf 14612455 14612455) (.lf 15879751 15895369)) (.spT (.lf 14611114 14611114) (.lf 15879751 15895369))) (.lf 21000893 21000893))) (.spC (.spT (.lf 26117052 26117052) (.lf 28643023 28680376)) (.spT (.lf 26112182 26112182) (.lf 28643023 28680376)))) (.spT (.spC (.spT (.spC (.spT (.lf 14609796 14609796) (.lf 15879751 15895369)) (.spT (.lf 14608501 14608501) (.lf 15872001 15887619))) (.lf 20997105 20997105)) (.spT (.spC (.spT (.lf 14607227 14607227) (.lf 15872001 15886371)) (.spT (.lf 14605976 14605976) (.lf 15872001 15886371))) (.lf 20993444 20993444))) (.spC (.spT (.lf 26107472 26107472) (.lf 28643016 28680362)) (.spT (.lf 26102920 26102920) (.lf 28629037 28666383))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14604747 14604747) (.lf 15871998 15887619)) (.spT (.lf 14603540 14603540) (.lf 15871998 15887619))) (.lf 20989911 20989911)) (.spT (.spC (.spT (.lf 14602355 14602355) (.lf 15871998 15886367)) (.spT (.lf 14601193 14601193) (.lf 15864251 15878621))) (.lf 20986505 20986505))) (.spC (.spT (.lf 26098527 26098527) (.lf 28629037 28666383)) (.spT (.lf 26094293 26094293) (.lf 28629037 28652404)))) (.spT (.spC (.spT (.spC (.spT (.lf 14600052 14600052) (.lf 15864255 15878629)) (.spT (.lf 14598934 14598934) (.lf 15864255 15878629))) (.lf 20983227 20983227)) (.spT (.spC (.spT (.lf 14597838 14597838) (.lf 15864255 15878629)) (.spT (.lf 14596764 14596764) (.lf 15864255 15878629))) (.lf 20980076 20980076))) (.spC (.spT (.lf 26090217 26090217) (.lf 28629037 28652404)) (.spT (.lf 26086299 26086299) (.lf 28615065 28638432)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14595712 14595712) (.lf 15864255 15878628)) (.spT (.lf 14594682 14594682) (.lf 15856513 15870886))) (.lf 20977052 20977052)) (.spT (.spC (.spT (.lf 14593674 14593674) (.lf 15856513 15870886)) (.spT (.lf 14592688 14592688) (.lf 15856513 15870886))) (.lf 20974155 20974155))) (.spC (.spT (.lf 26082539 26082539) (.lf 28615065 28638427)) (.spT (.lf 26078937 26078937) (.lf 28615065 28638427)))) (.spT (.spC (.spT (.spC (.spT (.lf 14591725 14591725) (.lf 15856513 15870886)) (.spT (.lf 14590783 14590783) (.lf 15856513 15870886))) (.lf 20971385 20971385)) (.spT (.spC (.spT (.lf 14589863 14589863) (.lf 15856513 15870886)) (.spT (.lf 14588966 14588966) (.lf 15856513 15870886))) (.lf 20968742 20968742))) (.spC (.spT (.lf 26075492 26075492) (.lf 28615065 28638427)) (.spT (.lf 26072206 26072206) (.lf 28601099 28624461))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14588090 14588090) (.lf 15856509 15868394)) (.spT (.lf 14587237 14587237) (.lf 15856509 15868394))) (.lf 20966225 20966225)) (.spT (.spC (.spT (.lf 14586405 14586405) (.lf 15848770 15860655)) (.spT (.lf 14585596 14585596) (.lf 15848770 15860655))) (.lf 20963835 20963835))) (.spC (.spT (.lf 26069076 26069076) (.lf 28601099 28626949)) (.spT (.lf 26066104 26066104) (.lf 28601099 28626949)))) (.spT (.spC (.spT (.spC (.spT (.lf 14584808 14584808) (.lf 15848770 15863148)) (.spT (.lf 14584042 14584042) (.lf 15848770 15863148))) (.lf 20961571 20961571)) (.spT (.spC (.spT (.lf 14583299 14583299) (.lf 15848770 15863148)) (.spT (.lf 14582577 14582577) (.lf 15848770 15855409))) (.lf 20959433 20959433))) (.spC (.spT (.lf 26063289 26063289) (.lf 28601092 28624454)) (.spT (.lf 26060631 26060631) (.lf 28587134 28610496)))))) = true) :=
  ⟨c4_B0b_sub_211, c4_B0b_sub_212, c4_B0b_sub_213, c4_B0b_sub_214⟩
