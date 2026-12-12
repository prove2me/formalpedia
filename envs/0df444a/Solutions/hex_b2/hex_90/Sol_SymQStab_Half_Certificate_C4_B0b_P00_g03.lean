-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:28:03.772331+00:00
-- url     : https://prove2.me/submissions/7a43f7d5-6258-4e38-8b69-ec320e1cdb0e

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

theorem c4_B0b_sub_16 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1119531752 1652962906) (.spT (.lf 1038312060 1467500315) (.lf 1135931143 1667175711))) (.lf 1314679488 2084342113)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0b_sub_18_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16039465 16039465) (.lf 17940135 18287278)) (.spT (.lf 15989532 15989532) (.lf 17896379 18243522))) (.spT (.lf 15915370 15915370) (.lf 17818026 18165169))) (.lf 26347530 26347530)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15817838 15817838) (.lf 17731159 18060542)) (.spT (.lf 15721818 15721818) (.lf 17636109 17974133))) (.lf 26164536 26164536)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15627274 15627274) (.lf 17542558 17872728)) (.spT (.lf 15534172 15534172) (.lf 17457068 17787238))) (.lf 25987518 25987518)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15442480 15442480) (.lf 17364032 17692514)) (.spT (.lf 15352165 15352165) (.lf 17279412 17607894))) (.lf 25816199 25816199)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15263197 15263197) (.lf 17179489 17508849)) (.spT (.lf 15175545 15175545) (.lf 17104287 17425291))) (.lf 25650322 25650322)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15089180 15089180) (.lf 17012633 17340717)) (.spT (.lf 15004074 15004074) (.lf 16929726 17249519))) (.lf 25489642 25489642)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14920199 14920199) (.lf 16855701 17176376)) (.spT (.lf 14837530 14837530) (.lf 16773798 17086283))) (.lf 25333932 25333932)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14756039 14756039) (.lf 16700205 17011408)) (.spT (.lf 14675702 14675702) (.lf 16618899 16930102))) (.lf 25182974 25182974)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p8 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14596494 14596494) (.lf 16547203 16843666)) (.spT (.lf 14518391 14518391) (.lf 16466877 16771372))) (.lf 25036567 25036567)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p9 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14441371 14441371) (.lf 16386609 16691869)) (.spT (.lf 14365411 14365411) (.lf 16314843 16612129))) (.lf 24894517 24894517)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p10 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14290489 14290489) (.lf 16243292 16539287)) (.spT (.lf 14216584 14216584) (.lf 16172014 16475929))) (.lf 24756643 24756643)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p11 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14143675 14143675) (.lf 16100571 16395261)) (.spT (.lf 14071742 14071742) (.lf 16030092 16324782))) (.lf 24622774 24622774)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p12 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14000766 14000766) (.lf 15959958 16249524)) (.spT (.lf 13930727 13930727) (.lf 15897736 16187302))) (.lf 24492748 24492748)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p13 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13861608 13861608) (.lf 15842346 16122979)) (.spT (.lf 13793389 13793389) (.lf 15765441 16046074))) (.lf 24366412 24366412)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p14 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13726054 13726054) (.lf 15696371 15983195)) (.spT (.lf 13659585 13659585) (.lf 15619953 15906776))) (.lf 24243618 24243618)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_18_p15 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13593965 13593965) (.lf 15566683 15844392)) (.spT (.lf 13529179 13529179) (.lf 15498308 15776017))) (.lf 24124230 24124230)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_18 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16039465 16039465) (.lf 17940135 18287278)) (.spT (.lf 15989532 15989532) (.lf 17896379 18243522))) (.spT (.lf 15915370 15915370) (.lf 17818026 18165169))) (.lf 26347530 26347530)) (.spT (.spC (.spT (.lf 15817838 15817838) (.lf 17731159 18060542)) (.spT (.lf 15721818 15721818) (.lf 17636109 17974133))) (.lf 26164536 26164536))) (.spC (.spT (.spC (.spT (.lf 15627274 15627274) (.lf 17542558 17872728)) (.spT (.lf 15534172 15534172) (.lf 17457068 17787238))) (.lf 25987518 25987518)) (.spT (.spC (.spT (.lf 15442480 15442480) (.lf 17364032 17692514)) (.spT (.lf 15352165 15352165) (.lf 17279412 17607894))) (.lf 25816199 25816199)))) (.spC (.spC (.spT (.spC (.spT (.lf 15263197 15263197) (.lf 17179489 17508849)) (.spT (.lf 15175545 15175545) (.lf 17104287 17425291))) (.lf 25650322 25650322)) (.spT (.spC (.spT (.lf 15089180 15089180) (.lf 17012633 17340717)) (.spT (.lf 15004074 15004074) (.lf 16929726 17249519))) (.lf 25489642 25489642))) (.spC (.spT (.spC (.spT (.lf 14920199 14920199) (.lf 16855701 17176376)) (.spT (.lf 14837530 14837530) (.lf 16773798 17086283))) (.lf 25333932 25333932)) (.spT (.spC (.spT (.lf 14756039 14756039) (.lf 16700205 17011408)) (.spT (.lf 14675702 14675702) (.lf 16618899 16930102))) (.lf 25182974 25182974))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14596494 14596494) (.lf 16547203 16843666)) (.spT (.lf 14518391 14518391) (.lf 16466877 16771372))) (.lf 25036567 25036567)) (.spT (.spC (.spT (.lf 14441371 14441371) (.lf 16386609 16691869)) (.spT (.lf 14365411 14365411) (.lf 16314843 16612129))) (.lf 24894517 24894517))) (.spC (.spT (.spC (.spT (.lf 14290489 14290489) (.lf 16243292 16539287)) (.spT (.lf 14216584 14216584) (.lf 16172014 16475929))) (.lf 24756643 24756643)) (.spT (.spC (.spT (.lf 14143675 14143675) (.lf 16100571 16395261)) (.spT (.lf 14071742 14071742) (.lf 16030092 16324782))) (.lf 24622774 24622774)))) (.spC (.spC (.spT (.spC (.spT (.lf 14000766 14000766) (.lf 15959958 16249524)) (.spT (.lf 13930727 13930727) (.lf 15897736 16187302))) (.lf 24492748 24492748)) (.spT (.spC (.spT (.lf 13861608 13861608) (.lf 15842346 16122979)) (.spT (.lf 13793389 13793389) (.lf 15765441 16046074))) (.lf 24366412 24366412))) (.spC (.spT (.spC (.spT (.lf 13726054 13726054) (.lf 15696371 15983195)) (.spT (.lf 13659585 13659585) (.lf 15619953 15906776))) (.lf 24243618 24243618)) (.spT (.spC (.spT (.lf 13593965 13593965) (.lf 15566683 15844392)) (.spT (.lf 13529179 13529179) (.lf 15498308 15776017))) (.lf 24124230 24124230)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩) (by decide +kernel) c4_B0b_sub_18_p0 c4_B0b_sub_18_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩) (by decide +kernel) c4_B0b_sub_18_p2 c4_B0b_sub_18_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩) (by decide +kernel) c4_B0b_sub_18_p4 c4_B0b_sub_18_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩) (by decide +kernel) c4_B0b_sub_18_p6 c4_B0b_sub_18_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩) (by decide +kernel) c4_B0b_sub_18_p8 c4_B0b_sub_18_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩) (by decide +kernel) c4_B0b_sub_18_p10 c4_B0b_sub_18_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩) (by decide +kernel) c4_B0b_sub_18_p12 c4_B0b_sub_18_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩) (by decide +kernel) c4_B0b_sub_18_p14 c4_B0b_sub_18_p15))))

private theorem c4_B0b_sub_19_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13465211 13465211) (.lf 15439316 15717201)) (.spT (.lf 13402044 13402044) (.lf 15379211 15657097))) (.lf 24008117 24008117)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13339665 13339665) (.lf 15326708 15597615)) (.spT (.lf 13278058 13278058) (.lf 15252016 15537862))) (.lf 23895153 23895153)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13217209 13217209) (.lf 15199260 15466691)) (.spT (.lf 13157105 13157105) (.lf 15140062 15414892))) (.lf 23785222 23785222)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13097730 13097730) (.lf 15087471 15359513)) (.spT (.lf 13039074 13039074) (.lf 15028708 15300749))) (.lf 23678210 23678210)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12981121 12981121) (.lf 14970304 15235676)) (.spT (.lf 12923860 12923860) (.lf 14911884 15184558))) (.lf 23574011 23574011)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12867278 12867278) (.lf 14866134 15124956)) (.spT (.lf 12811364 12811364) (.lf 14808345 15067167))) (.lf 23472523 23472523)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12756105 12756105) (.lf 14757828 15017044)) (.spT (.lf 12701491 12701491) (.lf 14707509 14966725))) (.lf 23373649 23373649)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12647509 12647509) (.lf 14650211 14905794)) (.spT (.lf 12594148 12594148) (.lf 14592984 14848566))) (.lf 23277297 23277297)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p8 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12541400 12541400) (.lf 14548772 14800357)) (.spT (.lf 12489251 12489251) (.lf 14499239 14750823))) (.spC (.lf 22982520 23408795) (.lf 22982520 23408795))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p9 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12437693 12437693) (.lf 14449705 14699695)) (.spT (.lf 12386716 12386716) (.lf 14393371 14650402))) (.spC (.lf 22870519 23360143) (.lf 22870519 23360143))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p10 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12336310 12336310) (.lf 14351215 14599257)) (.spT (.lf 12286464 12286464) (.lf 14302163 14550205))) (.spC (.lf 22758998 23247911) (.lf 22758998 23247911))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p11 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12237171 12237171) (.lf 14253452 14494987)) (.spT (.lf 12188420 12188420) (.lf 14197666 14453148))) (.spC (.lf 22648194 23136402) (.lf 22648194 23136402))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p12 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12140203 12140203) (.lf 14156335 14405219)) (.spT (.lf 12092511 12092511) (.lf 14114698 14356643))) (.spC (.lf 22537984 23025400) (.lf 22537984 23025400))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p13 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12045335 12045335) (.lf 14062863 14313291)) (.spT (.lf 11998668 11998668) (.lf 16290024 16290024))) (.spC (.spT (.lf 20623487 20623487) (.lf 22548962 22986294)) (.spT (.lf 20581379 20581379) (.lf 22504878 22942210)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p14 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11952501 11952501) (.lf 16246133 16246133)) (.spT (.lf 11906826 11906826) (.lf 16202730 16202730))) (.spC (.spT (.lf 20539764 20539764) (.lf 22472082 22908785)) (.spT (.lf 20498634 20498634) (.lf 22439180 22864915)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_19_p15 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11861635 11861635) (.lf 16159808 16159808)) (.spT (.lf 11816920 11816920) (.lf 16117360 16117360))) (.spC (.spT (.lf 20457982 20457982) (.lf 22395396 22835850)) (.spT (.lf 20417800 20417800) (.lf 22351698 22781227)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_19 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13465211 13465211) (.lf 15439316 15717201)) (.spT (.lf 13402044 13402044) (.lf 15379211 15657097))) (.lf 24008117 24008117)) (.spT (.spC (.spT (.lf 13339665 13339665) (.lf 15326708 15597615)) (.spT (.lf 13278058 13278058) (.lf 15252016 15537862))) (.lf 23895153 23895153))) (.spC (.spT (.spC (.spT (.lf 13217209 13217209) (.lf 15199260 15466691)) (.spT (.lf 13157105 13157105) (.lf 15140062 15414892))) (.lf 23785222 23785222)) (.spT (.spC (.spT (.lf 13097730 13097730) (.lf 15087471 15359513)) (.spT (.lf 13039074 13039074) (.lf 15028708 15300749))) (.lf 23678210 23678210)))) (.spC (.spC (.spT (.spC (.spT (.lf 12981121 12981121) (.lf 14970304 15235676)) (.spT (.lf 12923860 12923860) (.lf 14911884 15184558))) (.lf 23574011 23574011)) (.spT (.spC (.spT (.lf 12867278 12867278) (.lf 14866134 15124956)) (.spT (.lf 12811364 12811364) (.lf 14808345 15067167))) (.lf 23472523 23472523))) (.spC (.spT (.spC (.spT (.lf 12756105 12756105) (.lf 14757828 15017044)) (.spT (.lf 12701491 12701491) (.lf 14707509 14966725))) (.lf 23373649 23373649)) (.spT (.spC (.spT (.lf 12647509 12647509) (.lf 14650211 14905794)) (.spT (.lf 12594148 12594148) (.lf 14592984 14848566))) (.lf 23277297 23277297))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12541400 12541400) (.lf 14548772 14800357)) (.spT (.lf 12489251 12489251) (.lf 14499239 14750823))) (.spC (.lf 22982520 23408795) (.lf 22982520 23408795))) (.spT (.spC (.spT (.lf 12437693 12437693) (.lf 14449705 14699695)) (.spT (.lf 12386716 12386716) (.lf 14393371 14650402))) (.spC (.lf 22870519 23360143) (.lf 22870519 23360143)))) (.spC (.spT (.spC (.spT (.lf 12336310 12336310) (.lf 14351215 14599257)) (.spT (.lf 12286464 12286464) (.lf 14302163 14550205))) (.spC (.lf 22758998 23247911) (.lf 22758998 23247911))) (.spT (.spC (.spT (.lf 12237171 12237171) (.lf 14253452 14494987)) (.spT (.lf 12188420 12188420) (.lf 14197666 14453148))) (.spC (.lf 22648194 23136402) (.lf 22648194 23136402))))) (.spC (.spC (.spT (.spC (.spT (.lf 12140203 12140203) (.lf 14156335 14405219)) (.spT (.lf 12092511 12092511) (.lf 14114698 14356643))) (.spC (.lf 22537984 23025400) (.lf 22537984 23025400))) (.spT (.spC (.spT (.lf 12045335 12045335) (.lf 14062863 14313291)) (.spT (.lf 11998668 11998668) (.lf 16290024 16290024))) (.spC (.spT (.lf 20623487 20623487) (.lf 22548962 22986294)) (.spT (.lf 20581379 20581379) (.lf 22504878 22942210))))) (.spC (.spT (.spC (.spT (.lf 11952501 11952501) (.lf 16246133 16246133)) (.spT (.lf 11906826 11906826) (.lf 16202730 16202730))) (.spC (.spT (.lf 20539764 20539764) (.lf 22472082 22908785)) (.spT (.lf 20498634 20498634) (.lf 22439180 22864915)))) (.spT (.spC (.spT (.lf 11861635 11861635) (.lf 16159808 16159808)) (.spT (.lf 11816920 11816920) (.lf 16117360 16117360))) (.spC (.spT (.lf 20457982 20457982) (.lf 22395396 22835850)) (.spT (.lf 20417800 20417800) (.lf 22351698 22781227)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩) (by decide +kernel) c4_B0b_sub_19_p0 c4_B0b_sub_19_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩) (by decide +kernel) c4_B0b_sub_19_p2 c4_B0b_sub_19_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩) (by decide +kernel) c4_B0b_sub_19_p4 c4_B0b_sub_19_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩) (by decide +kernel) c4_B0b_sub_19_p6 c4_B0b_sub_19_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩) (by decide +kernel) c4_B0b_sub_19_p8 c4_B0b_sub_19_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩) (by decide +kernel) c4_B0b_sub_19_p10 c4_B0b_sub_19_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩) (by decide +kernel) c4_B0b_sub_19_p12 c4_B0b_sub_19_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩) (by decide +kernel) c4_B0b_sub_19_p14 c4_B0b_sub_19_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1119531752 1652962906) (.spT (.lf 1038312060 1467500315) (.lf 1135931143 1667175711))) (.lf 1314679488 2084342113)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16039465 16039465) (.lf 17940135 18287278)) (.spT (.lf 15989532 15989532) (.lf 17896379 18243522))) (.spT (.lf 15915370 15915370) (.lf 17818026 18165169))) (.lf 26347530 26347530)) (.spT (.spC (.spT (.lf 15817838 15817838) (.lf 17731159 18060542)) (.spT (.lf 15721818 15721818) (.lf 17636109 17974133))) (.lf 26164536 26164536))) (.spC (.spT (.spC (.spT (.lf 15627274 15627274) (.lf 17542558 17872728)) (.spT (.lf 15534172 15534172) (.lf 17457068 17787238))) (.lf 25987518 25987518)) (.spT (.spC (.spT (.lf 15442480 15442480) (.lf 17364032 17692514)) (.spT (.lf 15352165 15352165) (.lf 17279412 17607894))) (.lf 25816199 25816199)))) (.spC (.spC (.spT (.spC (.spT (.lf 15263197 15263197) (.lf 17179489 17508849)) (.spT (.lf 15175545 15175545) (.lf 17104287 17425291))) (.lf 25650322 25650322)) (.spT (.spC (.spT (.lf 15089180 15089180) (.lf 17012633 17340717)) (.spT (.lf 15004074 15004074) (.lf 16929726 17249519))) (.lf 25489642 25489642))) (.spC (.spT (.spC (.spT (.lf 14920199 14920199) (.lf 16855701 17176376)) (.spT (.lf 14837530 14837530) (.lf 16773798 17086283))) (.lf 25333932 25333932)) (.spT (.spC (.spT (.lf 14756039 14756039) (.lf 16700205 17011408)) (.spT (.lf 14675702 14675702) (.lf 16618899 16930102))) (.lf 25182974 25182974))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14596494 14596494) (.lf 16547203 16843666)) (.spT (.lf 14518391 14518391) (.lf 16466877 16771372))) (.lf 25036567 25036567)) (.spT (.spC (.spT (.lf 14441371 14441371) (.lf 16386609 16691869)) (.spT (.lf 14365411 14365411) (.lf 16314843 16612129))) (.lf 24894517 24894517))) (.spC (.spT (.spC (.spT (.lf 14290489 14290489) (.lf 16243292 16539287)) (.spT (.lf 14216584 14216584) (.lf 16172014 16475929))) (.lf 24756643 24756643)) (.spT (.spC (.spT (.lf 14143675 14143675) (.lf 16100571 16395261)) (.spT (.lf 14071742 14071742) (.lf 16030092 16324782))) (.lf 24622774 24622774)))) (.spC (.spC (.spT (.spC (.spT (.lf 14000766 14000766) (.lf 15959958 16249524)) (.spT (.lf 13930727 13930727) (.lf 15897736 16187302))) (.lf 24492748 24492748)) (.spT (.spC (.spT (.lf 13861608 13861608) (.lf 15842346 16122979)) (.spT (.lf 13793389 13793389) (.lf 15765441 16046074))) (.lf 24366412 24366412))) (.spC (.spT (.spC (.spT (.lf 13726054 13726054) (.lf 15696371 15983195)) (.spT (.lf 13659585 13659585) (.lf 15619953 15906776))) (.lf 24243618 24243618)) (.spT (.spC (.spT (.lf 13593965 13593965) (.lf 15566683 15844392)) (.spT (.lf 13529179 13529179) (.lf 15498308 15776017))) (.lf 24124230 24124230)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13465211 13465211) (.lf 15439316 15717201)) (.spT (.lf 13402044 13402044) (.lf 15379211 15657097))) (.lf 24008117 24008117)) (.spT (.spC (.spT (.lf 13339665 13339665) (.lf 15326708 15597615)) (.spT (.lf 13278058 13278058) (.lf 15252016 15537862))) (.lf 23895153 23895153))) (.spC (.spT (.spC (.spT (.lf 13217209 13217209) (.lf 15199260 15466691)) (.spT (.lf 13157105 13157105) (.lf 15140062 15414892))) (.lf 23785222 23785222)) (.spT (.spC (.spT (.lf 13097730 13097730) (.lf 15087471 15359513)) (.spT (.lf 13039074 13039074) (.lf 15028708 15300749))) (.lf 23678210 23678210)))) (.spC (.spC (.spT (.spC (.spT (.lf 12981121 12981121) (.lf 14970304 15235676)) (.spT (.lf 12923860 12923860) (.lf 14911884 15184558))) (.lf 23574011 23574011)) (.spT (.spC (.spT (.lf 12867278 12867278) (.lf 14866134 15124956)) (.spT (.lf 12811364 12811364) (.lf 14808345 15067167))) (.lf 23472523 23472523))) (.spC (.spT (.spC (.spT (.lf 12756105 12756105) (.lf 14757828 15017044)) (.spT (.lf 12701491 12701491) (.lf 14707509 14966725))) (.lf 23373649 23373649)) (.spT (.spC (.spT (.lf 12647509 12647509) (.lf 14650211 14905794)) (.spT (.lf 12594148 12594148) (.lf 14592984 14848566))) (.lf 23277297 23277297))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12541400 12541400) (.lf 14548772 14800357)) (.spT (.lf 12489251 12489251) (.lf 14499239 14750823))) (.spC (.lf 22982520 23408795) (.lf 22982520 23408795))) (.spT (.spC (.spT (.lf 12437693 12437693) (.lf 14449705 14699695)) (.spT (.lf 12386716 12386716) (.lf 14393371 14650402))) (.spC (.lf 22870519 23360143) (.lf 22870519 23360143)))) (.spC (.spT (.spC (.spT (.lf 12336310 12336310) (.lf 14351215 14599257)) (.spT (.lf 12286464 12286464) (.lf 14302163 14550205))) (.spC (.lf 22758998 23247911) (.lf 22758998 23247911))) (.spT (.spC (.spT (.lf 12237171 12237171) (.lf 14253452 14494987)) (.spT (.lf 12188420 12188420) (.lf 14197666 14453148))) (.spC (.lf 22648194 23136402) (.lf 22648194 23136402))))) (.spC (.spC (.spT (.spC (.spT (.lf 12140203 12140203) (.lf 14156335 14405219)) (.spT (.lf 12092511 12092511) (.lf 14114698 14356643))) (.spC (.lf 22537984 23025400) (.lf 22537984 23025400))) (.spT (.spC (.spT (.lf 12045335 12045335) (.lf 14062863 14313291)) (.spT (.lf 11998668 11998668) (.lf 16290024 16290024))) (.spC (.spT (.lf 20623487 20623487) (.lf 22548962 22986294)) (.spT (.lf 20581379 20581379) (.lf 22504878 22942210))))) (.spC (.spT (.spC (.spT (.lf 11952501 11952501) (.lf 16246133 16246133)) (.spT (.lf 11906826 11906826) (.lf 16202730 16202730))) (.spC (.spT (.lf 20539764 20539764) (.lf 22472082 22908785)) (.spT (.lf 20498634 20498634) (.lf 22439180 22864915)))) (.spT (.spC (.spT (.lf 11861635 11861635) (.lf 16159808 16159808)) (.spT (.lf 11816920 11816920) (.lf 16117360 16117360))) (.spC (.spT (.lf 20457982 20457982) (.lf 22395396 22835850)) (.spT (.lf 20417800 20417800) (.lf 22351698 22781227)))))))) = true) :=
  ⟨c4_B0b_sub_16, c4_B0b_bot_s0_2, c4_B0b_sub_18, c4_B0b_sub_19⟩
