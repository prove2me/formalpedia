-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:28:40.390955+00:00
-- url     : https://prove2.me/submissions/0fa82210-4987-4db4-95af-4771e4e27a79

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

private theorem c4_B6_sub_105_p0 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17463354 18923231) (.lf 20229044 21925980)) (.spT (.lf 17454806 18894996) (.lf 20219142 21896275))) (.lf 31376267 34042480)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p1 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17446317 18878974) (.lf 20209308 21878794)) (.spT (.lf 17437777 18860659) (.lf 20199416 21859010))) (.lf 31345656 33973580)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p2 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17428473 18834788) (.lf 20188638 21831539)) (.spT (.lf 17419963 18806678) (.lf 20178781 21801966))) (.lf 31315045 33904657)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p3 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17412259 18793145) (.lf 20169856 21787108)) (.spT (.lf 17403736 18764992) (.lf 20159983 21757490))) (.lf 31334760 33848411)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p4 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17394537 18746462) (.lf 20149327 21737378)) (.spT (.lf 17394537 18726785) (.lf 20149327 21717701))) (.lf 31304317 33767310)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p5 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17386047 18700627) (.lf 20139494 21690083)) (.spT (.lf 17377558 18682419) (.lf 20129660 21670416))) (.lf 31238816 33714144)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p6 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17369069 18657508) (.lf 20119826 21644045)) (.spT (.lf 17360588 18639318) (.lf 20110002 21624396))) (.lf 31258483 33595312)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p7 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17352115 18613388) (.lf 20100187 21597010)) (.spT (.lf 17352115 18593759) (.lf 20100187 21577381))) (.lf 31227972 33526797)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p8 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17343522 18567375) (.lf 20090234 21549519)) (.spT (.lf 17335053 18549212) (.lf 20080424 21529900))) (.lf 31162407 33423298)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p9 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17257425 18522641) (.lf 20081368 21503469)) (.spT (.lf 17318905 18505908) (.lf 20061718 21483820))) (.lf 31182027 33404951)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p10 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17318955 18491113) (.lf 20061776 21469033)) (.spT (.lf 17302009 18464582) (.lf 20042146 21439588))) (.lf 31201608 33349088)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p11 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17232170 18445460) (.lf 20051980 21421926)) (.spT (.lf 17215309 18418942) (.lf 20032360 21392495))) (.lf 31086416 33246202)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p12 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17293635 18411341) (.lf 20032446 21384907)) (.spT (.lf 17215383 18391740) (.lf 20032446 21365306))) (.lf 31155991 33178063)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p13 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17213539 18371530) (.lf 20030300 21344778)) (.spT (.lf 17274946 18354922) (.lf 20010797 21325274))) (.lf 31056132 33128134)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p14 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17198579 18329960) (.lf 20012892 21300624)) (.spT (.lf 17181751 18313285) (.lf 19993310 21281042))) (.lf 31125580 33072478)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_105_p15 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17181772 18295643) (.lf 19993334 21263403)) (.spT (.lf 17173362 18267737) (.lf 19983548 21234045))) (.lf 31110382 33019723)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_105 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17463354 18923231) (.lf 20229044 21925980)) (.spT (.lf 17454806 18894996) (.lf 20219142 21896275))) (.lf 31376267 34042480)) (.spT (.spC (.spT (.lf 17446317 18878974) (.lf 20209308 21878794)) (.spT (.lf 17437777 18860659) (.lf 20199416 21859010))) (.lf 31345656 33973580))) (.spC (.spT (.spC (.spT (.lf 17428473 18834788) (.lf 20188638 21831539)) (.spT (.lf 17419963 18806678) (.lf 20178781 21801966))) (.lf 31315045 33904657)) (.spT (.spC (.spT (.lf 17412259 18793145) (.lf 20169856 21787108)) (.spT (.lf 17403736 18764992) (.lf 20159983 21757490))) (.lf 31334760 33848411)))) (.spC (.spC (.spT (.spC (.spT (.lf 17394537 18746462) (.lf 20149327 21737378)) (.spT (.lf 17394537 18726785) (.lf 20149327 21717701))) (.lf 31304317 33767310)) (.spT (.spC (.spT (.lf 17386047 18700627) (.lf 20139494 21690083)) (.spT (.lf 17377558 18682419) (.lf 20129660 21670416))) (.lf 31238816 33714144))) (.spC (.spT (.spC (.spT (.lf 17369069 18657508) (.lf 20119826 21644045)) (.spT (.lf 17360588 18639318) (.lf 20110002 21624396))) (.lf 31258483 33595312)) (.spT (.spC (.spT (.lf 17352115 18613388) (.lf 20100187 21597010)) (.spT (.lf 17352115 18593759) (.lf 20100187 21577381))) (.lf 31227972 33526797))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17343522 18567375) (.lf 20090234 21549519)) (.spT (.lf 17335053 18549212) (.lf 20080424 21529900))) (.lf 31162407 33423298)) (.spT (.spC (.spT (.lf 17257425 18522641) (.lf 20081368 21503469)) (.spT (.lf 17318905 18505908) (.lf 20061718 21483820))) (.lf 31182027 33404951))) (.spC (.spT (.spC (.spT (.lf 17318955 18491113) (.lf 20061776 21469033)) (.spT (.lf 17302009 18464582) (.lf 20042146 21439588))) (.lf 31201608 33349088)) (.spT (.spC (.spT (.lf 17232170 18445460) (.lf 20051980 21421926)) (.spT (.lf 17215309 18418942) (.lf 20032360 21392495))) (.lf 31086416 33246202)))) (.spC (.spC (.spT (.spC (.spT (.lf 17293635 18411341) (.lf 20032446 21384907)) (.spT (.lf 17215383 18391740) (.lf 20032446 21365306))) (.lf 31155991 33178063)) (.spT (.spC (.spT (.lf 17213539 18371530) (.lf 20030300 21344778)) (.spT (.lf 17274946 18354922) (.lf 20010797 21325274))) (.lf 31056132 33128134))) (.spC (.spT (.spC (.spT (.lf 17198579 18329960) (.lf 20012892 21300624)) (.spT (.lf 17181751 18313285) (.lf 19993310 21281042))) (.lf 31125580 33072478)) (.spT (.spC (.spT (.lf 17181772 18295643) (.lf 19993334 21263403)) (.spT (.lf 17173362 18267737) (.lf 19983548 21234045))) (.lf 31110382 33019723)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B6_sub_105_p0 c4_B6_sub_105_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B6_sub_105_p2 c4_B6_sub_105_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B6_sub_105_p4 c4_B6_sub_105_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B6_sub_105_p6 c4_B6_sub_105_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B6_sub_105_p8 c4_B6_sub_105_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B6_sub_105_p10 c4_B6_sub_105_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B6_sub_105_p12 c4_B6_sub_105_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B6_sub_105_p14 c4_B6_sub_105_p15))))

private theorem c4_B6_sub_106_p0 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17180213 18259265) (.lf 19991521 21226756)) (.spT (.lf 17171849 18241244) (.lf 19981788 21207290))) (.lf 31095672 32967833)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p1 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17171824 18213743) (.lf 19981759 21179785)) (.spT (.lf 17163464 18205459) (.lf 19972031 21170057))) (.lf 31080488 32915129)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p2 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17165286 18187599) (.lf 19974151 21152512)) (.spT (.lf 17148490 18170956) (.lf 19954607 21132968))) (.lf 30965759 32862490)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p3 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17140121 18145034) (.lf 19944868 21105600)) (.spT (.lf 17218031 18203409) (.lf 19944868 21086066))) (.lf 30950646 32809863)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p4 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17226475 18187023) (.lf 19954650 21071093)) (.spT (.lf 17209619 18170320) (.lf 19935125 21051568))) (.lf 31034997 32769638)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p5 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17138322 18083196) (.lf 19942775 21043451)) (.spT (.lf 17138322 18063777) (.lf 19942775 21024033))) (.lf 31019851 32717063)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p6 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17201241 18118865) (.lf 19925419 20998711)) (.spT (.lf 17192821 18100769) (.lf 19915666 20979205))) (.lf 31004704 32664487)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p7 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17115026 18082991) (.lf 19915666 20961427)) (.spT (.lf 17115026 18063485) (.lf 19915666 20941921))) (.lf 30905330 32527829)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p8 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17184459 18057156) (.lf 19905980 20934192)) (.spT (.lf 17106701 18037660) (.lf 19905980 20914696))) (.lf 30890299 32475472)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p9 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17115095 18021320) (.lf 19915747 20899768)) (.spT (.lf 17098349 18004649) (.lf 19896260 20880281))) (.lf 30875216 32435412)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p10 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17098353 17986917) (.lf 19896265 20862549)) (.spT (.lf 17176072 17967430) (.lf 19896265 20843062))) (.lf 30875223 32398197)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p11 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17098373 17959574) (.lf 19896289 20835209)) (.spT (.lf 17090004 17941504) (.lf 19886550 20815732))) (.lf 30860147 32345746)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p12 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17174286 17922650) (.lf 19894196 20797983)) (.spT (.lf 17165921 17904670) (.lf 19884506 20778602))) (.lf 30860132 32308515)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p13 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17159299 17890775) (.lf 19876835 20763599)) (.spT (.lf 17159299 17871307) (.lf 19876835 20744131))) (.lf 30944252 32268513)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p14 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17157543 17873272) (.lf 19874801 20745802)) (.spT (.lf 17088231 17852501) (.lf 19884487 20726431))) (.lf 30845071 32231345)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_106_p15 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17088210 17837499) (.lf 19884463 20711426)) (.spT (.lf 17088210 17818138) (.lf 19884463 20692064))) (.lf 30929149 32191363)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_106 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17180213 18259265) (.lf 19991521 21226756)) (.spT (.lf 17171849 18241244) (.lf 19981788 21207290))) (.lf 31095672 32967833)) (.spT (.spC (.spT (.lf 17171824 18213743) (.lf 19981759 21179785)) (.spT (.lf 17163464 18205459) (.lf 19972031 21170057))) (.lf 31080488 32915129))) (.spC (.spT (.spC (.spT (.lf 17165286 18187599) (.lf 19974151 21152512)) (.spT (.lf 17148490 18170956) (.lf 19954607 21132968))) (.lf 30965759 32862490)) (.spT (.spC (.spT (.lf 17140121 18145034) (.lf 19944868 21105600)) (.spT (.lf 17218031 18203409) (.lf 19944868 21086066))) (.lf 30950646 32809863)))) (.spC (.spC (.spT (.spC (.spT (.lf 17226475 18187023) (.lf 19954650 21071093)) (.spT (.lf 17209619 18170320) (.lf 19935125 21051568))) (.lf 31034997 32769638)) (.spT (.spC (.spT (.lf 17138322 18083196) (.lf 19942775 21043451)) (.spT (.lf 17138322 18063777) (.lf 19942775 21024033))) (.lf 31019851 32717063))) (.spC (.spT (.spC (.spT (.lf 17201241 18118865) (.lf 19925419 20998711)) (.spT (.lf 17192821 18100769) (.lf 19915666 20979205))) (.lf 31004704 32664487)) (.spT (.spC (.spT (.lf 17115026 18082991) (.lf 19915666 20961427)) (.spT (.lf 17115026 18063485) (.lf 19915666 20941921))) (.lf 30905330 32527829))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17184459 18057156) (.lf 19905980 20934192)) (.spT (.lf 17106701 18037660) (.lf 19905980 20914696))) (.lf 30890299 32475472)) (.spT (.spC (.spT (.lf 17115095 18021320) (.lf 19915747 20899768)) (.spT (.lf 17098349 18004649) (.lf 19896260 20880281))) (.lf 30875216 32435412))) (.spC (.spT (.spC (.spT (.lf 17098353 17986917) (.lf 19896265 20862549)) (.spT (.lf 17176072 17967430) (.lf 19896265 20843062))) (.lf 30875223 32398197)) (.spT (.spC (.spT (.lf 17098373 17959574) (.lf 19896289 20835209)) (.spT (.lf 17090004 17941504) (.lf 19886550 20815732))) (.lf 30860147 32345746)))) (.spC (.spC (.spT (.spC (.spT (.lf 17174286 17922650) (.lf 19894196 20797983)) (.spT (.lf 17165921 17904670) (.lf 19884506 20778602))) (.lf 30860132 32308515)) (.spT (.spC (.spT (.lf 17159299 17890775) (.lf 19876835 20763599)) (.spT (.lf 17159299 17871307) (.lf 19876835 20744131))) (.lf 30944252 32268513))) (.spC (.spT (.spC (.spT (.lf 17157543 17873272) (.lf 19874801 20745802)) (.spT (.lf 17088231 17852501) (.lf 19884487 20726431))) (.lf 30845071 32231345)) (.spT (.spC (.spT (.lf 17088210 17837499) (.lf 19884463 20711426)) (.spT (.lf 17088210 17818138) (.lf 19884463 20692064))) (.lf 30929149 32191363)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B6_sub_106_p0 c4_B6_sub_106_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B6_sub_106_p2 c4_B6_sub_106_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B6_sub_106_p4 c4_B6_sub_106_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B6_sub_106_p6 c4_B6_sub_106_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B6_sub_106_p8 c4_B6_sub_106_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B6_sub_106_p10 c4_B6_sub_106_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B6_sub_106_p12 c4_B6_sub_106_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B6_sub_106_p14 c4_B6_sub_106_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17463354 18923231) (.lf 20229044 21925980)) (.spT (.lf 17454806 18894996) (.lf 20219142 21896275))) (.lf 31376267 34042480)) (.spT (.spC (.spT (.lf 17446317 18878974) (.lf 20209308 21878794)) (.spT (.lf 17437777 18860659) (.lf 20199416 21859010))) (.lf 31345656 33973580))) (.spC (.spT (.spC (.spT (.lf 17428473 18834788) (.lf 20188638 21831539)) (.spT (.lf 17419963 18806678) (.lf 20178781 21801966))) (.lf 31315045 33904657)) (.spT (.spC (.spT (.lf 17412259 18793145) (.lf 20169856 21787108)) (.spT (.lf 17403736 18764992) (.lf 20159983 21757490))) (.lf 31334760 33848411)))) (.spC (.spC (.spT (.spC (.spT (.lf 17394537 18746462) (.lf 20149327 21737378)) (.spT (.lf 17394537 18726785) (.lf 20149327 21717701))) (.lf 31304317 33767310)) (.spT (.spC (.spT (.lf 17386047 18700627) (.lf 20139494 21690083)) (.spT (.lf 17377558 18682419) (.lf 20129660 21670416))) (.lf 31238816 33714144))) (.spC (.spT (.spC (.spT (.lf 17369069 18657508) (.lf 20119826 21644045)) (.spT (.lf 17360588 18639318) (.lf 20110002 21624396))) (.lf 31258483 33595312)) (.spT (.spC (.spT (.lf 17352115 18613388) (.lf 20100187 21597010)) (.spT (.lf 17352115 18593759) (.lf 20100187 21577381))) (.lf 31227972 33526797))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17343522 18567375) (.lf 20090234 21549519)) (.spT (.lf 17335053 18549212) (.lf 20080424 21529900))) (.lf 31162407 33423298)) (.spT (.spC (.spT (.lf 17257425 18522641) (.lf 20081368 21503469)) (.spT (.lf 17318905 18505908) (.lf 20061718 21483820))) (.lf 31182027 33404951))) (.spC (.spT (.spC (.spT (.lf 17318955 18491113) (.lf 20061776 21469033)) (.spT (.lf 17302009 18464582) (.lf 20042146 21439588))) (.lf 31201608 33349088)) (.spT (.spC (.spT (.lf 17232170 18445460) (.lf 20051980 21421926)) (.spT (.lf 17215309 18418942) (.lf 20032360 21392495))) (.lf 31086416 33246202)))) (.spC (.spC (.spT (.spC (.spT (.lf 17293635 18411341) (.lf 20032446 21384907)) (.spT (.lf 17215383 18391740) (.lf 20032446 21365306))) (.lf 31155991 33178063)) (.spT (.spC (.spT (.lf 17213539 18371530) (.lf 20030300 21344778)) (.spT (.lf 17274946 18354922) (.lf 20010797 21325274))) (.lf 31056132 33128134))) (.spC (.spT (.spC (.spT (.lf 17198579 18329960) (.lf 20012892 21300624)) (.spT (.lf 17181751 18313285) (.lf 19993310 21281042))) (.lf 31125580 33072478)) (.spT (.spC (.spT (.lf 17181772 18295643) (.lf 19993334 21263403)) (.spT (.lf 17173362 18267737) (.lf 19983548 21234045))) (.lf 31110382 33019723)))))) = true) ∧
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17180213 18259265) (.lf 19991521 21226756)) (.spT (.lf 17171849 18241244) (.lf 19981788 21207290))) (.lf 31095672 32967833)) (.spT (.spC (.spT (.lf 17171824 18213743) (.lf 19981759 21179785)) (.spT (.lf 17163464 18205459) (.lf 19972031 21170057))) (.lf 31080488 32915129))) (.spC (.spT (.spC (.spT (.lf 17165286 18187599) (.lf 19974151 21152512)) (.spT (.lf 17148490 18170956) (.lf 19954607 21132968))) (.lf 30965759 32862490)) (.spT (.spC (.spT (.lf 17140121 18145034) (.lf 19944868 21105600)) (.spT (.lf 17218031 18203409) (.lf 19944868 21086066))) (.lf 30950646 32809863)))) (.spC (.spC (.spT (.spC (.spT (.lf 17226475 18187023) (.lf 19954650 21071093)) (.spT (.lf 17209619 18170320) (.lf 19935125 21051568))) (.lf 31034997 32769638)) (.spT (.spC (.spT (.lf 17138322 18083196) (.lf 19942775 21043451)) (.spT (.lf 17138322 18063777) (.lf 19942775 21024033))) (.lf 31019851 32717063))) (.spC (.spT (.spC (.spT (.lf 17201241 18118865) (.lf 19925419 20998711)) (.spT (.lf 17192821 18100769) (.lf 19915666 20979205))) (.lf 31004704 32664487)) (.spT (.spC (.spT (.lf 17115026 18082991) (.lf 19915666 20961427)) (.spT (.lf 17115026 18063485) (.lf 19915666 20941921))) (.lf 30905330 32527829))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17184459 18057156) (.lf 19905980 20934192)) (.spT (.lf 17106701 18037660) (.lf 19905980 20914696))) (.lf 30890299 32475472)) (.spT (.spC (.spT (.lf 17115095 18021320) (.lf 19915747 20899768)) (.spT (.lf 17098349 18004649) (.lf 19896260 20880281))) (.lf 30875216 32435412))) (.spC (.spT (.spC (.spT (.lf 17098353 17986917) (.lf 19896265 20862549)) (.spT (.lf 17176072 17967430) (.lf 19896265 20843062))) (.lf 30875223 32398197)) (.spT (.spC (.spT (.lf 17098373 17959574) (.lf 19896289 20835209)) (.spT (.lf 17090004 17941504) (.lf 19886550 20815732))) (.lf 30860147 32345746)))) (.spC (.spC (.spT (.spC (.spT (.lf 17174286 17922650) (.lf 19894196 20797983)) (.spT (.lf 17165921 17904670) (.lf 19884506 20778602))) (.lf 30860132 32308515)) (.spT (.spC (.spT (.lf 17159299 17890775) (.lf 19876835 20763599)) (.spT (.lf 17159299 17871307) (.lf 19876835 20744131))) (.lf 30944252 32268513))) (.spC (.spT (.spC (.spT (.lf 17157543 17873272) (.lf 19874801 20745802)) (.spT (.lf 17088231 17852501) (.lf 19884487 20726431))) (.lf 30845071 32231345)) (.spT (.spC (.spT (.lf 17088210 17837499) (.lf 19884463 20711426)) (.spT (.lf 17088210 17818138) (.lf 19884463 20692064))) (.lf 30929149 32191363)))))) = true) :=
  ⟨c4_B6_sub_105, c4_B6_sub_106⟩
