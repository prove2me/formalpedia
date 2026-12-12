-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:31.418953+00:00
-- url     : https://prove2.me/submissions/9a7f3307-3a8d-4ce1-89d3-7eb13a88810b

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

private theorem c4_B9_sub_106_p0 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40267223 42418556) (.lf 45511740 48018633)) (.spT (.lf 40267223 42418556) (.lf 45511740 47929743))) (.spC (.spT (.lf 40267223 42351888) (.lf 45511740 47863075)) (.spT (.lf 40267223 42262998) (.lf 45511740 47774185)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_106_p1 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40286865 42193729) (.lf 45533940 47707604)) (.spT (.lf 40286865 42127029) (.lf 45533940 47640904))) (.spC (.spT (.lf 40306546 42057592) (.lf 45556185 47574161)) (.spT (.lf 40306546 41968615) (.lf 45556185 47485184)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_106_p2 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40237264 41898821) (.lf 45578494 47418092)) (.spT (.lf 40326285 41832056) (.lf 45578494 47351327))) (.spC (.spT (.lf 40345985 41851604) (.lf 45600760 47284507)) (.spT (.lf 40276578 41715312) (.lf 45623026 47239975)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_106_p3 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40385395 41734793) (.lf 45645303 47173003)) (.spT (.lf 40385395 41667962) (.lf 45645303 47106172))) (.spC (.spT (.lf 40405134 41598397) (.lf 45667613 47039265)) (.spT (.lf 40424872 41551120) (.lf 45689922 46994646)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_106_p4 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40444313 41481997) (.lf 45711895 46928140)) (.spT (.lf 40419408 41412343) (.lf 45734226 46861147))) (.spC (.spT (.lf 40439125 41365066) (.lf 45756535 46816528)) (.spT (.lf 40458881 41317697) (.lf 45778888 46771822)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_106_p5 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40523306 41337460) (.lf 45801176 46704785)) (.spT (.lf 40562899 41287466) (.lf 45845925 46660035))) (.spC (.spT (.lf 40582734 41240024) (.lf 45868344 46615220)) (.spT (.lf 40602550 41170209) (.lf 45890740 46548030)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_106_p6 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40622143 41123115) (.lf 45912886 46503531)) (.spT (.lf 40661833 41072999) (.lf 45957745 46458672))) (.spC (.spT (.lf 40681677 41025501) (.lf 45980174 46413803)) (.spT (.lf 40676479 40975312) (.lf 46025099 46368878)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_106_p7 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40741377 40927635) (.lf 46047649 46323844)) (.spT (.lf 40736151 40922409) (.lf 46092617 46278876))) (.spC (.spT (.lf 40801095 40919813) (.lf 46115145 46233863)) (.spT (.lf 40840960 40892093) (.lf 46160202 46211335)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_106 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40267223 42418556) (.lf 45511740 48018633)) (.spT (.lf 40267223 42418556) (.lf 45511740 47929743))) (.spC (.spT (.lf 40267223 42351888) (.lf 45511740 47863075)) (.spT (.lf 40267223 42262998) (.lf 45511740 47774185)))) (.spC (.spC (.spT (.lf 40286865 42193729) (.lf 45533940 47707604)) (.spT (.lf 40286865 42127029) (.lf 45533940 47640904))) (.spC (.spT (.lf 40306546 42057592) (.lf 45556185 47574161)) (.spT (.lf 40306546 41968615) (.lf 45556185 47485184))))) (.spC (.spC (.spC (.spT (.lf 40237264 41898821) (.lf 45578494 47418092)) (.spT (.lf 40326285 41832056) (.lf 45578494 47351327))) (.spC (.spT (.lf 40345985 41851604) (.lf 45600760 47284507)) (.spT (.lf 40276578 41715312) (.lf 45623026 47239975)))) (.spC (.spC (.spT (.lf 40385395 41734793) (.lf 45645303 47173003)) (.spT (.lf 40385395 41667962) (.lf 45645303 47106172))) (.spC (.spT (.lf 40405134 41598397) (.lf 45667613 47039265)) (.spT (.lf 40424872 41551120) (.lf 45689922 46994646)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40444313 41481997) (.lf 45711895 46928140)) (.spT (.lf 40419408 41412343) (.lf 45734226 46861147))) (.spC (.spT (.lf 40439125 41365066) (.lf 45756535 46816528)) (.spT (.lf 40458881 41317697) (.lf 45778888 46771822)))) (.spC (.spC (.spT (.lf 40523306 41337460) (.lf 45801176 46704785)) (.spT (.lf 40562899 41287466) (.lf 45845925 46660035))) (.spC (.spT (.lf 40582734 41240024) (.lf 45868344 46615220)) (.spT (.lf 40602550 41170209) (.lf 45890740 46548030))))) (.spC (.spC (.spC (.spT (.lf 40622143 41123115) (.lf 45912886 46503531)) (.spT (.lf 40661833 41072999) (.lf 45957745 46458672))) (.spC (.spT (.lf 40681677 41025501) (.lf 45980174 46413803)) (.spT (.lf 40676479 40975312) (.lf 46025099 46368878)))) (.spC (.spC (.spT (.lf 40741377 40927635) (.lf 46047649 46323844)) (.spT (.lf 40736151 40922409) (.lf 46092617 46278876))) (.spC (.spT (.lf 40801095 40919813) (.lf 46115145 46233863)) (.spT (.lf 40840960 40892093) (.lf 46160202 46211335))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B9_sub_106_p0 c4_B9_sub_106_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B9_sub_106_p2 c4_B9_sub_106_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B9_sub_106_p4 c4_B9_sub_106_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B9_sub_106_p6 c4_B9_sub_106_p7)))

private theorem c4_B9_sub_107_p0 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67251068 74962814) (.lf 77901689 86830649)) (.spT (.lf 67119846 74529960) (.lf 77749686 86374639))) (.spC (.spT (.lf 67054427 74162460) (.lf 77673907 85995594)) (.spT (.lf 66956299 73762990) (.lf 77560238 85578807)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_107_p1 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66890848 73396048) (.lf 77484421 85200315)) (.spT (.lf 66858170 73363666) (.lf 77446568 84859641))) (.spC (.spT (.lf 66793007 72997303) (.lf 77371084 84482074)) (.spT (.lf 66727843 72631088) (.lf 77295600 84104654)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_107_p2 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66695546 72297731) (.lf 77258189 83765743)) (.spT (.lf 66662996 71963980) (.lf 77220484 83426396))) (.spC (.spT (.lf 66630414 71630050) (.lf 77182742 83086864)) (.spT (.lf 66597895 71597973) (.lf 77145074 82747847)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_107_p3 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66597943 71296782) (.lf 77145129 82446664)) (.spT (.lf 66565440 71001023) (.lf 77107479 82145463))) (.spC (.spT (.lf 66565440 70737472) (.lf 77107479 81881912)) (.spT (.lf 66597943 70468479) (.lf 77145129 81618361)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_107_p4 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66597452 70173619) (.lf 77144560 81323419)) (.spT (.lf 66597452 69909942) (.lf 77144560 81059741))) (.spC (.spT (.lf 66629938 69678604) (.lf 77182191 80833842)) (.spT (.lf 66662488 69710859) (.lf 77219896 80569907)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_107_p5 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66695198 69478489) (.lf 77257786 80342865)) (.spT (.lf 66727780 69246730) (.lf 77295527 80116414))) (.spC (.spT (.lf 66792816 69009832) (.lf 77370864 79890109)) (.spT (.lf 66858107 68810117) (.lf 77446495 79701031)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_107_p6 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66923017 68610979) (.lf 77521684 79512466)) (.spT (.lf 66988371 68448924) (.lf 77597389 79361056))) (.spC (.spT (.lf 67053805 68362671) (.lf 77673186 79133757)) (.spT (.lf 67152077 68195105) (.lf 77787021 78981978)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_107_p7 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67217304 67995254) (.lf 77862578 78792604)) (.spT (.lf 67348716 67898108) (.lf 78014802 78640380))) (.spC (.spT (.lf 67414583 67811378) (.lf 78091100 78487896)) (.spT (.lf 67513383 67681284) (.lf 78205547 78373448)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_107 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 67251068 74962814) (.lf 77901689 86830649)) (.spT (.lf 67119846 74529960) (.lf 77749686 86374639))) (.spC (.spT (.lf 67054427 74162460) (.lf 77673907 85995594)) (.spT (.lf 66956299 73762990) (.lf 77560238 85578807)))) (.spC (.spC (.spT (.lf 66890848 73396048) (.lf 77484421 85200315)) (.spT (.lf 66858170 73363666) (.lf 77446568 84859641))) (.spC (.spT (.lf 66793007 72997303) (.lf 77371084 84482074)) (.spT (.lf 66727843 72631088) (.lf 77295600 84104654))))) (.spC (.spC (.spC (.spT (.lf 66695546 72297731) (.lf 77258189 83765743)) (.spT (.lf 66662996 71963980) (.lf 77220484 83426396))) (.spC (.spT (.lf 66630414 71630050) (.lf 77182742 83086864)) (.spT (.lf 66597895 71597973) (.lf 77145074 82747847)))) (.spC (.spC (.spT (.lf 66597943 71296782) (.lf 77145129 82446664)) (.spT (.lf 66565440 71001023) (.lf 77107479 82145463))) (.spC (.spT (.lf 66565440 70737472) (.lf 77107479 81881912)) (.spT (.lf 66597943 70468479) (.lf 77145129 81618361)))))) (.spC (.spC (.spC (.spC (.spT (.lf 66597452 70173619) (.lf 77144560 81323419)) (.spT (.lf 66597452 69909942) (.lf 77144560 81059741))) (.spC (.spT (.lf 66629938 69678604) (.lf 77182191 80833842)) (.spT (.lf 66662488 69710859) (.lf 77219896 80569907)))) (.spC (.spC (.spT (.lf 66695198 69478489) (.lf 77257786 80342865)) (.spT (.lf 66727780 69246730) (.lf 77295527 80116414))) (.spC (.spT (.lf 66792816 69009832) (.lf 77370864 79890109)) (.spT (.lf 66858107 68810117) (.lf 77446495 79701031))))) (.spC (.spC (.spC (.spT (.lf 66923017 68610979) (.lf 77521684 79512466)) (.spT (.lf 66988371 68448924) (.lf 77597389 79361056))) (.spC (.spT (.lf 67053805 68362671) (.lf 77673186 79133757)) (.spT (.lf 67152077 68195105) (.lf 77787021 78981978)))) (.spC (.spC (.spT (.lf 67217304 67995254) (.lf 77862578 78792604)) (.spT (.lf 67348716 67898108) (.lf 78014802 78640380))) (.spC (.spT (.lf 67414583 67811378) (.lf 78091100 78487896)) (.spT (.lf 67513383 67681284) (.lf 78205547 78373448))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B9_sub_107_p0 c4_B9_sub_107_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B9_sub_107_p2 c4_B9_sub_107_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B9_sub_107_p4 c4_B9_sub_107_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B9_sub_107_p6 c4_B9_sub_107_p7)))

private theorem c4_B9_sub_108_p0 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 120438572 134416063) (.lf 141432451 157619825)) (.spT (.lf 120086068 132966165) (.lf 141018502 156102013))) (.spC (.spT (.lf 119851983 131496680) (.lf 140743613 154587429)) (.spT (.lf 119617897 130167330) (.lf 140468723 153212980)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_108_p1 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 119502220 129507201) (.lf 140332882 151982389)) (.spT (.lf 118837879 128295755) (.lf 140195838 150748994))) (.spC (.spT (.lf 119327339 127211817) (.lf 140127517 149654114)) (.spT (.lf 119327339 126185492) (.lf 140127517 148627790)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_108_p2 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 119384723 125502993) (.lf 140194905 147682265)) (.spT (.lf 119227224 124797056) (.lf 140331814 146723902))) (.spC (.spT (.lf 119343999 123951580) (.lf 140469259 145899902)) (.spT (.lf 119793575 123371123) (.lf 140675024 145076840)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_108_p3 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 119808706 122702113) (.lf 141016224 144460476)) (.spT (.lf 120042936 122246307) (.lf 141291916 143771247))) (.spC (.spT (.lf 120336584 121571119) (.lf 141637543 143148713)) (.spT (.lf 120748494 121151498) (.lf 142122365 142525370)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_108 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 120438572 134416063) (.lf 141432451 157619825)) (.spT (.lf 120086068 132966165) (.lf 141018502 156102013))) (.spC (.spT (.lf 119851983 131496680) (.lf 140743613 154587429)) (.spT (.lf 119617897 130167330) (.lf 140468723 153212980)))) (.spC (.spC (.spT (.lf 119502220 129507201) (.lf 140332882 151982389)) (.spT (.lf 118837879 128295755) (.lf 140195838 150748994))) (.spC (.spT (.lf 119327339 127211817) (.lf 140127517 149654114)) (.spT (.lf 119327339 126185492) (.lf 140127517 148627790))))) (.spC (.spC (.spC (.spT (.lf 119384723 125502993) (.lf 140194905 147682265)) (.spT (.lf 119227224 124797056) (.lf 140331814 146723902))) (.spC (.spT (.lf 119343999 123951580) (.lf 140469259 145899902)) (.spT (.lf 119793575 123371123) (.lf 140675024 145076840)))) (.spC (.spC (.spT (.lf 119808706 122702113) (.lf 141016224 144460476)) (.spT (.lf 120042936 122246307) (.lf 141291916 143771247))) (.spC (.spT (.lf 120336584 121571119) (.lf 141637543 143148713)) (.spT (.lf 120748494 121151498) (.lf 142122365 142525370)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B9_sub_108_p0 c4_B9_sub_108_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B9_sub_108_p2 c4_B9_sub_108_p3))

private theorem c4_B9_sub_109_p0 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 225149256 250157511) (.lf 266843563 297063606)) (.spT (.lf 224271481 246177046) (.lf 307334993 337546909))) (.spC (.spT (.lf 223834305 241334693) (.lf 306735899 331490176)) (.spT (.lf 223725011 239153871) (.lf 306586126 326158041)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_109_p1 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 224051615 235358644) (.lf 307033694 322489827)) (.spT (.lf 224489643 232418681) (.lf 307633955 318680905))) (.spC (.spT (.lf 225062528 230132716) (.lf 309134609 315771357)) (.spT (.lf 226688358 228093530) (.lf 310647009 312839294)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_109 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 225149256 250157511) (.lf 266843563 297063606)) (.spT (.lf 224271481 246177046) (.lf 307334993 337546909))) (.spC (.spT (.lf 223834305 241334693) (.lf 306735899 331490176)) (.spT (.lf 223725011 239153871) (.lf 306586126 326158041)))) (.spC (.spC (.spT (.lf 224051615 235358644) (.lf 307033694 322489827)) (.spT (.lf 224489643 232418681) (.lf 307633955 318680905))) (.spC (.spT (.lf 225062528 230132716) (.lf 309134609 315771357)) (.spT (.lf 226688358 228093530) (.lf 310647009 312839294))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B9_sub_109_p0 c4_B9_sub_109_p1)

private theorem c4_B9_sub_110_p0 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 431085371 476487175) (.spT (.lf 390289603 428118668) (.lf 430664389 473540303))) (.lf 593494278 660951613)) (.spT (.spC (.lf 428988652 461952526) (.spT (.lf 388690779 414946796) (.lf 429826521 458601052))) (.lf 590607633 637538579))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_110_p1 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 388968805 409662337) (.lf 430133970 452507713)) (.spT (.lf 390113954 404470832) (.lf 431400312 447442347))) (.lf 592335110 619336470)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_110_p2 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.lf 433611262 439555700) (.spT (.lf 394070104 397048748) (.lf 435305056 438708803))) (.lf 598988580 606949815)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_110 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 431085371 476487175) (.spT (.lf 390289603 428118668) (.lf 430664389 473540303))) (.lf 593494278 660951613)) (.spT (.spC (.lf 428988652 461952526) (.spT (.lf 388690779 414946796) (.lf 429826521 458601052))) (.lf 590607633 637538579))) (.spC (.spT (.spC (.spT (.lf 388968805 409662337) (.lf 430133970 452507713)) (.spT (.lf 390113954 404470832) (.lf 431400312 447442347))) (.lf 592335110 619336470)) (.spT (.spC (.lf 433611262 439555700) (.spT (.lf 394070104 397048748) (.lf 435305056 438708803))) (.lf 598988580 606949815)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B9_sub_110_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B9_sub_110_p1 c4_B9_sub_110_p2))

private theorem c4_B9_sub_111_p0 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 752284960 838146677) (.lf 830107542 925697082)) (.spT (.lf 750087438 810112487) (.lf 827682690 894174011))) (.lf 1130399970 1247543747)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_111_p1 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 753005999 788087331) (.lf 830903172 869230219)) (.spT (.lf 758911929 771165062) (.lf 837420059 851308778))) (.lf 1143110362 1179687504)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_111 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 752284960 838146677) (.lf 830107542 925697082)) (.spT (.lf 750087438 810112487) (.lf 827682690 894174011))) (.lf 1130399970 1247543747)) (.spT (.spC (.spT (.lf 753005999 788087331) (.lf 830903172 869230219)) (.spT (.lf 758911929 771165062) (.lf 837420059 851308778))) (.lf 1143110362 1179687504))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B9_sub_111_p0 c4_B9_sub_111_p1)

theorem c4_B9_sub_112 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1418231791 1568714228) (.lf 1692139219 1879142646)) (.spT (.lf 1434916871 1484477251) (.lf 1712046739 1770844781))) (.spC (.spT (.lf 1947181637 2169796545) (.lf 2187799098 2442765933)) (.spT (.lf 1975671950 2045971128) (.lf 2222117515 2306792685)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40267223 42418556) (.lf 45511740 48018633)) (.spT (.lf 40267223 42418556) (.lf 45511740 47929743))) (.spC (.spT (.lf 40267223 42351888) (.lf 45511740 47863075)) (.spT (.lf 40267223 42262998) (.lf 45511740 47774185)))) (.spC (.spC (.spT (.lf 40286865 42193729) (.lf 45533940 47707604)) (.spT (.lf 40286865 42127029) (.lf 45533940 47640904))) (.spC (.spT (.lf 40306546 42057592) (.lf 45556185 47574161)) (.spT (.lf 40306546 41968615) (.lf 45556185 47485184))))) (.spC (.spC (.spC (.spT (.lf 40237264 41898821) (.lf 45578494 47418092)) (.spT (.lf 40326285 41832056) (.lf 45578494 47351327))) (.spC (.spT (.lf 40345985 41851604) (.lf 45600760 47284507)) (.spT (.lf 40276578 41715312) (.lf 45623026 47239975)))) (.spC (.spC (.spT (.lf 40385395 41734793) (.lf 45645303 47173003)) (.spT (.lf 40385395 41667962) (.lf 45645303 47106172))) (.spC (.spT (.lf 40405134 41598397) (.lf 45667613 47039265)) (.spT (.lf 40424872 41551120) (.lf 45689922 46994646)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40444313 41481997) (.lf 45711895 46928140)) (.spT (.lf 40419408 41412343) (.lf 45734226 46861147))) (.spC (.spT (.lf 40439125 41365066) (.lf 45756535 46816528)) (.spT (.lf 40458881 41317697) (.lf 45778888 46771822)))) (.spC (.spC (.spT (.lf 40523306 41337460) (.lf 45801176 46704785)) (.spT (.lf 40562899 41287466) (.lf 45845925 46660035))) (.spC (.spT (.lf 40582734 41240024) (.lf 45868344 46615220)) (.spT (.lf 40602550 41170209) (.lf 45890740 46548030))))) (.spC (.spC (.spC (.spT (.lf 40622143 41123115) (.lf 45912886 46503531)) (.spT (.lf 40661833 41072999) (.lf 45957745 46458672))) (.spC (.spT (.lf 40681677 41025501) (.lf 45980174 46413803)) (.spT (.lf 40676479 40975312) (.lf 46025099 46368878)))) (.spC (.spC (.spT (.lf 40741377 40927635) (.lf 46047649 46323844)) (.spT (.lf 40736151 40922409) (.lf 46092617 46278876))) (.spC (.spT (.lf 40801095 40919813) (.lf 46115145 46233863)) (.spT (.lf 40840960 40892093) (.lf 46160202 46211335))))))) = true) ∧
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 67251068 74962814) (.lf 77901689 86830649)) (.spT (.lf 67119846 74529960) (.lf 77749686 86374639))) (.spC (.spT (.lf 67054427 74162460) (.lf 77673907 85995594)) (.spT (.lf 66956299 73762990) (.lf 77560238 85578807)))) (.spC (.spC (.spT (.lf 66890848 73396048) (.lf 77484421 85200315)) (.spT (.lf 66858170 73363666) (.lf 77446568 84859641))) (.spC (.spT (.lf 66793007 72997303) (.lf 77371084 84482074)) (.spT (.lf 66727843 72631088) (.lf 77295600 84104654))))) (.spC (.spC (.spC (.spT (.lf 66695546 72297731) (.lf 77258189 83765743)) (.spT (.lf 66662996 71963980) (.lf 77220484 83426396))) (.spC (.spT (.lf 66630414 71630050) (.lf 77182742 83086864)) (.spT (.lf 66597895 71597973) (.lf 77145074 82747847)))) (.spC (.spC (.spT (.lf 66597943 71296782) (.lf 77145129 82446664)) (.spT (.lf 66565440 71001023) (.lf 77107479 82145463))) (.spC (.spT (.lf 66565440 70737472) (.lf 77107479 81881912)) (.spT (.lf 66597943 70468479) (.lf 77145129 81618361)))))) (.spC (.spC (.spC (.spC (.spT (.lf 66597452 70173619) (.lf 77144560 81323419)) (.spT (.lf 66597452 69909942) (.lf 77144560 81059741))) (.spC (.spT (.lf 66629938 69678604) (.lf 77182191 80833842)) (.spT (.lf 66662488 69710859) (.lf 77219896 80569907)))) (.spC (.spC (.spT (.lf 66695198 69478489) (.lf 77257786 80342865)) (.spT (.lf 66727780 69246730) (.lf 77295527 80116414))) (.spC (.spT (.lf 66792816 69009832) (.lf 77370864 79890109)) (.spT (.lf 66858107 68810117) (.lf 77446495 79701031))))) (.spC (.spC (.spC (.spT (.lf 66923017 68610979) (.lf 77521684 79512466)) (.spT (.lf 66988371 68448924) (.lf 77597389 79361056))) (.spC (.spT (.lf 67053805 68362671) (.lf 77673186 79133757)) (.spT (.lf 67152077 68195105) (.lf 77787021 78981978)))) (.spC (.spC (.spT (.lf 67217304 67995254) (.lf 77862578 78792604)) (.spT (.lf 67348716 67898108) (.lf 78014802 78640380))) (.spC (.spT (.lf 67414583 67811378) (.lf 78091100 78487896)) (.spT (.lf 67513383 67681284) (.lf 78205547 78373448))))))) = true) ∧
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 120438572 134416063) (.lf 141432451 157619825)) (.spT (.lf 120086068 132966165) (.lf 141018502 156102013))) (.spC (.spT (.lf 119851983 131496680) (.lf 140743613 154587429)) (.spT (.lf 119617897 130167330) (.lf 140468723 153212980)))) (.spC (.spC (.spT (.lf 119502220 129507201) (.lf 140332882 151982389)) (.spT (.lf 118837879 128295755) (.lf 140195838 150748994))) (.spC (.spT (.lf 119327339 127211817) (.lf 140127517 149654114)) (.spT (.lf 119327339 126185492) (.lf 140127517 148627790))))) (.spC (.spC (.spC (.spT (.lf 119384723 125502993) (.lf 140194905 147682265)) (.spT (.lf 119227224 124797056) (.lf 140331814 146723902))) (.spC (.spT (.lf 119343999 123951580) (.lf 140469259 145899902)) (.spT (.lf 119793575 123371123) (.lf 140675024 145076840)))) (.spC (.spC (.spT (.lf 119808706 122702113) (.lf 141016224 144460476)) (.spT (.lf 120042936 122246307) (.lf 141291916 143771247))) (.spC (.spT (.lf 120336584 121571119) (.lf 141637543 143148713)) (.spT (.lf 120748494 121151498) (.lf 142122365 142525370)))))) = true) ∧
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 225149256 250157511) (.lf 266843563 297063606)) (.spT (.lf 224271481 246177046) (.lf 307334993 337546909))) (.spC (.spT (.lf 223834305 241334693) (.lf 306735899 331490176)) (.spT (.lf 223725011 239153871) (.lf 306586126 326158041)))) (.spC (.spC (.spT (.lf 224051615 235358644) (.lf 307033694 322489827)) (.spT (.lf 224489643 232418681) (.lf 307633955 318680905))) (.spC (.spT (.lf 225062528 230132716) (.lf 309134609 315771357)) (.spT (.lf 226688358 228093530) (.lf 310647009 312839294))))) = true) ∧
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 431085371 476487175) (.spT (.lf 390289603 428118668) (.lf 430664389 473540303))) (.lf 593494278 660951613)) (.spT (.spC (.lf 428988652 461952526) (.spT (.lf 388690779 414946796) (.lf 429826521 458601052))) (.lf 590607633 637538579))) (.spC (.spT (.spC (.spT (.lf 388968805 409662337) (.lf 430133970 452507713)) (.spT (.lf 390113954 404470832) (.lf 431400312 447442347))) (.lf 592335110 619336470)) (.spT (.spC (.lf 433611262 439555700) (.spT (.lf 394070104 397048748) (.lf 435305056 438708803))) (.lf 598988580 606949815)))) = true) ∧
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 752284960 838146677) (.lf 830107542 925697082)) (.spT (.lf 750087438 810112487) (.lf 827682690 894174011))) (.lf 1130399970 1247543747)) (.spT (.spC (.spT (.lf 753005999 788087331) (.lf 830903172 869230219)) (.spT (.lf 758911929 771165062) (.lf 837420059 851308778))) (.lf 1143110362 1179687504))) = true) ∧
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1418231791 1568714228) (.lf 1692139219 1879142646)) (.spT (.lf 1434916871 1484477251) (.lf 1712046739 1770844781))) (.spC (.spT (.lf 1947181637 2169796545) (.lf 2187799098 2442765933)) (.spT (.lf 1975671950 2045971128) (.lf 2222117515 2306792685)))) = true) :=
  ⟨c4_B9_sub_106, c4_B9_sub_107, c4_B9_sub_108, c4_B9_sub_109, c4_B9_sub_110, c4_B9_sub_111, c4_B9_sub_112⟩
