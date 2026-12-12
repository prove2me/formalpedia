-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P11_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:35:56.822722+00:00
-- url     : https://prove2.me/submissions/9e6c422d-e35d-47ef-8936-c3fdf0a756b5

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_166_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13976299 13976299) (.lf 16549591 16549591)) (.spT (.lf 13960638 13960638) (.lf 16535114 16535114))) (.spC (.spT (.lf 19122883 19122883) (.lf 20340196 20468901)) (.spT (.lf 19109589 19109589) (.lf 20330260 20458965)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_166_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13945056 13945056) (.lf 16520719 16520719)) (.spT (.lf 13929551 13929551) (.lf 16506406 16506406))) (.spC (.spT (.lf 19096381 19096381) (.lf 20320265 20448931)) (.spT (.lf 19083260 19083260) (.lf 20310347 20439014)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_166_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25550932 25550932) (.lf 30698698 30698698)) (.spT (.lf 25530455 25530455) (.lf 30682972 30682972))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_166_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13914124 13914124) (.lf 16492174 16492174)) (.spT (.lf 13898773 13898773) (.lf 16478023 16478023))) (.spC (.spT (.lf 19070224 19070224) (.lf 20287379 20418798)) (.spT (.lf 19057273 19057273) (.lf 20277473 20408892)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_166_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13883499 13883499) (.lf 16463953 16463953)) (.spT (.lf 13868302 13868302) (.lf 16449963 16449963))) (.spC (.spT (.lf 19044406 19044406) (.lf 20267644 20399024)) (.spT (.lf 19031624 19031624) (.lf 20247871 20379251)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_166_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25510361 25510361) (.lf 30667660 30667660)) (.spT (.lf 25490646 25490646) (.lf 30652760 30652760))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_166_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13853179 13853179) (.lf 16436052 16436052)) (.spT (.lf 13838132 13838132) (.lf 16422220 16422220))) (.spC (.spT (.lf 19018924 19018924) (.lf 20237965 20370542)) (.spT (.lf 19006308 19006308) (.lf 20237965 20370542)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_166_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13823159 13823159) (.lf 16408467 16408467)) (.spT (.lf 13808261 13808261) (.lf 16394792 16394792))) (.spC (.spT (.lf 18993774 18993774) (.lf 20218220 20350754)) (.spT (.lf 18981323 18981323) (.lf 20208363 20331039)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_166_p8 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25471306 25471306) (.lf 30638265 30638265)) (.spT (.lf 25452335 25452335) (.lf 30624173 30624173))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_166_p9 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13793436 13793436) (.lf 16381195 16381195)) (.spT (.lf 13778685 13778685) (.lf 16367674 16367674))) (.spC (.spT (.lf 18968953 18968953) (.lf 20198476 20322469)) (.spT (.lf 18956664 18956664) (.lf 20188628 20312621)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_166_p10 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13764007 13764007) (.lf 16354231 16354231)) (.spT (.lf 13749401 13749401) (.lf 16340864 16340864))) (.spC (.spT (.lf 18944455 18944455) (.lf 20173774 20295361)) (.spT (.lf 18932327 18932327) (.lf 20163928 20285516)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_166_p11 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25433731 25433731) (.lf 30610478 30610478)) (.spT (.lf 25415490 25415490) (.lf 30597176 30597176))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_166 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13976299 13976299) (.lf 16549591 16549591)) (.spT (.lf 13960638 13960638) (.lf 16535114 16535114))) (.spC (.spT (.lf 19122883 19122883) (.lf 20340196 20468901)) (.spT (.lf 19109589 19109589) (.lf 20330260 20458965)))) (.spT (.spC (.spT (.lf 13945056 13945056) (.lf 16520719 16520719)) (.spT (.lf 13929551 13929551) (.lf 16506406 16506406))) (.spC (.spT (.lf 19096381 19096381) (.lf 20320265 20448931)) (.spT (.lf 19083260 19083260) (.lf 20310347 20439014))))) (.spC (.spT (.lf 25550932 25550932) (.lf 30698698 30698698)) (.spT (.lf 25530455 25530455) (.lf 30682972 30682972)))) (.spT (.spC (.spT (.spC (.spT (.lf 13914124 13914124) (.lf 16492174 16492174)) (.spT (.lf 13898773 13898773) (.lf 16478023 16478023))) (.spC (.spT (.lf 19070224 19070224) (.lf 20287379 20418798)) (.spT (.lf 19057273 19057273) (.lf 20277473 20408892)))) (.spT (.spC (.spT (.lf 13883499 13883499) (.lf 16463953 16463953)) (.spT (.lf 13868302 13868302) (.lf 16449963 16449963))) (.spC (.spT (.lf 19044406 19044406) (.lf 20267644 20399024)) (.spT (.lf 19031624 19031624) (.lf 20247871 20379251))))) (.spC (.spT (.lf 25510361 25510361) (.lf 30667660 30667660)) (.spT (.lf 25490646 25490646) (.lf 30652760 30652760))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13853179 13853179) (.lf 16436052 16436052)) (.spT (.lf 13838132 13838132) (.lf 16422220 16422220))) (.spC (.spT (.lf 19018924 19018924) (.lf 20237965 20370542)) (.spT (.lf 19006308 19006308) (.lf 20237965 20370542)))) (.spT (.spC (.spT (.lf 13823159 13823159) (.lf 16408467 16408467)) (.spT (.lf 13808261 13808261) (.lf 16394792 16394792))) (.spC (.spT (.lf 18993774 18993774) (.lf 20218220 20350754)) (.spT (.lf 18981323 18981323) (.lf 20208363 20331039))))) (.spC (.spT (.lf 25471306 25471306) (.lf 30638265 30638265)) (.spT (.lf 25452335 25452335) (.lf 30624173 30624173)))) (.spT (.spC (.spT (.spC (.spT (.lf 13793436 13793436) (.lf 16381195 16381195)) (.spT (.lf 13778685 13778685) (.lf 16367674 16367674))) (.spC (.spT (.lf 18968953 18968953) (.lf 20198476 20322469)) (.spT (.lf 18956664 18956664) (.lf 20188628 20312621)))) (.spT (.spC (.spT (.lf 13764007 13764007) (.lf 16354231 16354231)) (.spT (.lf 13749401 13749401) (.lf 16340864 16340864))) (.spC (.spT (.lf 18944455 18944455) (.lf 20173774 20295361)) (.spT (.lf 18932327 18932327) (.lf 20163928 20285516))))) (.spC (.spT (.lf 25433731 25433731) (.lf 30610478 30610478)) (.spT (.lf 25415490 25415490) (.lf 30597176 30597176)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩) (by decide +kernel) c4_B0a_sub_166_p0 c4_B0a_sub_166_p1) c4_B0a_sub_166_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩) (by decide +kernel) c4_B0a_sub_166_p3 c4_B0a_sub_166_p4) c4_B0a_sub_166_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩) (by decide +kernel) c4_B0a_sub_166_p6 c4_B0a_sub_166_p7) c4_B0a_sub_166_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩) (by decide +kernel) c4_B0a_sub_166_p9 c4_B0a_sub_166_p10) c4_B0a_sub_166_p11)))

private theorem c4_B0a_sub_167_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13734867 13734867) (.lf 16327573 16327573)) (.spT (.lf 13720405 13720405) (.lf 16314357 16314357))) (.spC (.spT (.lf 18920279 18920279) (.lf 20154135 20277635)) (.spT (.lf 18908310 18908310) (.lf 20144304 20267804)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_167_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13706014 13706014) (.lf 16301217 16301217)) (.spT (.lf 13691694 13691694) (.lf 16288151 16288151))) (.spC (.spT (.lf 18896420 18896420) (.lf 20129381 20257910)) (.spT (.lf 18884608 18884608) (.lf 20119547 20238243)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_167_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25397607 25397607) (.lf 30584264 30584264)) (.spT (.lf 25380078 25380078) (.lf 30571737 30571737))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_167_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13677444 13677444) (.lf 16275159 16275159)) (.spT (.lf 13663264 13663264) (.lf 16262241 16262241))) (.spC (.spT (.lf 18872874 18872874) (.lf 20109757 20232697)) (.spT (.lf 18861218 18861218) (.lf 20099933 20222873)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_167_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13649153 13649153) (.lf 16249396 16249396)) (.spT (.lf 13635112 13635112) (.lf 16236624 16236624))) (.spC (.spT (.lf 18849639 18849639) (.lf 20089989 20206581)) (.spT (.lf 18838136 18838136) (.lf 20080189 20196781)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_167_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25362901 25362901) (.lf 30559592 30559592)) (.spT (.lf 25346070 25346070) (.lf 30547824 30547824))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_167_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13621140 13621140) (.lf 16223925 16223925)) (.spT (.lf 13607236 13607236) (.lf 16211298 16211298))) (.spC (.spT (.lf 18826710 18826710) (.lf 20070446 20185816)) (.spT (.lf 18815360 18815360) (.lf 20060651 20176021)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_167_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13593400 13593400) (.lf 16198742 16198742)) (.spT (.lf 13579631 13579631) (.lf 16186258 16186258))) (.spC (.spT (.lf 18804085 18804085) (.lf 20050789 20166144)) (.spT (.lf 18792885 18792885) (.lf 20031218 20156359)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_167_p8 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25329584 25329584) (.lf 30536430 30536430)) (.spT (.lf 25313437 25313437) (.lf 30525406 30525406))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_167_p9 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13565930 13565930) (.lf 16173845 16173845)) (.spT (.lf 13552296 13552296) (.lf 16161502 16161502))) (.spC (.spT (.lf 18781760 18781760) (.lf 20027727 20143298)) (.spT (.lf 18770709 18770709) (.lf 20017957 20133529)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_167_p10 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13538728 13538728) (.lf 16149230 16149230)) (.spT (.lf 13525226 13525226) (.lf 16137027 16137027))) (.spC (.spT (.lf 18759732 18759732) (.lf 20003128 20123754)) (.spT (.lf 18748828 18748828) (.lf 19993356 20113982)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_167_p11 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25297627 25297627) (.lf 30514748 30514748)) (.spT (.lf 25282149 25282149) (.lf 30504452 30504452))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_167 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13734867 13734867) (.lf 16327573 16327573)) (.spT (.lf 13720405 13720405) (.lf 16314357 16314357))) (.spC (.spT (.lf 18920279 18920279) (.lf 20154135 20277635)) (.spT (.lf 18908310 18908310) (.lf 20144304 20267804)))) (.spT (.spC (.spT (.lf 13706014 13706014) (.lf 16301217 16301217)) (.spT (.lf 13691694 13691694) (.lf 16288151 16288151))) (.spC (.spT (.lf 18896420 18896420) (.lf 20129381 20257910)) (.spT (.lf 18884608 18884608) (.lf 20119547 20238243))))) (.spC (.spT (.lf 25397607 25397607) (.lf 30584264 30584264)) (.spT (.lf 25380078 25380078) (.lf 30571737 30571737)))) (.spT (.spC (.spT (.spC (.spT (.lf 13677444 13677444) (.lf 16275159 16275159)) (.spT (.lf 13663264 13663264) (.lf 16262241 16262241))) (.spC (.spT (.lf 18872874 18872874) (.lf 20109757 20232697)) (.spT (.lf 18861218 18861218) (.lf 20099933 20222873)))) (.spT (.spC (.spT (.lf 13649153 13649153) (.lf 16249396 16249396)) (.spT (.lf 13635112 13635112) (.lf 16236624 16236624))) (.spC (.spT (.lf 18849639 18849639) (.lf 20089989 20206581)) (.spT (.lf 18838136 18838136) (.lf 20080189 20196781))))) (.spC (.spT (.lf 25362901 25362901) (.lf 30559592 30559592)) (.spT (.lf 25346070 25346070) (.lf 30547824 30547824))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13621140 13621140) (.lf 16223925 16223925)) (.spT (.lf 13607236 13607236) (.lf 16211298 16211298))) (.spC (.spT (.lf 18826710 18826710) (.lf 20070446 20185816)) (.spT (.lf 18815360 18815360) (.lf 20060651 20176021)))) (.spT (.spC (.spT (.lf 13593400 13593400) (.lf 16198742 16198742)) (.spT (.lf 13579631 13579631) (.lf 16186258 16186258))) (.spC (.spT (.lf 18804085 18804085) (.lf 20050789 20166144)) (.spT (.lf 18792885 18792885) (.lf 20031218 20156359))))) (.spC (.spT (.lf 25329584 25329584) (.lf 30536430 30536430)) (.spT (.lf 25313437 25313437) (.lf 30525406 30525406)))) (.spT (.spC (.spT (.spC (.spT (.lf 13565930 13565930) (.lf 16173845 16173845)) (.spT (.lf 13552296 13552296) (.lf 16161502 16161502))) (.spC (.spT (.lf 18781760 18781760) (.lf 20027727 20143298)) (.spT (.lf 18770709 18770709) (.lf 20017957 20133529)))) (.spT (.spC (.spT (.lf 13538728 13538728) (.lf 16149230 16149230)) (.spT (.lf 13525226 13525226) (.lf 16137027 16137027))) (.spC (.spT (.lf 18759732 18759732) (.lf 20003128 20123754)) (.spT (.lf 18748828 18748828) (.lf 19993356 20113982))))) (.spC (.spT (.lf 25297627 25297627) (.lf 30514748 30514748)) (.spT (.lf 25282149 25282149) (.lf 30504452 30504452)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩) (by decide +kernel) c4_B0a_sub_167_p0 c4_B0a_sub_167_p1) c4_B0a_sub_167_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩) (by decide +kernel) c4_B0a_sub_167_p3 c4_B0a_sub_167_p4) c4_B0a_sub_167_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩) (by decide +kernel) c4_B0a_sub_167_p6 c4_B0a_sub_167_p7) c4_B0a_sub_167_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩) (by decide +kernel) c4_B0a_sub_167_p9 c4_B0a_sub_167_p10) c4_B0a_sub_167_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13976299 13976299) (.lf 16549591 16549591)) (.spT (.lf 13960638 13960638) (.lf 16535114 16535114))) (.spC (.spT (.lf 19122883 19122883) (.lf 20340196 20468901)) (.spT (.lf 19109589 19109589) (.lf 20330260 20458965)))) (.spT (.spC (.spT (.lf 13945056 13945056) (.lf 16520719 16520719)) (.spT (.lf 13929551 13929551) (.lf 16506406 16506406))) (.spC (.spT (.lf 19096381 19096381) (.lf 20320265 20448931)) (.spT (.lf 19083260 19083260) (.lf 20310347 20439014))))) (.spC (.spT (.lf 25550932 25550932) (.lf 30698698 30698698)) (.spT (.lf 25530455 25530455) (.lf 30682972 30682972)))) (.spT (.spC (.spT (.spC (.spT (.lf 13914124 13914124) (.lf 16492174 16492174)) (.spT (.lf 13898773 13898773) (.lf 16478023 16478023))) (.spC (.spT (.lf 19070224 19070224) (.lf 20287379 20418798)) (.spT (.lf 19057273 19057273) (.lf 20277473 20408892)))) (.spT (.spC (.spT (.lf 13883499 13883499) (.lf 16463953 16463953)) (.spT (.lf 13868302 13868302) (.lf 16449963 16449963))) (.spC (.spT (.lf 19044406 19044406) (.lf 20267644 20399024)) (.spT (.lf 19031624 19031624) (.lf 20247871 20379251))))) (.spC (.spT (.lf 25510361 25510361) (.lf 30667660 30667660)) (.spT (.lf 25490646 25490646) (.lf 30652760 30652760))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13853179 13853179) (.lf 16436052 16436052)) (.spT (.lf 13838132 13838132) (.lf 16422220 16422220))) (.spC (.spT (.lf 19018924 19018924) (.lf 20237965 20370542)) (.spT (.lf 19006308 19006308) (.lf 20237965 20370542)))) (.spT (.spC (.spT (.lf 13823159 13823159) (.lf 16408467 16408467)) (.spT (.lf 13808261 13808261) (.lf 16394792 16394792))) (.spC (.spT (.lf 18993774 18993774) (.lf 20218220 20350754)) (.spT (.lf 18981323 18981323) (.lf 20208363 20331039))))) (.spC (.spT (.lf 25471306 25471306) (.lf 30638265 30638265)) (.spT (.lf 25452335 25452335) (.lf 30624173 30624173)))) (.spT (.spC (.spT (.spC (.spT (.lf 13793436 13793436) (.lf 16381195 16381195)) (.spT (.lf 13778685 13778685) (.lf 16367674 16367674))) (.spC (.spT (.lf 18968953 18968953) (.lf 20198476 20322469)) (.spT (.lf 18956664 18956664) (.lf 20188628 20312621)))) (.spT (.spC (.spT (.lf 13764007 13764007) (.lf 16354231 16354231)) (.spT (.lf 13749401 13749401) (.lf 16340864 16340864))) (.spC (.spT (.lf 18944455 18944455) (.lf 20173774 20295361)) (.spT (.lf 18932327 18932327) (.lf 20163928 20285516))))) (.spC (.spT (.lf 25433731 25433731) (.lf 30610478 30610478)) (.spT (.lf 25415490 25415490) (.lf 30597176 30597176)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13734867 13734867) (.lf 16327573 16327573)) (.spT (.lf 13720405 13720405) (.lf 16314357 16314357))) (.spC (.spT (.lf 18920279 18920279) (.lf 20154135 20277635)) (.spT (.lf 18908310 18908310) (.lf 20144304 20267804)))) (.spT (.spC (.spT (.lf 13706014 13706014) (.lf 16301217 16301217)) (.spT (.lf 13691694 13691694) (.lf 16288151 16288151))) (.spC (.spT (.lf 18896420 18896420) (.lf 20129381 20257910)) (.spT (.lf 18884608 18884608) (.lf 20119547 20238243))))) (.spC (.spT (.lf 25397607 25397607) (.lf 30584264 30584264)) (.spT (.lf 25380078 25380078) (.lf 30571737 30571737)))) (.spT (.spC (.spT (.spC (.spT (.lf 13677444 13677444) (.lf 16275159 16275159)) (.spT (.lf 13663264 13663264) (.lf 16262241 16262241))) (.spC (.spT (.lf 18872874 18872874) (.lf 20109757 20232697)) (.spT (.lf 18861218 18861218) (.lf 20099933 20222873)))) (.spT (.spC (.spT (.lf 13649153 13649153) (.lf 16249396 16249396)) (.spT (.lf 13635112 13635112) (.lf 16236624 16236624))) (.spC (.spT (.lf 18849639 18849639) (.lf 20089989 20206581)) (.spT (.lf 18838136 18838136) (.lf 20080189 20196781))))) (.spC (.spT (.lf 25362901 25362901) (.lf 30559592 30559592)) (.spT (.lf 25346070 25346070) (.lf 30547824 30547824))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13621140 13621140) (.lf 16223925 16223925)) (.spT (.lf 13607236 13607236) (.lf 16211298 16211298))) (.spC (.spT (.lf 18826710 18826710) (.lf 20070446 20185816)) (.spT (.lf 18815360 18815360) (.lf 20060651 20176021)))) (.spT (.spC (.spT (.lf 13593400 13593400) (.lf 16198742 16198742)) (.spT (.lf 13579631 13579631) (.lf 16186258 16186258))) (.spC (.spT (.lf 18804085 18804085) (.lf 20050789 20166144)) (.spT (.lf 18792885 18792885) (.lf 20031218 20156359))))) (.spC (.spT (.lf 25329584 25329584) (.lf 30536430 30536430)) (.spT (.lf 25313437 25313437) (.lf 30525406 30525406)))) (.spT (.spC (.spT (.spC (.spT (.lf 13565930 13565930) (.lf 16173845 16173845)) (.spT (.lf 13552296 13552296) (.lf 16161502 16161502))) (.spC (.spT (.lf 18781760 18781760) (.lf 20027727 20143298)) (.spT (.lf 18770709 18770709) (.lf 20017957 20133529)))) (.spT (.spC (.spT (.lf 13538728 13538728) (.lf 16149230 16149230)) (.spT (.lf 13525226 13525226) (.lf 16137027 16137027))) (.spC (.spT (.lf 18759732 18759732) (.lf 20003128 20123754)) (.spT (.lf 18748828 18748828) (.lf 19993356 20113982))))) (.spC (.spT (.lf 25297627 25297627) (.lf 30514748 30514748)) (.spT (.lf 25282149 25282149) (.lf 30504452 30504452)))))) = true) :=
  ⟨c4_B0a_sub_166, c4_B0a_sub_167⟩
