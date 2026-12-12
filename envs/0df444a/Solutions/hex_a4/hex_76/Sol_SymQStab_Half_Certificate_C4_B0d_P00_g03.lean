-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:25:32.519593+00:00
-- url     : https://prove2.me/submissions/2f34c573-169d-4422-9141-577c581ec63a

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_17_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16209648 16209648) (.lf 17756239 18857927)) (.spT (.lf 16159186 16159186) (.lf 17712931 18805958))) (.spT (.lf 16084236 16084236) (.lf 17635382 18728442))) (.lf 21747561 23121359)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15985670 15985670) (.lf 17549405 18624426)) (.spT (.lf 15888631 15888631) (.lf 17446777 18521798))) (.lf 26442150 26442150)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15793084 15793084) (.lf 17353974 18420528)) (.spT (.lf 15698995 15698995) (.lf 17269321 18327409))) (.lf 26263253 26263253)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15606329 15606329) (.lf 17177432 18239572)) (.spT (.lf 15515056 15515056) (.lf 17093640 18139021))) (.lf 26090117 26090117)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15425144 15425144) (.lf 17003720 18045490)) (.spT (.lf 15336562 15336562) (.lf 16929288 17962787))) (.lf 25922479 25922479)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15249281 15249281) (.lf 16846826 17875862)) (.spT (.lf 15163272 15163272) (.lf 16764726 17777343))) (.lf 25760095 25760095)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15078507 15078507) (.lf 16683135 17696370)) (.spT (.lf 14994960 14994960) (.lf 16601674 17606763))) (.lf 25602732 25602732)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14912605 14912605) (.lf 16529014 17526021)) (.spT (.lf 14831415 14831415) (.lf 16448148 17445155))) (.lf 25450173 25450173)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p8 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14751367 14751367) (.lf 16369715 17359000)) (.spT (.lf 14672436 14672436) (.lf 16297813 17287098))) (.lf 25302212 25302212)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p9 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14594598 14594598) (.lf 16234103 17205420)) (.spT (.lf 14517832 14517832) (.lf 16155144 17126460))) (.lf 25158655 25158655)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p10 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14442115 14442115) (.lf 16076504 17049280)) (.spT (.lf 14367426 14367426) (.lf 16013766 16970858))) (.lf 25019318 25019318)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p11 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14293744 14293744) (.lf 15942912 16898347)) (.spT (.lf 14221048 14221048) (.lf 15873157 16813091))) (.lf 24884029 24884029)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p12 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14149318 14149318) (.lf 15803530 16734946)) (.spT (.lf 14078537 14078537) (.lf 15734216 16673334))) (.lf 24752624 24752624)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p13 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14008684 14008684) (.lf 15671889 16600798)) (.spT (.lf 13939741 13939741) (.lf 15610968 16532262))) (.lf 24624946 24624946)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p14 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13871691 13871691) (.lf 15557661 16473118)) (.spT (.lf 13804517 13804517) (.lf 15481991 16397448))) (.lf 24500850 24500850)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_17_p15 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13738201 13738201) (.lf 15414128 16327259)) (.spT (.lf 13672728 13672728) (.lf 15353975 16267106))) (.lf 24380195 24380195)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_17 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16209648 16209648) (.lf 17756239 18857927)) (.spT (.lf 16159186 16159186) (.lf 17712931 18805958))) (.spT (.lf 16084236 16084236) (.lf 17635382 18728442))) (.lf 21747561 23121359)) (.spT (.spC (.spT (.lf 15985670 15985670) (.lf 17549405 18624426)) (.spT (.lf 15888631 15888631) (.lf 17446777 18521798))) (.lf 26442150 26442150))) (.spC (.spT (.spC (.spT (.lf 15793084 15793084) (.lf 17353974 18420528)) (.spT (.lf 15698995 15698995) (.lf 17269321 18327409))) (.lf 26263253 26263253)) (.spT (.spC (.spT (.lf 15606329 15606329) (.lf 17177432 18239572)) (.spT (.lf 15515056 15515056) (.lf 17093640 18139021))) (.lf 26090117 26090117)))) (.spC (.spC (.spT (.spC (.spT (.lf 15425144 15425144) (.lf 17003720 18045490)) (.spT (.lf 15336562 15336562) (.lf 16929288 17962787))) (.lf 25922479 25922479)) (.spT (.spC (.spT (.lf 15249281 15249281) (.lf 16846826 17875862)) (.spT (.lf 15163272 15163272) (.lf 16764726 17777343))) (.lf 25760095 25760095))) (.spC (.spT (.spC (.spT (.lf 15078507 15078507) (.lf 16683135 17696370)) (.spT (.lf 14994960 14994960) (.lf 16601674 17606763))) (.lf 25602732 25602732)) (.spT (.spC (.spT (.lf 14912605 14912605) (.lf 16529014 17526021)) (.spT (.lf 14831415 14831415) (.lf 16448148 17445155))) (.lf 25450173 25450173))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14751367 14751367) (.lf 16369715 17359000)) (.spT (.lf 14672436 14672436) (.lf 16297813 17287098))) (.lf 25302212 25302212)) (.spT (.spC (.spT (.lf 14594598 14594598) (.lf 16234103 17205420)) (.spT (.lf 14517832 14517832) (.lf 16155144 17126460))) (.lf 25158655 25158655))) (.spC (.spT (.spC (.spT (.lf 14442115 14442115) (.lf 16076504 17049280)) (.spT (.lf 14367426 14367426) (.lf 16013766 16970858))) (.lf 25019318 25019318)) (.spT (.spC (.spT (.lf 14293744 14293744) (.lf 15942912 16898347)) (.spT (.lf 14221048 14221048) (.lf 15873157 16813091))) (.lf 24884029 24884029)))) (.spC (.spC (.spT (.spC (.spT (.lf 14149318 14149318) (.lf 15803530 16734946)) (.spT (.lf 14078537 14078537) (.lf 15734216 16673334))) (.lf 24752624 24752624)) (.spT (.spC (.spT (.lf 14008684 14008684) (.lf 15671889 16600798)) (.spT (.lf 13939741 13939741) (.lf 15610968 16532262))) (.lf 24624946 24624946))) (.spC (.spT (.spC (.spT (.lf 13871691 13871691) (.lf 15557661 16473118)) (.spT (.lf 13804517 13804517) (.lf 15481991 16397448))) (.lf 24500850 24500850)) (.spT (.spC (.spT (.lf 13738201 13738201) (.lf 15414128 16327259)) (.spT (.lf 13672728 13672728) (.lf 15353975 16267106))) (.lf 24380195 24380195)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩) (by decide +kernel) c4_B0d_sub_17_p0 c4_B0d_sub_17_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩) (by decide +kernel) c4_B0d_sub_17_p2 c4_B0d_sub_17_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩) (by decide +kernel) c4_B0d_sub_17_p4 c4_B0d_sub_17_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩) (by decide +kernel) c4_B0d_sub_17_p6 c4_B0d_sub_17_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩) (by decide +kernel) c4_B0d_sub_17_p8 c4_B0d_sub_17_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩) (by decide +kernel) c4_B0d_sub_17_p10 c4_B0d_sub_17_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩) (by decide +kernel) c4_B0d_sub_17_p12 c4_B0d_sub_17_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩) (by decide +kernel) c4_B0d_sub_17_p14 c4_B0d_sub_17_p15))))

private theorem c4_B0d_sub_18_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13608081 13608081) (.lf 15289781 16196799)) (.spT (.lf 13544244 13544244) (.lf 15229996 16129542))) (.lf 24262850 24262850)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13481203 13481203) (.lf 15170649 16067747)) (.spT (.lf 13418942 13418942) (.lf 15111215 16008312))) (.lf 24148688 24148688)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13357448 13357448) (.lf 15058885 15942563)) (.spT (.lf 13296705 13296705) (.lf 15000090 15876418))) (.lf 24037590 24037590)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13236701 13236701) (.lf 14947330 15815241)) (.spT (.lf 13177422 13177422) (.lf 14889113 15757023))) (.lf 23929443 23929443)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13118855 13118855) (.lf 14831729 15699453)) (.spT (.lf 13060986 13060986) (.lf 14773849 15641573))) (.lf 23824138 23824138)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13003804 13003804) (.lf 14722565 15581440)) (.spT (.lf 12947296 12947296) (.lf 14672342 15524042))) (.lf 23721574 23721574)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12891451 12891451) (.lf 14614307 15466310)) (.spT (.lf 12836257 12836257) (.lf 14564453 15409334))) (.lf 23621651 23621651)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12781702 12781702) (.lf 14526420 15361282)) (.spT (.lf 12727776 12727776) (.lf 14462955 15297817))) (.lf 23524276 23524276)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p8 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12674467 12674467) (.lf 14413503 15245063)) (.spT (.lf 12621766 12621766) (.lf 14364430 15195990))) (.lf 23429361 23429361)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p9 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12569661 12569661) (.lf 14315357 15141680)) (.spT (.lf 12518143 12518143) (.lf 14266523 15085870))) (.lf 23336821 23336821)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p10 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12467201 12467201) (.lf 14218081 15038694)) (.spT (.lf 12416827 12416827) (.lf 14169484 14983154))) (.lf 23246574 23246574)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p11 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12367011 12367011) (.lf 14121225 14934151)) (.spT (.lf 12317743 12317743) (.lf 14065956 14878882))) (.lf 23158543 23158543)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p12 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12269014 12269014) (.lf 14029038 14834222)) (.spT (.lf 12220816 12220816) (.lf 13987978 14786318))) (.lf 23072654 23072654)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p13 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12173140 12173140) (.lf 13940284 14742479)) (.spT (.lf 12125978 12125978) (.lf 13892590 14687972))) (.lf 22988836 22988836)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p14 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12079321 12079321) (.lf 13855883 14644762)) (.spT (.lf 12033161 12033161) (.lf 13808708 14597587))) (.lf 22907022 22907022)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_18_p15 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11987490 11987490) (.lf 13761586 14543277)) (.spT (.lf 11942301 11942301) (.lf 13721308 14502999))) (.lf 22827146 22827146)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_18 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13608081 13608081) (.lf 15289781 16196799)) (.spT (.lf 13544244 13544244) (.lf 15229996 16129542))) (.lf 24262850 24262850)) (.spT (.spC (.spT (.lf 13481203 13481203) (.lf 15170649 16067747)) (.spT (.lf 13418942 13418942) (.lf 15111215 16008312))) (.lf 24148688 24148688))) (.spC (.spT (.spC (.spT (.lf 13357448 13357448) (.lf 15058885 15942563)) (.spT (.lf 13296705 13296705) (.lf 15000090 15876418))) (.lf 24037590 24037590)) (.spT (.spC (.spT (.lf 13236701 13236701) (.lf 14947330 15815241)) (.spT (.lf 13177422 13177422) (.lf 14889113 15757023))) (.lf 23929443 23929443)))) (.spC (.spC (.spT (.spC (.spT (.lf 13118855 13118855) (.lf 14831729 15699453)) (.spT (.lf 13060986 13060986) (.lf 14773849 15641573))) (.lf 23824138 23824138)) (.spT (.spC (.spT (.lf 13003804 13003804) (.lf 14722565 15581440)) (.spT (.lf 12947296 12947296) (.lf 14672342 15524042))) (.lf 23721574 23721574))) (.spC (.spT (.spC (.spT (.lf 12891451 12891451) (.lf 14614307 15466310)) (.spT (.lf 12836257 12836257) (.lf 14564453 15409334))) (.lf 23621651 23621651)) (.spT (.spC (.spT (.lf 12781702 12781702) (.lf 14526420 15361282)) (.spT (.lf 12727776 12727776) (.lf 14462955 15297817))) (.lf 23524276 23524276))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12674467 12674467) (.lf 14413503 15245063)) (.spT (.lf 12621766 12621766) (.lf 14364430 15195990))) (.lf 23429361 23429361)) (.spT (.spC (.spT (.lf 12569661 12569661) (.lf 14315357 15141680)) (.spT (.lf 12518143 12518143) (.lf 14266523 15085870))) (.lf 23336821 23336821))) (.spC (.spT (.spC (.spT (.lf 12467201 12467201) (.lf 14218081 15038694)) (.spT (.lf 12416827 12416827) (.lf 14169484 14983154))) (.lf 23246574 23246574)) (.spT (.spC (.spT (.lf 12367011 12367011) (.lf 14121225 14934151)) (.spT (.lf 12317743 12317743) (.lf 14065956 14878882))) (.lf 23158543 23158543)))) (.spC (.spC (.spT (.spC (.spT (.lf 12269014 12269014) (.lf 14029038 14834222)) (.spT (.lf 12220816 12220816) (.lf 13987978 14786318))) (.lf 23072654 23072654)) (.spT (.spC (.spT (.lf 12173140 12173140) (.lf 13940284 14742479)) (.spT (.lf 12125978 12125978) (.lf 13892590 14687972))) (.lf 22988836 22988836))) (.spC (.spT (.spC (.spT (.lf 12079321 12079321) (.lf 13855883 14644762)) (.spT (.lf 12033161 12033161) (.lf 13808708 14597587))) (.lf 22907022 22907022)) (.spT (.spC (.spT (.lf 11987490 11987490) (.lf 13761586 14543277)) (.spT (.lf 11942301 11942301) (.lf 13721308 14502999))) (.lf 22827146 22827146)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩) (by decide +kernel) c4_B0d_sub_18_p0 c4_B0d_sub_18_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩) (by decide +kernel) c4_B0d_sub_18_p2 c4_B0d_sub_18_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩) (by decide +kernel) c4_B0d_sub_18_p4 c4_B0d_sub_18_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩) (by decide +kernel) c4_B0d_sub_18_p6 c4_B0d_sub_18_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩) (by decide +kernel) c4_B0d_sub_18_p8 c4_B0d_sub_18_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩) (by decide +kernel) c4_B0d_sub_18_p10 c4_B0d_sub_18_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩) (by decide +kernel) c4_B0d_sub_18_p12 c4_B0d_sub_18_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩) (by decide +kernel) c4_B0d_sub_18_p14 c4_B0d_sub_18_p15))))

private theorem c4_B0d_sub_19_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11897586 11897586) (.lf 13675926 14460106)) (.spT (.lf 11853338 11853338) (.lf 13635938 14406789))) (.lf 22097151 23383381)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_19_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11809549 11809549) (.lf 13601011 14368810)) (.spT (.lf 11766212 11766212) (.lf 13561281 14329080))) (.lf 22045775 23313632)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_19_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11723321 11723321) (.lf 13514974 14275645)) (.spT (.lf 11680868 11680868) (.lf 13482010 14242681))) (.lf 21949061 23250466)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_19_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11638846 11638846) (.lf 13436016 14195644)) (.spT (.lf 11597250 11597250) (.lf 13396614 14149675))) (.lf 21863490 23155177)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_19_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11556073 11556073) (.lf 13360668 14114459)) (.spT (.lf 11515308 11515308) (.lf 13321640 14068926))) (.spC (.lf 21836502 23083981) (.lf 21836502 23083981))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_19_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11474949 11474949) (.lf 13282662 14028874)) (.spT (.lf 11133594 11763279) (.lf 13256745 13989998))) (.spC (.lf 21751370 23023544) (.lf 21751370 23023544))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_19_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11099450 11730554) (.lf 13216090 13950444)) (.spT (.lf 11061605 11641611) (.lf 13171028 13905382))) (.spC (.lf 21666569 22937676) (.lf 21666569 22937676))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_19_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 11032980 11610423) (.lf 11032980 11610423)) (.lf 13136944 13868335)) (.spT (.spC (.lf 11000751 11585039) (.lf 10968523 11574296)) (.lf 15661279 15661279))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_19_p8 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20077461 20077461) (.lf 21639395 22900941)) (.spT (.lf 20043515 20043515) (.lf 21607682 22858656))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_19 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11897586 11897586) (.lf 13675926 14460106)) (.spT (.lf 11853338 11853338) (.lf 13635938 14406789))) (.lf 22097151 23383381)) (.spT (.spC (.spT (.lf 11809549 11809549) (.lf 13601011 14368810)) (.spT (.lf 11766212 11766212) (.lf 13561281 14329080))) (.lf 22045775 23313632))) (.spC (.spT (.spC (.spT (.lf 11723321 11723321) (.lf 13514974 14275645)) (.spT (.lf 11680868 11680868) (.lf 13482010 14242681))) (.lf 21949061 23250466)) (.spT (.spC (.spT (.lf 11638846 11638846) (.lf 13436016 14195644)) (.spT (.lf 11597250 11597250) (.lf 13396614 14149675))) (.lf 21863490 23155177)))) (.spC (.spC (.spT (.spC (.spT (.lf 11556073 11556073) (.lf 13360668 14114459)) (.spT (.lf 11515308 11515308) (.lf 13321640 14068926))) (.spC (.lf 21836502 23083981) (.lf 21836502 23083981))) (.spT (.spC (.spT (.lf 11474949 11474949) (.lf 13282662 14028874)) (.spT (.lf 11133594 11763279) (.lf 13256745 13989998))) (.spC (.lf 21751370 23023544) (.lf 21751370 23023544)))) (.spC (.spT (.spC (.spT (.lf 11099450 11730554) (.lf 13216090 13950444)) (.spT (.lf 11061605 11641611) (.lf 13171028 13905382))) (.spC (.lf 21666569 22937676) (.lf 21666569 22937676))) (.spT (.spC (.spT (.spC (.lf 11032980 11610423) (.lf 11032980 11610423)) (.lf 13136944 13868335)) (.spT (.spC (.lf 11000751 11585039) (.lf 10968523 11574296)) (.lf 15661279 15661279))) (.spC (.spT (.lf 20077461 20077461) (.lf 21639395 22900941)) (.spT (.lf 20043515 20043515) (.lf 21607682 22858656))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) c4_B0d_sub_19_p0 c4_B0d_sub_19_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) c4_B0d_sub_19_p2 c4_B0d_sub_19_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) c4_B0d_sub_19_p4 c4_B0d_sub_19_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) c4_B0d_sub_19_p6 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_19_p7 c4_B0d_sub_19_p8))))

private theorem c4_B0d_sub_20_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 10928299 11550168) (.lf 10928299 11550168)) (.lf 15625467 15625467)) (.spT (.spC (.lf 10896345 11518512) (.spT (.lf 10097149 10097149) (.lf 10891024 11491910))) (.lf 15590017 15590017))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_20_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20009933 20009933) (.lf 21576288 22828383)) (.spT (.lf 19976711 19976711) (.lf 21544698 22796792))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_20_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10078213 10078213) (.lf 10875084 11472029)) (.spT (.lf 10059367 10059367) (.lf 10853864 11456114))) (.lf 15554926 15554926)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_20_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10040609 10040609) (.lf 10843223 11437528)) (.spT (.lf 10021940 10021940) (.lf 10822066 11416370))) (.lf 15520186 15520186)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_20_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19943843 19943843) (.lf 21502659 22753699)) (.spT (.lf 19911324 19911324) (.lf 21481681 22722232))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_20_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10003359 10003359) (.lf 10799361 11394669)) (.spT (.lf 9984865 9984865) (.lf 10788805 11384112))) (.lf 15485795 15485795)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_20_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9966457 9966457) (.lf 10767753 11355155)) (.spT (.lf 9948135 9948135) (.lf 10746702 11344630))) (.lf 15451746 15451746)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_20_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19879150 19879150) (.lf 21452446 22694166)) (.spT (.lf 19847314 19847314) (.lf 21421036 22662757))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_20_p8 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9929898 9929898) (.lf 10734536 11324144)) (.spT (.lf 9911745 9911745) (.lf 10718789 11303147))) (.lf 15418034 15418034)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_20_p9 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9893677 9893677) (.lf 10697915 11293127)) (.spT (.lf 9875692 9875692) (.lf 10676979 11272192))) (.lf 15384656 15384656)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_20_p10 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19815813 19815813) (.lf 21391806 22626213)) (.spT (.lf 19784641 19784641) (.lf 21370916 22594877))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_20 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 10928299 11550168) (.lf 10928299 11550168)) (.lf 15625467 15625467)) (.spT (.spC (.lf 10896345 11518512) (.spT (.lf 10097149 10097149) (.lf 10891024 11491910))) (.lf 15590017 15590017))) (.spC (.spT (.lf 20009933 20009933) (.lf 21576288 22828383)) (.spT (.lf 19976711 19976711) (.lf 21544698 22796792)))) (.spT (.spC (.spT (.spC (.spT (.lf 10078213 10078213) (.lf 10875084 11472029)) (.spT (.lf 10059367 10059367) (.lf 10853864 11456114))) (.lf 15554926 15554926)) (.spT (.spC (.spT (.lf 10040609 10040609) (.lf 10843223 11437528)) (.spT (.lf 10021940 10021940) (.lf 10822066 11416370))) (.lf 15520186 15520186))) (.spC (.spT (.lf 19943843 19943843) (.lf 21502659 22753699)) (.spT (.lf 19911324 19911324) (.lf 21481681 22722232))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10003359 10003359) (.lf 10799361 11394669)) (.spT (.lf 9984865 9984865) (.lf 10788805 11384112))) (.lf 15485795 15485795)) (.spT (.spC (.spT (.lf 9966457 9966457) (.lf 10767753 11355155)) (.spT (.lf 9948135 9948135) (.lf 10746702 11344630))) (.lf 15451746 15451746))) (.spC (.spT (.lf 19879150 19879150) (.lf 21452446 22694166)) (.spT (.lf 19847314 19847314) (.lf 21421036 22662757)))) (.spT (.spC (.spT (.spC (.spT (.lf 9929898 9929898) (.lf 10734536 11324144)) (.spT (.lf 9911745 9911745) (.lf 10718789 11303147))) (.lf 15418034 15418034)) (.spT (.spC (.spT (.lf 9893677 9893677) (.lf 10697915 11293127)) (.spT (.lf 9875692 9875692) (.lf 10676979 11272192))) (.lf 15384656 15384656))) (.spC (.spT (.lf 19815813 19815813) (.lf 21391806 22626213)) (.spT (.lf 19784641 19784641) (.lf 21370916 22594877)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_20_p0 c4_B0d_sub_20_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩) (by decide +kernel) c4_B0d_sub_20_p2 c4_B0d_sub_20_p3) c4_B0d_sub_20_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩) (by decide +kernel) c4_B0d_sub_20_p5 c4_B0d_sub_20_p6) c4_B0d_sub_20_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩) (by decide +kernel) c4_B0d_sub_20_p8 c4_B0d_sub_20_p9) c4_B0d_sub_20_p10)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16209648 16209648) (.lf 17756239 18857927)) (.spT (.lf 16159186 16159186) (.lf 17712931 18805958))) (.spT (.lf 16084236 16084236) (.lf 17635382 18728442))) (.lf 21747561 23121359)) (.spT (.spC (.spT (.lf 15985670 15985670) (.lf 17549405 18624426)) (.spT (.lf 15888631 15888631) (.lf 17446777 18521798))) (.lf 26442150 26442150))) (.spC (.spT (.spC (.spT (.lf 15793084 15793084) (.lf 17353974 18420528)) (.spT (.lf 15698995 15698995) (.lf 17269321 18327409))) (.lf 26263253 26263253)) (.spT (.spC (.spT (.lf 15606329 15606329) (.lf 17177432 18239572)) (.spT (.lf 15515056 15515056) (.lf 17093640 18139021))) (.lf 26090117 26090117)))) (.spC (.spC (.spT (.spC (.spT (.lf 15425144 15425144) (.lf 17003720 18045490)) (.spT (.lf 15336562 15336562) (.lf 16929288 17962787))) (.lf 25922479 25922479)) (.spT (.spC (.spT (.lf 15249281 15249281) (.lf 16846826 17875862)) (.spT (.lf 15163272 15163272) (.lf 16764726 17777343))) (.lf 25760095 25760095))) (.spC (.spT (.spC (.spT (.lf 15078507 15078507) (.lf 16683135 17696370)) (.spT (.lf 14994960 14994960) (.lf 16601674 17606763))) (.lf 25602732 25602732)) (.spT (.spC (.spT (.lf 14912605 14912605) (.lf 16529014 17526021)) (.spT (.lf 14831415 14831415) (.lf 16448148 17445155))) (.lf 25450173 25450173))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14751367 14751367) (.lf 16369715 17359000)) (.spT (.lf 14672436 14672436) (.lf 16297813 17287098))) (.lf 25302212 25302212)) (.spT (.spC (.spT (.lf 14594598 14594598) (.lf 16234103 17205420)) (.spT (.lf 14517832 14517832) (.lf 16155144 17126460))) (.lf 25158655 25158655))) (.spC (.spT (.spC (.spT (.lf 14442115 14442115) (.lf 16076504 17049280)) (.spT (.lf 14367426 14367426) (.lf 16013766 16970858))) (.lf 25019318 25019318)) (.spT (.spC (.spT (.lf 14293744 14293744) (.lf 15942912 16898347)) (.spT (.lf 14221048 14221048) (.lf 15873157 16813091))) (.lf 24884029 24884029)))) (.spC (.spC (.spT (.spC (.spT (.lf 14149318 14149318) (.lf 15803530 16734946)) (.spT (.lf 14078537 14078537) (.lf 15734216 16673334))) (.lf 24752624 24752624)) (.spT (.spC (.spT (.lf 14008684 14008684) (.lf 15671889 16600798)) (.spT (.lf 13939741 13939741) (.lf 15610968 16532262))) (.lf 24624946 24624946))) (.spC (.spT (.spC (.spT (.lf 13871691 13871691) (.lf 15557661 16473118)) (.spT (.lf 13804517 13804517) (.lf 15481991 16397448))) (.lf 24500850 24500850)) (.spT (.spC (.spT (.lf 13738201 13738201) (.lf 15414128 16327259)) (.spT (.lf 13672728 13672728) (.lf 15353975 16267106))) (.lf 24380195 24380195)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13608081 13608081) (.lf 15289781 16196799)) (.spT (.lf 13544244 13544244) (.lf 15229996 16129542))) (.lf 24262850 24262850)) (.spT (.spC (.spT (.lf 13481203 13481203) (.lf 15170649 16067747)) (.spT (.lf 13418942 13418942) (.lf 15111215 16008312))) (.lf 24148688 24148688))) (.spC (.spT (.spC (.spT (.lf 13357448 13357448) (.lf 15058885 15942563)) (.spT (.lf 13296705 13296705) (.lf 15000090 15876418))) (.lf 24037590 24037590)) (.spT (.spC (.spT (.lf 13236701 13236701) (.lf 14947330 15815241)) (.spT (.lf 13177422 13177422) (.lf 14889113 15757023))) (.lf 23929443 23929443)))) (.spC (.spC (.spT (.spC (.spT (.lf 13118855 13118855) (.lf 14831729 15699453)) (.spT (.lf 13060986 13060986) (.lf 14773849 15641573))) (.lf 23824138 23824138)) (.spT (.spC (.spT (.lf 13003804 13003804) (.lf 14722565 15581440)) (.spT (.lf 12947296 12947296) (.lf 14672342 15524042))) (.lf 23721574 23721574))) (.spC (.spT (.spC (.spT (.lf 12891451 12891451) (.lf 14614307 15466310)) (.spT (.lf 12836257 12836257) (.lf 14564453 15409334))) (.lf 23621651 23621651)) (.spT (.spC (.spT (.lf 12781702 12781702) (.lf 14526420 15361282)) (.spT (.lf 12727776 12727776) (.lf 14462955 15297817))) (.lf 23524276 23524276))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12674467 12674467) (.lf 14413503 15245063)) (.spT (.lf 12621766 12621766) (.lf 14364430 15195990))) (.lf 23429361 23429361)) (.spT (.spC (.spT (.lf 12569661 12569661) (.lf 14315357 15141680)) (.spT (.lf 12518143 12518143) (.lf 14266523 15085870))) (.lf 23336821 23336821))) (.spC (.spT (.spC (.spT (.lf 12467201 12467201) (.lf 14218081 15038694)) (.spT (.lf 12416827 12416827) (.lf 14169484 14983154))) (.lf 23246574 23246574)) (.spT (.spC (.spT (.lf 12367011 12367011) (.lf 14121225 14934151)) (.spT (.lf 12317743 12317743) (.lf 14065956 14878882))) (.lf 23158543 23158543)))) (.spC (.spC (.spT (.spC (.spT (.lf 12269014 12269014) (.lf 14029038 14834222)) (.spT (.lf 12220816 12220816) (.lf 13987978 14786318))) (.lf 23072654 23072654)) (.spT (.spC (.spT (.lf 12173140 12173140) (.lf 13940284 14742479)) (.spT (.lf 12125978 12125978) (.lf 13892590 14687972))) (.lf 22988836 22988836))) (.spC (.spT (.spC (.spT (.lf 12079321 12079321) (.lf 13855883 14644762)) (.spT (.lf 12033161 12033161) (.lf 13808708 14597587))) (.lf 22907022 22907022)) (.spT (.spC (.spT (.lf 11987490 11987490) (.lf 13761586 14543277)) (.spT (.lf 11942301 11942301) (.lf 13721308 14502999))) (.lf 22827146 22827146)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11897586 11897586) (.lf 13675926 14460106)) (.spT (.lf 11853338 11853338) (.lf 13635938 14406789))) (.lf 22097151 23383381)) (.spT (.spC (.spT (.lf 11809549 11809549) (.lf 13601011 14368810)) (.spT (.lf 11766212 11766212) (.lf 13561281 14329080))) (.lf 22045775 23313632))) (.spC (.spT (.spC (.spT (.lf 11723321 11723321) (.lf 13514974 14275645)) (.spT (.lf 11680868 11680868) (.lf 13482010 14242681))) (.lf 21949061 23250466)) (.spT (.spC (.spT (.lf 11638846 11638846) (.lf 13436016 14195644)) (.spT (.lf 11597250 11597250) (.lf 13396614 14149675))) (.lf 21863490 23155177)))) (.spC (.spC (.spT (.spC (.spT (.lf 11556073 11556073) (.lf 13360668 14114459)) (.spT (.lf 11515308 11515308) (.lf 13321640 14068926))) (.spC (.lf 21836502 23083981) (.lf 21836502 23083981))) (.spT (.spC (.spT (.lf 11474949 11474949) (.lf 13282662 14028874)) (.spT (.lf 11133594 11763279) (.lf 13256745 13989998))) (.spC (.lf 21751370 23023544) (.lf 21751370 23023544)))) (.spC (.spT (.spC (.spT (.lf 11099450 11730554) (.lf 13216090 13950444)) (.spT (.lf 11061605 11641611) (.lf 13171028 13905382))) (.spC (.lf 21666569 22937676) (.lf 21666569 22937676))) (.spT (.spC (.spT (.spC (.lf 11032980 11610423) (.lf 11032980 11610423)) (.lf 13136944 13868335)) (.spT (.spC (.lf 11000751 11585039) (.lf 10968523 11574296)) (.lf 15661279 15661279))) (.spC (.spT (.lf 20077461 20077461) (.lf 21639395 22900941)) (.spT (.lf 20043515 20043515) (.lf 21607682 22858656))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 10928299 11550168) (.lf 10928299 11550168)) (.lf 15625467 15625467)) (.spT (.spC (.lf 10896345 11518512) (.spT (.lf 10097149 10097149) (.lf 10891024 11491910))) (.lf 15590017 15590017))) (.spC (.spT (.lf 20009933 20009933) (.lf 21576288 22828383)) (.spT (.lf 19976711 19976711) (.lf 21544698 22796792)))) (.spT (.spC (.spT (.spC (.spT (.lf 10078213 10078213) (.lf 10875084 11472029)) (.spT (.lf 10059367 10059367) (.lf 10853864 11456114))) (.lf 15554926 15554926)) (.spT (.spC (.spT (.lf 10040609 10040609) (.lf 10843223 11437528)) (.spT (.lf 10021940 10021940) (.lf 10822066 11416370))) (.lf 15520186 15520186))) (.spC (.spT (.lf 19943843 19943843) (.lf 21502659 22753699)) (.spT (.lf 19911324 19911324) (.lf 21481681 22722232))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10003359 10003359) (.lf 10799361 11394669)) (.spT (.lf 9984865 9984865) (.lf 10788805 11384112))) (.lf 15485795 15485795)) (.spT (.spC (.spT (.lf 9966457 9966457) (.lf 10767753 11355155)) (.spT (.lf 9948135 9948135) (.lf 10746702 11344630))) (.lf 15451746 15451746))) (.spC (.spT (.lf 19879150 19879150) (.lf 21452446 22694166)) (.spT (.lf 19847314 19847314) (.lf 21421036 22662757)))) (.spT (.spC (.spT (.spC (.spT (.lf 9929898 9929898) (.lf 10734536 11324144)) (.spT (.lf 9911745 9911745) (.lf 10718789 11303147))) (.lf 15418034 15418034)) (.spT (.spC (.spT (.lf 9893677 9893677) (.lf 10697915 11293127)) (.spT (.lf 9875692 9875692) (.lf 10676979 11272192))) (.lf 15384656 15384656))) (.spC (.spT (.lf 19815813 19815813) (.lf 21391806 22626213)) (.spT (.lf 19784641 19784641) (.lf 21370916 22594877)))))) = true) :=
  ⟨c4_B0d_sub_17, c4_B0d_sub_18, c4_B0d_sub_19, c4_B0d_sub_20⟩
