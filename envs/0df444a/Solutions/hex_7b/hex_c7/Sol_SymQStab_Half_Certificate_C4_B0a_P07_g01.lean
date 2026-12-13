-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P07_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:35.264939+00:00
-- url     : https://prove2.me/submissions/e5680854-1551-4709-b38b-ed2e20b70fa1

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

private theorem c4_B0a_sub_110_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216660824200288285523848462336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9506267 9506267) (.lf 10096143 10153278)) (.spT (.lf 9499367 9499367) (.lf 10091218 10148353))) (.lf 12599880 12599880)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216660824200288285523848462336, 0, true⟩ ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9492480 9492480) (.lf 10081373 10142229)) (.spT (.lf 9485609 9485609) (.lf 10076453 10137309))) (.lf 12585645 12585645)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15077532 15077532) (.lf 16262538 16369246)) (.spT (.lf 15062927 15062927) (.lf 16246649 16353357))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423216699509826515953657439059968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9478751 9478751) (.lf 10066545 10127449)) (.spT (.lf 9471908 9471908) (.lf 10061632 10122536))) (.lf 12571474 12571474)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216699509826515953657439059968, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9465079 9465079) (.lf 10051816 10112726)) (.spT (.lf 9458265 9458265) (.lf 10046908 10107818))) (.lf 12557367 12557367)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15048391 15048391) (.lf 16238627 16340448)) (.spT (.lf 15033924 15033924) (.lf 16222776 16324597))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21263886 21263886) (.lf 26218818 26218818)) (.spT (.lf 21232991 21232991) (.lf 26186464 26186464))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216738195452743621791029657600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9451465 9451465) (.lf 10042055 10103159)) (.spT (.lf 9444679 9444679) (.lf 10032248 10093352))) (.lf 12543323 12543323)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216738195452743621791029657600, 0, true⟩ ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9437907 9437907) (.lf 10027359 10088472)) (.spT (.lf 9431149 9431149) (.lf 10017567 10078680))) (.lf 12529343 12529343)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15019526 15019526) (.lf 16207031 16308972)) (.spT (.lf 15005196 15005196) (.lf 16191211 16293153))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423216776881078971289924620255232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9424405 9424405) (.lf 10011380 10072532)) (.spT (.lf 9417676 9417676) (.lf 10006494 10067646))) (.lf 12515425 12515425)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216776881078971289924620255232, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9410960 9410960) (.lf 9997934 10059101)) (.spT (.lf 9404258 9404258) (.lf 9993050 10054217))) (.lf 12501569 12501569)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14990934 14990934) (.lf 16175256 16277151)) (.spT (.lf 14976738 14976738) (.lf 16159476 16261371))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_110_p13 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21202421 21202421) (.lf 26154476 26154476)) (.spT (.lf 21172173 21172173) (.lf 26122850 26122850))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_110 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9506267 9506267) (.lf 10096143 10153278)) (.spT (.lf 9499367 9499367) (.lf 10091218 10148353))) (.lf 12599880 12599880)) (.spT (.spC (.spT (.lf 9492480 9492480) (.lf 10081373 10142229)) (.spT (.lf 9485609 9485609) (.lf 10076453 10137309))) (.lf 12585645 12585645))) (.spC (.spT (.lf 15077532 15077532) (.lf 16262538 16369246)) (.spT (.lf 15062927 15062927) (.lf 16246649 16353357)))) (.spT (.spC (.spT (.spC (.spT (.lf 9478751 9478751) (.lf 10066545 10127449)) (.spT (.lf 9471908 9471908) (.lf 10061632 10122536))) (.lf 12571474 12571474)) (.spT (.spC (.spT (.lf 9465079 9465079) (.lf 10051816 10112726)) (.spT (.lf 9458265 9458265) (.lf 10046908 10107818))) (.lf 12557367 12557367))) (.spC (.spT (.lf 15048391 15048391) (.lf 16238627 16340448)) (.spT (.lf 15033924 15033924) (.lf 16222776 16324597))))) (.spC (.spT (.lf 21263886 21263886) (.lf 26218818 26218818)) (.spT (.lf 21232991 21232991) (.lf 26186464 26186464)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9451465 9451465) (.lf 10042055 10103159)) (.spT (.lf 9444679 9444679) (.lf 10032248 10093352))) (.lf 12543323 12543323)) (.spT (.spC (.spT (.lf 9437907 9437907) (.lf 10027359 10088472)) (.spT (.lf 9431149 9431149) (.lf 10017567 10078680))) (.lf 12529343 12529343))) (.spC (.spT (.lf 15019526 15019526) (.lf 16207031 16308972)) (.spT (.lf 15005196 15005196) (.lf 16191211 16293153)))) (.spT (.spC (.spT (.spC (.spT (.lf 9424405 9424405) (.lf 10011380 10072532)) (.spT (.lf 9417676 9417676) (.lf 10006494 10067646))) (.lf 12515425 12515425)) (.spT (.spC (.spT (.lf 9410960 9410960) (.lf 9997934 10059101)) (.spT (.lf 9404258 9404258) (.lf 9993050 10054217))) (.lf 12501569 12501569))) (.spC (.spT (.lf 14990934 14990934) (.lf 16175256 16277151)) (.spT (.lf 14976738 14976738) (.lf 16159476 16261371))))) (.spC (.spT (.lf 21202421 21202421) (.lf 26154476 26154476)) (.spT (.lf 21172173 21172173) (.lf 26122850 26122850))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216660824200288285523848462336, 0, true⟩) (by decide +kernel) c4_B0a_sub_110_p0 c4_B0a_sub_110_p1) c4_B0a_sub_110_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216699509826515953657439059968, 0, true⟩) (by decide +kernel) c4_B0a_sub_110_p3 c4_B0a_sub_110_p4) c4_B0a_sub_110_p5)) c4_B0a_sub_110_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216738195452743621791029657600, 0, true⟩) (by decide +kernel) c4_B0a_sub_110_p7 c4_B0a_sub_110_p8) c4_B0a_sub_110_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216776881078971289924620255232, 0, true⟩) (by decide +kernel) c4_B0a_sub_110_p10 c4_B0a_sub_110_p11) c4_B0a_sub_110_p12)) c4_B0a_sub_110_p13))

private theorem c4_B0a_sub_111_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216815566705198958058210852864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9397570 9397570) (.lf 9984059 10045249)) (.spT (.lf 9390896 9390896) (.lf 9979182 10040371))) (.lf 12487775 12487775)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216815566705198958058210852864, 0, true⟩ ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9384236 9384236) (.lf 9971879 10029420)) (.spT (.lf 9377589 9377589) (.lf 9967017 10024558))) (.lf 12474042 12474042)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14962610 14962610) (.lf 16144929 16246790)) (.spT (.lf 14948548 14948548) (.lf 16137049 16238911))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423216854252331426626191801450496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9370957 9370957) (.lf 9958531 10019769)) (.spT (.lf 9364338 9364338) (.lf 9953671 10014908))) (.lf 12460371 12460371)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216854252331426626191801450496, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9357732 9357732) (.lf 9947581 10005184)) (.spT (.lf 9351140 9351140) (.lf 9942731 10000334))) (.lf 12446760 12446760)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14934552 14934552) (.lf 16121310 16223125)) (.spT (.lf 14920621 14920621) (.lf 16105589 16207405))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21142244 21142244) (.lf 26091582 26091582)) (.spT (.lf 21112628 21112628) (.lf 26060668 26060668))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216892937957654294325392048128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9344562 9344562) (.lf 9934233 9990824)) (.spT (.lf 9337997 9337997) (.lf 9929384 9985976))) (.lf 12433210 12433210)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216892937957654294325392048128, 0, true⟩ ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9331446 9331446) (.lf 9918466 9976280)) (.spT (.lf 9324908 9324908) (.lf 9913628 9971442))) (.lf 12419720 12419720)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14906756 14906756) (.lf 16092900 16194822)) (.spT (.lf 14892955 14892955) (.lf 16077184 16179107))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423216931623583881962458982645760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9318383 9318383) (.lf 9909364 9967196)) (.spT (.lf 9311872 9311872) (.lf 9899701 9957533))) (.lf 12406289 12406289)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216931623583881962458982645760, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9305374 9305374) (.lf 9894869 9952711)) (.spT (.lf 9298890 9298890) (.lf 9890043 9947885))) (.lf 12392917 12392917)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14879219 14879219) (.lf 16061499 16163385)) (.spT (.lf 14865547 14865547) (.lf 16053656 16155542))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_111_p13 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21083323 21083323) (.lf 26030103 26030103)) (.spT (.lf 21054324 21054324) (.lf 25999883 25999883))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_111 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9397570 9397570) (.lf 9984059 10045249)) (.spT (.lf 9390896 9390896) (.lf 9979182 10040371))) (.lf 12487775 12487775)) (.spT (.spC (.spT (.lf 9384236 9384236) (.lf 9971879 10029420)) (.spT (.lf 9377589 9377589) (.lf 9967017 10024558))) (.lf 12474042 12474042))) (.spC (.spT (.lf 14962610 14962610) (.lf 16144929 16246790)) (.spT (.lf 14948548 14948548) (.lf 16137049 16238911)))) (.spT (.spC (.spT (.spC (.spT (.lf 9370957 9370957) (.lf 9958531 10019769)) (.spT (.lf 9364338 9364338) (.lf 9953671 10014908))) (.lf 12460371 12460371)) (.spT (.spC (.spT (.lf 9357732 9357732) (.lf 9947581 10005184)) (.spT (.lf 9351140 9351140) (.lf 9942731 10000334))) (.lf 12446760 12446760))) (.spC (.spT (.lf 14934552 14934552) (.lf 16121310 16223125)) (.spT (.lf 14920621 14920621) (.lf 16105589 16207405))))) (.spC (.spT (.lf 21142244 21142244) (.lf 26091582 26091582)) (.spT (.lf 21112628 21112628) (.lf 26060668 26060668)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9344562 9344562) (.lf 9934233 9990824)) (.spT (.lf 9337997 9337997) (.lf 9929384 9985976))) (.lf 12433210 12433210)) (.spT (.spC (.spT (.lf 9331446 9331446) (.lf 9918466 9976280)) (.spT (.lf 9324908 9324908) (.lf 9913628 9971442))) (.lf 12419720 12419720))) (.spC (.spT (.lf 14906756 14906756) (.lf 16092900 16194822)) (.spT (.lf 14892955 14892955) (.lf 16077184 16179107)))) (.spT (.spC (.spT (.spC (.spT (.lf 9318383 9318383) (.lf 9909364 9967196)) (.spT (.lf 9311872 9311872) (.lf 9899701 9957533))) (.lf 12406289 12406289)) (.spT (.spC (.spT (.lf 9305374 9305374) (.lf 9894869 9952711)) (.spT (.lf 9298890 9298890) (.lf 9890043 9947885))) (.lf 12392917 12392917))) (.spC (.spT (.lf 14879219 14879219) (.lf 16061499 16163385)) (.spT (.lf 14865547 14865547) (.lf 16053656 16155542))))) (.spC (.spT (.lf 21083323 21083323) (.lf 26030103 26030103)) (.spT (.lf 21054324 21054324) (.lf 25999883 25999883))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216815566705198958058210852864, 0, true⟩) (by decide +kernel) c4_B0a_sub_111_p0 c4_B0a_sub_111_p1) c4_B0a_sub_111_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216854252331426626191801450496, 0, true⟩) (by decide +kernel) c4_B0a_sub_111_p3 c4_B0a_sub_111_p4) c4_B0a_sub_111_p5)) c4_B0a_sub_111_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216892937957654294325392048128, 0, true⟩) (by decide +kernel) c4_B0a_sub_111_p7 c4_B0a_sub_111_p8) c4_B0a_sub_111_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216931623583881962458982645760, 0, true⟩) (by decide +kernel) c4_B0a_sub_111_p10 c4_B0a_sub_111_p11) c4_B0a_sub_111_p12)) c4_B0a_sub_111_p13))

private theorem c4_B0a_sub_112_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423216970309210109630592573243392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9292418 9292418) (.lf 9880980 9937842)) (.spT (.lf 9285960 9285960) (.lf 9876160 9933022))) (.lf 12379605 12379605)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216970309210109630592573243392, 0, true⟩ ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9279515 9279515) (.lf 9866543 9924003)) (.spT (.lf 9273083 9273083) (.lf 9861728 9919187))) (.lf 12366351 12366351)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14851939 14851939) (.lf 16038187 16140170)) (.spT (.lf 14838394 14838394) (.lf 16022532 16124516))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423217008994836337298726163841024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9266664 9266664) (.lf 9856870 9913784)) (.spT (.lf 9260259 9260259) (.lf 9847249 9904163))) (.lf 12353155 12353155)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217008994836337298726163841024, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9253866 9253866) (.lf 9842474 9899988)) (.spT (.lf 9247486 9247486) (.lf 9837670 9895185))) (.lf 12340017 12340017)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14824912 14824912) (.lf 16006862 16108809)) (.spT (.lf 14811492 14811492) (.lf 15999050 16100997))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21025628 21025628) (.lf 25970004 25970004)) (.spT (.lf 20997231 20997231) (.lf 25940461 25940461))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217047680462564966859754438656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9241119 9241119) (.lf 9828049 9885148)) (.spT (.lf 9234765 9234765) (.lf 9823248 9880347))) (.lf 12326937 12326937)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217047680462564966859754438656, 0, true⟩ ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9228424 9228424) (.lf 9818493 9876197)) (.spT (.lf 9222095 9222095) (.lf 9808910 9866613))) (.lf 12313914 12313914)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14798135 14798135) (.lf 15978629 16085506)) (.spT (.lf 14784839 14784839) (.lf 15963010 16069887))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423217086366088792634993345036288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9215780 9215780) (.lf 9804071 9864204)) (.spT (.lf 9209477 9209477) (.lf 9794497 9849842))) (.lf 12300948 12300948)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217086366088792634993345036288, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9203186 9203186) (.lf 9789733 9846893)) (.spT (.lf 9196909 9196909) (.lf 9784950 9842110))) (.lf 12288038 12288038)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14771605 14771605) (.lf 15955185 16062016)) (.spT (.lf 14758431 14758431) (.lf 15939596 16046427))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_112_p13 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20969131 20969131) (.lf 25911252 25911252)) (.spT (.lf 20941322 20941322) (.lf 25882371 25882371))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_112 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9292418 9292418) (.lf 9880980 9937842)) (.spT (.lf 9285960 9285960) (.lf 9876160 9933022))) (.lf 12379605 12379605)) (.spT (.spC (.spT (.lf 9279515 9279515) (.lf 9866543 9924003)) (.spT (.lf 9273083 9273083) (.lf 9861728 9919187))) (.lf 12366351 12366351))) (.spC (.spT (.lf 14851939 14851939) (.lf 16038187 16140170)) (.spT (.lf 14838394 14838394) (.lf 16022532 16124516)))) (.spT (.spC (.spT (.spC (.spT (.lf 9266664 9266664) (.lf 9856870 9913784)) (.spT (.lf 9260259 9260259) (.lf 9847249 9904163))) (.lf 12353155 12353155)) (.spT (.spC (.spT (.lf 9253866 9253866) (.lf 9842474 9899988)) (.spT (.lf 9247486 9247486) (.lf 9837670 9895185))) (.lf 12340017 12340017))) (.spC (.spT (.lf 14824912 14824912) (.lf 16006862 16108809)) (.spT (.lf 14811492 14811492) (.lf 15999050 16100997))))) (.spC (.spT (.lf 21025628 21025628) (.lf 25970004 25970004)) (.spT (.lf 20997231 20997231) (.lf 25940461 25940461)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9241119 9241119) (.lf 9828049 9885148)) (.spT (.lf 9234765 9234765) (.lf 9823248 9880347))) (.lf 12326937 12326937)) (.spT (.spC (.spT (.lf 9228424 9228424) (.lf 9818493 9876197)) (.spT (.lf 9222095 9222095) (.lf 9808910 9866613))) (.lf 12313914 12313914))) (.spC (.spT (.lf 14798135 14798135) (.lf 15978629 16085506)) (.spT (.lf 14784839 14784839) (.lf 15963010 16069887)))) (.spT (.spC (.spT (.spC (.spT (.lf 9215780 9215780) (.lf 9804071 9864204)) (.spT (.lf 9209477 9209477) (.lf 9794497 9849842))) (.lf 12300948 12300948)) (.spT (.spC (.spT (.lf 9203186 9203186) (.lf 9789733 9846893)) (.spT (.lf 9196909 9196909) (.lf 9784950 9842110))) (.lf 12288038 12288038))) (.spC (.spT (.lf 14771605 14771605) (.lf 15955185 16062016)) (.spT (.lf 14758431 14758431) (.lf 15939596 16046427))))) (.spC (.spT (.lf 20969131 20969131) (.lf 25911252 25911252)) (.spT (.lf 20941322 20941322) (.lf 25882371 25882371))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216970309210109630592573243392, 0, true⟩) (by decide +kernel) c4_B0a_sub_112_p0 c4_B0a_sub_112_p1) c4_B0a_sub_112_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217008994836337298726163841024, 0, true⟩) (by decide +kernel) c4_B0a_sub_112_p3 c4_B0a_sub_112_p4) c4_B0a_sub_112_p5)) c4_B0a_sub_112_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217047680462564966859754438656, 0, true⟩) (by decide +kernel) c4_B0a_sub_112_p7 c4_B0a_sub_112_p8) c4_B0a_sub_112_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217086366088792634993345036288, 0, true⟩) (by decide +kernel) c4_B0a_sub_112_p10 c4_B0a_sub_112_p11) c4_B0a_sub_112_p12)) c4_B0a_sub_112_p13))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9506267 9506267) (.lf 10096143 10153278)) (.spT (.lf 9499367 9499367) (.lf 10091218 10148353))) (.lf 12599880 12599880)) (.spT (.spC (.spT (.lf 9492480 9492480) (.lf 10081373 10142229)) (.spT (.lf 9485609 9485609) (.lf 10076453 10137309))) (.lf 12585645 12585645))) (.spC (.spT (.lf 15077532 15077532) (.lf 16262538 16369246)) (.spT (.lf 15062927 15062927) (.lf 16246649 16353357)))) (.spT (.spC (.spT (.spC (.spT (.lf 9478751 9478751) (.lf 10066545 10127449)) (.spT (.lf 9471908 9471908) (.lf 10061632 10122536))) (.lf 12571474 12571474)) (.spT (.spC (.spT (.lf 9465079 9465079) (.lf 10051816 10112726)) (.spT (.lf 9458265 9458265) (.lf 10046908 10107818))) (.lf 12557367 12557367))) (.spC (.spT (.lf 15048391 15048391) (.lf 16238627 16340448)) (.spT (.lf 15033924 15033924) (.lf 16222776 16324597))))) (.spC (.spT (.lf 21263886 21263886) (.lf 26218818 26218818)) (.spT (.lf 21232991 21232991) (.lf 26186464 26186464)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9451465 9451465) (.lf 10042055 10103159)) (.spT (.lf 9444679 9444679) (.lf 10032248 10093352))) (.lf 12543323 12543323)) (.spT (.spC (.spT (.lf 9437907 9437907) (.lf 10027359 10088472)) (.spT (.lf 9431149 9431149) (.lf 10017567 10078680))) (.lf 12529343 12529343))) (.spC (.spT (.lf 15019526 15019526) (.lf 16207031 16308972)) (.spT (.lf 15005196 15005196) (.lf 16191211 16293153)))) (.spT (.spC (.spT (.spC (.spT (.lf 9424405 9424405) (.lf 10011380 10072532)) (.spT (.lf 9417676 9417676) (.lf 10006494 10067646))) (.lf 12515425 12515425)) (.spT (.spC (.spT (.lf 9410960 9410960) (.lf 9997934 10059101)) (.spT (.lf 9404258 9404258) (.lf 9993050 10054217))) (.lf 12501569 12501569))) (.spC (.spT (.lf 14990934 14990934) (.lf 16175256 16277151)) (.spT (.lf 14976738 14976738) (.lf 16159476 16261371))))) (.spC (.spT (.lf 21202421 21202421) (.lf 26154476 26154476)) (.spT (.lf 21172173 21172173) (.lf 26122850 26122850))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9397570 9397570) (.lf 9984059 10045249)) (.spT (.lf 9390896 9390896) (.lf 9979182 10040371))) (.lf 12487775 12487775)) (.spT (.spC (.spT (.lf 9384236 9384236) (.lf 9971879 10029420)) (.spT (.lf 9377589 9377589) (.lf 9967017 10024558))) (.lf 12474042 12474042))) (.spC (.spT (.lf 14962610 14962610) (.lf 16144929 16246790)) (.spT (.lf 14948548 14948548) (.lf 16137049 16238911)))) (.spT (.spC (.spT (.spC (.spT (.lf 9370957 9370957) (.lf 9958531 10019769)) (.spT (.lf 9364338 9364338) (.lf 9953671 10014908))) (.lf 12460371 12460371)) (.spT (.spC (.spT (.lf 9357732 9357732) (.lf 9947581 10005184)) (.spT (.lf 9351140 9351140) (.lf 9942731 10000334))) (.lf 12446760 12446760))) (.spC (.spT (.lf 14934552 14934552) (.lf 16121310 16223125)) (.spT (.lf 14920621 14920621) (.lf 16105589 16207405))))) (.spC (.spT (.lf 21142244 21142244) (.lf 26091582 26091582)) (.spT (.lf 21112628 21112628) (.lf 26060668 26060668)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9344562 9344562) (.lf 9934233 9990824)) (.spT (.lf 9337997 9337997) (.lf 9929384 9985976))) (.lf 12433210 12433210)) (.spT (.spC (.spT (.lf 9331446 9331446) (.lf 9918466 9976280)) (.spT (.lf 9324908 9324908) (.lf 9913628 9971442))) (.lf 12419720 12419720))) (.spC (.spT (.lf 14906756 14906756) (.lf 16092900 16194822)) (.spT (.lf 14892955 14892955) (.lf 16077184 16179107)))) (.spT (.spC (.spT (.spC (.spT (.lf 9318383 9318383) (.lf 9909364 9967196)) (.spT (.lf 9311872 9311872) (.lf 9899701 9957533))) (.lf 12406289 12406289)) (.spT (.spC (.spT (.lf 9305374 9305374) (.lf 9894869 9952711)) (.spT (.lf 9298890 9298890) (.lf 9890043 9947885))) (.lf 12392917 12392917))) (.spC (.spT (.lf 14879219 14879219) (.lf 16061499 16163385)) (.spT (.lf 14865547 14865547) (.lf 16053656 16155542))))) (.spC (.spT (.lf 21083323 21083323) (.lf 26030103 26030103)) (.spT (.lf 21054324 21054324) (.lf 25999883 25999883))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9292418 9292418) (.lf 9880980 9937842)) (.spT (.lf 9285960 9285960) (.lf 9876160 9933022))) (.lf 12379605 12379605)) (.spT (.spC (.spT (.lf 9279515 9279515) (.lf 9866543 9924003)) (.spT (.lf 9273083 9273083) (.lf 9861728 9919187))) (.lf 12366351 12366351))) (.spC (.spT (.lf 14851939 14851939) (.lf 16038187 16140170)) (.spT (.lf 14838394 14838394) (.lf 16022532 16124516)))) (.spT (.spC (.spT (.spC (.spT (.lf 9266664 9266664) (.lf 9856870 9913784)) (.spT (.lf 9260259 9260259) (.lf 9847249 9904163))) (.lf 12353155 12353155)) (.spT (.spC (.spT (.lf 9253866 9253866) (.lf 9842474 9899988)) (.spT (.lf 9247486 9247486) (.lf 9837670 9895185))) (.lf 12340017 12340017))) (.spC (.spT (.lf 14824912 14824912) (.lf 16006862 16108809)) (.spT (.lf 14811492 14811492) (.lf 15999050 16100997))))) (.spC (.spT (.lf 21025628 21025628) (.lf 25970004 25970004)) (.spT (.lf 20997231 20997231) (.lf 25940461 25940461)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9241119 9241119) (.lf 9828049 9885148)) (.spT (.lf 9234765 9234765) (.lf 9823248 9880347))) (.lf 12326937 12326937)) (.spT (.spC (.spT (.lf 9228424 9228424) (.lf 9818493 9876197)) (.spT (.lf 9222095 9222095) (.lf 9808910 9866613))) (.lf 12313914 12313914))) (.spC (.spT (.lf 14798135 14798135) (.lf 15978629 16085506)) (.spT (.lf 14784839 14784839) (.lf 15963010 16069887)))) (.spT (.spC (.spT (.spC (.spT (.lf 9215780 9215780) (.lf 9804071 9864204)) (.spT (.lf 9209477 9209477) (.lf 9794497 9849842))) (.lf 12300948 12300948)) (.spT (.spC (.spT (.lf 9203186 9203186) (.lf 9789733 9846893)) (.spT (.lf 9196909 9196909) (.lf 9784950 9842110))) (.lf 12288038 12288038))) (.spC (.spT (.lf 14771605 14771605) (.lf 15955185 16062016)) (.spT (.lf 14758431 14758431) (.lf 15939596 16046427))))) (.spC (.spT (.lf 20969131 20969131) (.lf 25911252 25911252)) (.spT (.lf 20941322 20941322) (.lf 25882371 25882371))))) = true) :=
  ⟨c4_B0a_sub_110, c4_B0a_sub_111, c4_B0a_sub_112⟩
