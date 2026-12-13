-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:56.673731+00:00
-- url     : https://prove2.me/submissions/19e7a4f4-015c-4cae-975b-b7631b08267b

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_71_p0 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 38026816 54064108) (.lf 38026816 54064108)) (.spC (.lf 38045383 53804159) (.lf 38045383 53804159))) (.spC (.spC (.lf 38101196 53562160) (.lf 38101196 53562160)) (.spC (.lf 38157063 53338692) (.lf 38157063 53282798)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_71_p1 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33718187 46905024) (.lf 38194053 53171235)) (.spT (.lf 33751131 46805609) (.lf 38231370 53077943))) (.spC (.spT (.lf 33767603 46839901) (.lf 38250028 52965882)) (.spT (.lf 33800612 46740437) (.lf 38287418 52872407)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_71_p2 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33833588 46640906) (.lf 38324772 52778858)) (.spT (.lf 33866628 46541346) (.lf 38362199 52685292))) (.spC (.spT (.lf 33899766 46441512) (.lf 38399735 52591469)) (.spT (.lf 33949472 46376189) (.lf 38456040 52535164)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_71_p3 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33965147 46278374) (.lf 38473795 52440192)) (.spT (.lf 34031550 46191110) (.lf 38549012 52364975))) (.spC (.spT (.lf 34064816 46109783) (.lf 38586695 52289684)) (.spT (.lf 34098083 46028384) (.lf 38624377 52214319)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_71_p4 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34147836 45962852) (.lf 38680735 52157813)) (.spT (.lf 34046564 45878188) (.lf 38737424 52082228))) (.spC (.spT (.lf 34079878 45815317) (.lf 38775328 52025428)) (.spT (.lf 34129848 45749356) (.lf 38832183 51968573)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_71_p5 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34179985 45664204) (.lf 38889228 51892556)) (.spT (.lf 34230103 45617056) (.lf 38946250 51854542))) (.spC (.spT (.lf 34280220 45550901) (.lf 39003272 51797519)) (.spT (.lf 34330484 45484553) (.lf 39060462 51740330)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_71_p6 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34380683 45418290) (.lf 39117578 51683214)) (.spT (.lf 34447899 45367803) (.lf 39194054 51644976))) (.spC (.spT (.lf 34498458 45320277) (.lf 39251579 51606663)) (.spT (.lf 34549018 45253539) (.lf 39309105 51549137)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_71 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38026816 54064108) (.lf 38026816 54064108)) (.spC (.lf 38045383 53804159) (.lf 38045383 53804159))) (.spC (.spC (.lf 38101196 53562160) (.lf 38101196 53562160)) (.spC (.lf 38157063 53338692) (.lf 38157063 53282798)))) (.spC (.spC (.spC (.spT (.lf 33718187 46905024) (.lf 38194053 53171235)) (.spT (.lf 33751131 46805609) (.lf 38231370 53077943))) (.spC (.spT (.lf 33767603 46839901) (.lf 38250028 52965882)) (.spT (.lf 33800612 46740437) (.lf 38287418 52872407)))) (.spC (.spC (.spT (.lf 33833588 46640906) (.lf 38324772 52778858)) (.spT (.lf 33866628 46541346) (.lf 38362199 52685292))) (.spC (.spT (.lf 33899766 46441512) (.lf 38399735 52591469)) (.spT (.lf 33949472 46376189) (.lf 38456040 52535164)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33965147 46278374) (.lf 38473795 52440192)) (.spT (.lf 34031550 46191110) (.lf 38549012 52364975))) (.spC (.spT (.lf 34064816 46109783) (.lf 38586695 52289684)) (.spT (.lf 34098083 46028384) (.lf 38624377 52214319)))) (.spC (.spC (.spT (.lf 34147836 45962852) (.lf 38680735 52157813)) (.spT (.lf 34046564 45878188) (.lf 38737424 52082228))) (.spC (.spT (.lf 34079878 45815317) (.lf 38775328 52025428)) (.spT (.lf 34129848 45749356) (.lf 38832183 51968573))))) (.spC (.spC (.spC (.spT (.lf 34179985 45664204) (.lf 38889228 51892556)) (.spT (.lf 34230103 45617056) (.lf 38946250 51854542))) (.spC (.spT (.lf 34280220 45550901) (.lf 39003272 51797519)) (.spT (.lf 34330484 45484553) (.lf 39060462 51740330)))) (.spC (.spC (.spT (.lf 34380683 45418290) (.lf 39117578 51683214)) (.spT (.lf 34447899 45367803) (.lf 39194054 51644976))) (.spC (.spT (.lf 34498458 45320277) (.lf 39251579 51606663)) (.spT (.lf 34549018 45253539) (.lf 39309105 51549137))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B13_sub_71_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B13_sub_71_p1 c4_B13_sub_71_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B13_sub_71_p3 c4_B13_sub_71_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B13_sub_71_p5 c4_B13_sub_71_p6)))

private theorem c4_B13_sub_72_p0 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55461017 78843303) (.lf 63955046 91084699)) (.spT (.lf 55373260 78588345) (.lf 64142781 90865674))) (.spC (.spT (.lf 55535858 78301123) (.lf 64331129 90614503)) (.spT (.lf 55753007 78064322) (.lf 64582668 90425849)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_72_p1 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55916833 77774169) (.lf 64772440 90172019)) (.spT (.lf 56135472 77599061) (.lf 65025705 90045387))) (.spC (.spT (.lf 56327852 77493399) (.lf 65248553 89854942)) (.spT (.lf 56520661 77323461) (.lf 65471897 89727316)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_72_p2 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56636140 77138738) (.lf 65754430 89596120)) (.spT (.lf 56885394 77084290) (.lf 66043814 89467505))) (.spC (.spT (.lf 57107931 76971350) (.lf 66302178 89403009)) (.spT (.lf 57331445 76825382) (.lf 66561678 89305696)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_72_p3 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57613328 76862028) (.lf 66888944 89273063)) (.spT (.lf 57867007 76741932) (.lf 67183464 89207614))) (.spC (.spT (.lf 57989886 76654378) (.lf 67479140 89174921)) (.spT (.lf 58273594 76692549) (.lf 67809273 89141908)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_72 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 55461017 78843303) (.lf 63955046 91084699)) (.spT (.lf 55373260 78588345) (.lf 64142781 90865674))) (.spC (.spT (.lf 55535858 78301123) (.lf 64331129 90614503)) (.spT (.lf 55753007 78064322) (.lf 64582668 90425849)))) (.spC (.spC (.spT (.lf 55916833 77774169) (.lf 64772440 90172019)) (.spT (.lf 56135472 77599061) (.lf 65025705 90045387))) (.spC (.spT (.lf 56327852 77493399) (.lf 65248553 89854942)) (.spT (.lf 56520661 77323461) (.lf 65471897 89727316))))) (.spC (.spC (.spC (.spT (.lf 56636140 77138738) (.lf 65754430 89596120)) (.spT (.lf 56885394 77084290) (.lf 66043814 89467505))) (.spC (.spT (.lf 57107931 76971350) (.lf 66302178 89403009)) (.spT (.lf 57331445 76825382) (.lf 66561678 89305696)))) (.spC (.spC (.spT (.lf 57613328 76862028) (.lf 66888944 89273063)) (.spT (.lf 57867007 76741932) (.lf 67183464 89207614))) (.spC (.spT (.lf 57989886 76654378) (.lf 67479140 89174921)) (.spT (.lf 58273594 76692549) (.lf 67809273 89141908)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B13_sub_72_p0 c4_B13_sub_72_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B13_sub_72_p2 c4_B13_sub_72_p3))

private theorem c4_B13_sub_73_p0 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 98613054 140325175) (.lf 115802486 164978439)) (.spT (.lf 99484023 139881034) (.lf 116825275 164523866))) (.spC (.spT (.lf 100228215 139409872) (.lf 117969761 164294118)) (.spT (.lf 101345024 138958992) (.lf 119010671 164062805)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_73_p1 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102435437 139036231) (.lf 120291155 163940259)) (.spT (.lf 103067338 139242095) (.lf 121590961 163940259))) (.spC (.spT (.lf 104078842 138999707) (.lf 122784256 163940259)) (.spT (.lf 105789775 138946990) (.lf 124230195 164181249)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_73 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 98613054 140325175) (.lf 115802486 164978439)) (.spT (.lf 99484023 139881034) (.lf 116825275 164523866))) (.spC (.spT (.lf 100228215 139409872) (.lf 117969761 164294118)) (.spT (.lf 101345024 138958992) (.lf 119010671 164062805)))) (.spC (.spC (.spT (.lf 102435437 139036231) (.lf 120291155 163940259)) (.spT (.lf 103067338 139242095) (.lf 121590961 163940259))) (.spC (.spT (.lf 104078842 138999707) (.lf 122784256 163940259)) (.spT (.lf 105789775 138946990) (.lf 124230195 164181249))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B13_sub_73_p0 c4_B13_sub_73_p1)

theorem c4_B13_sub_74 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 185353606 263809471) (.lf 219678348 312722228)) (.spT (.lf 189009496 262848954) (.lf 224011255 312288938))) (.spC (.spT (.lf 193480481 263012696) (.lf 229310200 312278559)) (.spT (.lf 198068951 263667686) (.lf 234748387 313184924)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_75 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 359672365 508546978) (.lf 359672365 508546978)) (.lf 426278358 606790818)) (.spT (.spC (.lf 376405374 510233753) (.lf 376405374 510233753)) (.lf 517011558 706296413))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_76 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 703757403 992828272) (.lf 703757403 992828272)) (.spC (.lf 961150156 1374030198) (.lf 961150156 1374030198))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_77 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1206223028 1740364418) (.lf 1314013171 1914881792)) (.lf 1754026756 2595998711)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38026816 54064108) (.lf 38026816 54064108)) (.spC (.lf 38045383 53804159) (.lf 38045383 53804159))) (.spC (.spC (.lf 38101196 53562160) (.lf 38101196 53562160)) (.spC (.lf 38157063 53338692) (.lf 38157063 53282798)))) (.spC (.spC (.spC (.spT (.lf 33718187 46905024) (.lf 38194053 53171235)) (.spT (.lf 33751131 46805609) (.lf 38231370 53077943))) (.spC (.spT (.lf 33767603 46839901) (.lf 38250028 52965882)) (.spT (.lf 33800612 46740437) (.lf 38287418 52872407)))) (.spC (.spC (.spT (.lf 33833588 46640906) (.lf 38324772 52778858)) (.spT (.lf 33866628 46541346) (.lf 38362199 52685292))) (.spC (.spT (.lf 33899766 46441512) (.lf 38399735 52591469)) (.spT (.lf 33949472 46376189) (.lf 38456040 52535164)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33965147 46278374) (.lf 38473795 52440192)) (.spT (.lf 34031550 46191110) (.lf 38549012 52364975))) (.spC (.spT (.lf 34064816 46109783) (.lf 38586695 52289684)) (.spT (.lf 34098083 46028384) (.lf 38624377 52214319)))) (.spC (.spC (.spT (.lf 34147836 45962852) (.lf 38680735 52157813)) (.spT (.lf 34046564 45878188) (.lf 38737424 52082228))) (.spC (.spT (.lf 34079878 45815317) (.lf 38775328 52025428)) (.spT (.lf 34129848 45749356) (.lf 38832183 51968573))))) (.spC (.spC (.spC (.spT (.lf 34179985 45664204) (.lf 38889228 51892556)) (.spT (.lf 34230103 45617056) (.lf 38946250 51854542))) (.spC (.spT (.lf 34280220 45550901) (.lf 39003272 51797519)) (.spT (.lf 34330484 45484553) (.lf 39060462 51740330)))) (.spC (.spC (.spT (.lf 34380683 45418290) (.lf 39117578 51683214)) (.spT (.lf 34447899 45367803) (.lf 39194054 51644976))) (.spC (.spT (.lf 34498458 45320277) (.lf 39251579 51606663)) (.spT (.lf 34549018 45253539) (.lf 39309105 51549137))))))) = true) ∧
    (evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 55461017 78843303) (.lf 63955046 91084699)) (.spT (.lf 55373260 78588345) (.lf 64142781 90865674))) (.spC (.spT (.lf 55535858 78301123) (.lf 64331129 90614503)) (.spT (.lf 55753007 78064322) (.lf 64582668 90425849)))) (.spC (.spC (.spT (.lf 55916833 77774169) (.lf 64772440 90172019)) (.spT (.lf 56135472 77599061) (.lf 65025705 90045387))) (.spC (.spT (.lf 56327852 77493399) (.lf 65248553 89854942)) (.spT (.lf 56520661 77323461) (.lf 65471897 89727316))))) (.spC (.spC (.spC (.spT (.lf 56636140 77138738) (.lf 65754430 89596120)) (.spT (.lf 56885394 77084290) (.lf 66043814 89467505))) (.spC (.spT (.lf 57107931 76971350) (.lf 66302178 89403009)) (.spT (.lf 57331445 76825382) (.lf 66561678 89305696)))) (.spC (.spC (.spT (.lf 57613328 76862028) (.lf 66888944 89273063)) (.spT (.lf 57867007 76741932) (.lf 67183464 89207614))) (.spC (.spT (.lf 57989886 76654378) (.lf 67479140 89174921)) (.spT (.lf 58273594 76692549) (.lf 67809273 89141908)))))) = true) ∧
    (evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 98613054 140325175) (.lf 115802486 164978439)) (.spT (.lf 99484023 139881034) (.lf 116825275 164523866))) (.spC (.spT (.lf 100228215 139409872) (.lf 117969761 164294118)) (.spT (.lf 101345024 138958992) (.lf 119010671 164062805)))) (.spC (.spC (.spT (.lf 102435437 139036231) (.lf 120291155 163940259)) (.spT (.lf 103067338 139242095) (.lf 121590961 163940259))) (.spC (.spT (.lf 104078842 138999707) (.lf 122784256 163940259)) (.spT (.lf 105789775 138946990) (.lf 124230195 164181249))))) = true) ∧
    (evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 185353606 263809471) (.lf 219678348 312722228)) (.spT (.lf 189009496 262848954) (.lf 224011255 312288938))) (.spC (.spT (.lf 193480481 263012696) (.lf 229310200 312278559)) (.spT (.lf 198068951 263667686) (.lf 234748387 313184924)))) = true) ∧
    (evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 359672365 508546978) (.lf 359672365 508546978)) (.lf 426278358 606790818)) (.spT (.spC (.lf 376405374 510233753) (.lf 376405374 510233753)) (.lf 517011558 706296413))) = true) ∧
    (evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 703757403 992828272) (.lf 703757403 992828272)) (.spC (.lf 961150156 1374030198) (.lf 961150156 1374030198))) = true) ∧
    (evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1206223028 1740364418) (.lf 1314013171 1914881792)) (.lf 1754026756 2595998711)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B13_sub_71, c4_B13_sub_72, c4_B13_sub_73, c4_B13_sub_74, c4_B13_sub_75, c4_B13_sub_76, c4_B13_sub_77, c4_B13_bot_s1_3⟩
