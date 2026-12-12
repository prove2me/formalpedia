-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P09_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:30:31.184576+00:00
-- url     : https://prove2.me/submissions/a8780dad-8f86-4cef-8047-02af68e441d1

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_135_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192645946 192645946) (.lf 232365556 232365556)) (.spT (.lf 192249895 192249895) (.lf 231946053 231946053))) (.spC (.spT (.lf 272085165 272085165) (.lf 282595285 300317452)) (.spT (.lf 271642210 271642210) (.lf 282043072 300041345)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_135_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191934161 191934161) (.lf 231621081 231621081)) (.spT (.lf 191692416 191692416) (.lf 231383203 231383203))) (.spC (.spT (.lf 271308002 271308002) (.lf 281906096 299483344)) (.spT (.lf 271073991 271073991) (.lf 281906096 299069992)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_135_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191519033 191519033) (.lf 231225804 231225804)) (.spT (.lf 191408995 191408995) (.lf 231142985 231142985))) (.spC (.spT (.lf 270932575 270932575) (.lf 281906365 298806100)) (.spT (.lf 270876976 270876976) (.lf 281906365 298530532)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_135_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191357813 191357813) (.lf 231129473 231129473)) (.spT (.lf 191361462 191361462) (.lf 231180539 231180539))) (.spC (.spT (.lf 270901134 270901134) (.lf 282044014 298450137)) (.spT (.lf 270999617 270999617) (.lf 282319717 298450137)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_135_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191416323 191416323) (.lf 231291932 231291932)) (.spT (.lf 191519137 191519137) (.lf 231459824 231459824))) (.spC (.spT (.lf 271167542 271167542) (.lf 282450781 298505609)) (.spT (.lf 271400511 271400511) (.lf 283002982 298781710)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_135_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191666958 191666958) (.lf 231680757 231680757)) (.spT (.lf 191857124 191857124) (.lf 231951604 231951604))) (.spC (.spT (.lf 271694555 271694555) (.lf 283418349 298847413)) (.spT (.lf 272046085 272046085) (.lf 283833715 299262779)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_135_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192087218 192087218) (.lf 232269533 232269533)) (.spT (.lf 192355049 192355049) (.lf 232631970 232631970))) (.spC (.spT (.lf 272451847 272451847) (.lf 284388219 299469905)) (.spT (.lf 272908890 272908890) (.lf 284944208 299886896)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_135_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192658622 192658622) (.lf 233036576 233036576)) (.spT (.lf 192996120 192996120) (.lf 233481222 233481222))) (.spC (.spT (.lf 273414529 273414529) (.lf 285640826 300354452)) (.spT (.lf 273966323 273966323) (.lf 286338532 300773076)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_135 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 192645946 192645946) (.lf 232365556 232365556)) (.spT (.lf 192249895 192249895) (.lf 231946053 231946053))) (.spC (.spT (.lf 272085165 272085165) (.lf 282595285 300317452)) (.spT (.lf 271642210 271642210) (.lf 282043072 300041345)))) (.spT (.spC (.spT (.lf 191934161 191934161) (.lf 231621081 231621081)) (.spT (.lf 191692416 191692416) (.lf 231383203 231383203))) (.spC (.spT (.lf 271308002 271308002) (.lf 281906096 299483344)) (.spT (.lf 271073991 271073991) (.lf 281906096 299069992))))) (.spC (.spT (.spC (.spT (.lf 191519033 191519033) (.lf 231225804 231225804)) (.spT (.lf 191408995 191408995) (.lf 231142985 231142985))) (.spC (.spT (.lf 270932575 270932575) (.lf 281906365 298806100)) (.spT (.lf 270876976 270876976) (.lf 281906365 298530532)))) (.spT (.spC (.spT (.lf 191357813 191357813) (.lf 231129473 231129473)) (.spT (.lf 191361462 191361462) (.lf 231180539 231180539))) (.spC (.spT (.lf 270901134 270901134) (.lf 282044014 298450137)) (.spT (.lf 270999617 270999617) (.lf 282319717 298450137)))))) (.spC (.spC (.spT (.spC (.spT (.lf 191416323 191416323) (.lf 231291932 231291932)) (.spT (.lf 191519137 191519137) (.lf 231459824 231459824))) (.spC (.spT (.lf 271167542 271167542) (.lf 282450781 298505609)) (.spT (.lf 271400511 271400511) (.lf 283002982 298781710)))) (.spT (.spC (.spT (.lf 191666958 191666958) (.lf 231680757 231680757)) (.spT (.lf 191857124 191857124) (.lf 231951604 231951604))) (.spC (.spT (.lf 271694555 271694555) (.lf 283418349 298847413)) (.spT (.lf 272046085 272046085) (.lf 283833715 299262779))))) (.spC (.spT (.spC (.spT (.lf 192087218 192087218) (.lf 232269533 232269533)) (.spT (.lf 192355049 192355049) (.lf 232631970 232631970))) (.spC (.spT (.lf 272451847 272451847) (.lf 284388219 299469905)) (.spT (.lf 272908890 272908890) (.lf 284944208 299886896)))) (.spT (.spC (.spT (.lf 192658622 192658622) (.lf 233036576 233036576)) (.spT (.lf 192996120 192996120) (.lf 233481222 233481222))) (.spC (.spT (.lf 273414529 273414529) (.lf 285640826 300354452)) (.spT (.lf 273966323 273966323) (.lf 286338532 300773076))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B0c_sub_135_p0 c4_B0c_sub_135_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B0c_sub_135_p2 c4_B0c_sub_135_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B0c_sub_135_p4 c4_B0c_sub_135_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B0c_sub_135_p6 c4_B0c_sub_135_p7)))

private theorem c4_B0c_sub_136_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 357883690 383150276) (.lf 431928592 466450790)) (.spT (.lf 356834178 382693377) (.lf 430661939 465749608))) (.spC (.spT (.lf 505652306 550641480) (.lf 542754677 593044189)) (.spT (.lf 504208920 550013292) (.lf 540638674 592250688)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_136_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 357009864 381922293) (.lf 430873974 465019417)) (.spT (.lf 357884031 381627639) (.lf 431929003 464928232))) (.spC (.spT (.lf 504984425 549638741) (.lf 540903819 591896852)) (.spT (.lf 505971687 549291754) (.lf 541961305 591632481)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_136_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 358743871 381910172) (.lf 432966741 465410900)) (.spT (.lf 359974855 382349051) (.lf 434452411 466136302))) (.spC (.spT (.lf 506872011 549501854) (.lf 544063877 592006845)) (.spT (.lf 508853915 550399320) (.lf 546191204 593070508)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_136_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 361554097 383067475) (.lf 436358393 467222308)) (.spT (.lf 363329903 384036514) (.lf 438501607 468604681))) (.spC (.spT (.lf 511916499 552301926) (.lf 548328969 594069172)) (.spT (.lf 513847574 553127432) (.lf 551551275 596217376)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_136 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 357883690 383150276) (.lf 431928592 466450790)) (.spT (.lf 356834178 382693377) (.lf 430661939 465749608))) (.spC (.spT (.lf 505652306 550641480) (.lf 542754677 593044189)) (.spT (.lf 504208920 550013292) (.lf 540638674 592250688)))) (.spT (.spC (.spT (.lf 357009864 381922293) (.lf 430873974 465019417)) (.spT (.lf 357884031 381627639) (.lf 431929003 464928232))) (.spC (.spT (.lf 504984425 549638741) (.lf 540903819 591896852)) (.spT (.lf 505971687 549291754) (.lf 541961305 591632481))))) (.spC (.spT (.spC (.spT (.lf 358743871 381910172) (.lf 432966741 465410900)) (.spT (.lf 359974855 382349051) (.lf 434452411 466136302))) (.spC (.spT (.lf 506872011 549501854) (.lf 544063877 592006845)) (.spT (.lf 508853915 550399320) (.lf 546191204 593070508)))) (.spT (.spC (.spT (.lf 361554097 383067475) (.lf 436358393 467222308)) (.spT (.lf 363329903 384036514) (.lf 438501607 468604681))) (.spC (.spT (.lf 511916499 552301926) (.lf 548328969 594069172)) (.spT (.lf 513847574 553127432) (.lf 551551275 596217376)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B0c_sub_136_p0 c4_B0c_sub_136_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B0c_sub_136_p2 c4_B0c_sub_136_p3))

private theorem c4_B0c_sub_137_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 686154105 762107548) (.lf 828117023 933646074)) (.spT (.lf 684150735 761989533) (.lf 822750238 933027217))) (.spC (.spT (.lf 960706416 1108290879) (.lf 1029041183 1196724105)) (.spT (.lf 959301875 1104909792) (.lf 1027536736 1193213731)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_137_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 689143477 761976376) (.lf 831724886 934262245)) (.spT (.lf 696575417 765903480) (.lf 839193228 937044854))) (.spC (.spT (.lf 966302594 1104386398) (.lf 1035035414 1193334753)) (.spT (.lf 976723504 1111065452) (.lf 1046197561 1196886346)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_137 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 686154105 762107548) (.lf 828117023 933646074)) (.spT (.lf 684150735 761989533) (.lf 822750238 933027217))) (.spC (.spT (.lf 960706416 1108290879) (.lf 1029041183 1196724105)) (.spT (.lf 959301875 1104909792) (.lf 1027536736 1193213731)))) (.spT (.spC (.spT (.lf 689143477 761976376) (.lf 831724886 934262245)) (.spT (.lf 696575417 765903480) (.lf 839193228 937044854))) (.spC (.spT (.lf 966302594 1104386398) (.lf 1035035414 1193334753)) (.spT (.lf 976723504 1111065452) (.lf 1046197561 1196886346))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B0c_sub_137_p0 c4_B0c_sub_137_p1)

private theorem c4_B0c_sub_138_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1288422952 1546588605) (.lf 1288422952 1546588605)) (.lf 1530690516 1898977788)) (.spT (.spC (.lf 1301692635 1544115054) (.lf 1301692635 1544115054)) (.lf 1546455352 1889007974))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_138_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1751136494 2257797780) (.lf 1969120290 2621104107)) (.spT (.lf 1771819209 2231880022) (.lf 1996053590 2581097501))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_138 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1288422952 1546588605) (.lf 1288422952 1546588605)) (.lf 1530690516 1898977788)) (.spT (.spC (.lf 1301692635 1544115054) (.lf 1301692635 1544115054)) (.lf 1546455352 1889007974))) (.spC (.spT (.lf 1751136494 2257797780) (.lf 1969120290 2621104107)) (.spT (.lf 1771819209 2231880022) (.lf 1996053590 2581097501)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0c_sub_138_p0 c4_B0c_sub_138_p1)

theorem c4_B0c_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0c_sub_140_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15319277 15319277) (.lf 16389778 16747451)) (.spT (.lf 15308191 15308191) (.lf 16381783 16747451))) (.lf 21641257 21641257)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩ ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15297137 15297137) (.lf 16373788 16731533)) (.spT (.lf 15286112 15286112) (.lf 16365793 16723538))) (.lf 21621381 21621381)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26703279 26703279) (.lf 28891810 29566305)) (.spT (.lf 26685190 26685190) (.lf 28863568 29538062))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 15275118 15275118) (.lf 16354700 16712881)) (.spT (.lf 15264154 15264154) (.lf 16346718 16704899))) (.spT (.lf 15247764 15247764) (.lf 16330754 16688936))) (.lf 21591820 21591820)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.lf 26658329 26658329) (.lf 28863623 29501129)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15226015 15226015) (.lf 16302035 16659331)) (.spT (.lf 15204385 15204385) (.lf 16286115 16643411))) (.lf 21552872 21552872)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15182873 15182873) (.lf 16262294 16619730)) (.spT (.lf 15161478 15161478) (.lf 16246412 16595908))) (.lf 21514450 21514450)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26623020 26623020) (.lf 28807358 29472816)) (.spT (.lf 26588281 26588281) (.lf 28779226 29444684))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p8 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15140199 15140199) (.lf 16222614 16576883)) (.spT (.lf 15119035 15119035) (.lf 16206756 16553096))) (.lf 21476547 21476547)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p9 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15097985 15097985) (.lf 16183027 16530736)) (.spT (.lf 15077049 15077049) (.lf 16167208 16514917))) (.lf 21439157 21439157)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p10 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26554103 26554103) (.lf 28751094 29404637)) (.spT (.lf 26520480 26520480) (.lf 28723044 29376588))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p11 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15056226 15056226) (.lf 16143602 16488079)) (.spT (.lf 15035515 15035515) (.lf 16119920 16472291))) (.lf 21402272 21402272)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p12 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15014916 15014916) (.lf 16104162 16447533)) (.spT (.lf 14994427 14994427) (.lf 16088405 16431776))) (.lf 21365885 21365885)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_140_p13 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26487403 26487403) (.lf 28694994 29345106)) (.spT (.lf 26454866 26454866) (.lf 28667026 29303154))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_140 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15319277 15319277) (.lf 16389778 16747451)) (.spT (.lf 15308191 15308191) (.lf 16381783 16747451))) (.lf 21641257 21641257)) (.spT (.spC (.spT (.lf 15297137 15297137) (.lf 16373788 16731533)) (.spT (.lf 15286112 15286112) (.lf 16365793 16723538))) (.lf 21621381 21621381))) (.spC (.spT (.lf 26703279 26703279) (.lf 28891810 29566305)) (.spT (.lf 26685190 26685190) (.lf 28863568 29538062)))) (.spT (.spT (.spC (.spC (.spT (.lf 15275118 15275118) (.lf 16354700 16712881)) (.spT (.lf 15264154 15264154) (.lf 16346718 16704899))) (.spT (.lf 15247764 15247764) (.lf 16330754 16688936))) (.lf 21591820 21591820)) (.spT (.lf 26658329 26658329) (.lf 28863623 29501129)))) (.spT (.spC (.spT (.spC (.spT (.lf 15226015 15226015) (.lf 16302035 16659331)) (.spT (.lf 15204385 15204385) (.lf 16286115 16643411))) (.lf 21552872 21552872)) (.spT (.spC (.spT (.lf 15182873 15182873) (.lf 16262294 16619730)) (.spT (.lf 15161478 15161478) (.lf 16246412 16595908))) (.lf 21514450 21514450))) (.spC (.spT (.lf 26623020 26623020) (.lf 28807358 29472816)) (.spT (.lf 26588281 26588281) (.lf 28779226 29444684))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15140199 15140199) (.lf 16222614 16576883)) (.spT (.lf 15119035 15119035) (.lf 16206756 16553096))) (.lf 21476547 21476547)) (.spT (.spC (.spT (.lf 15097985 15097985) (.lf 16183027 16530736)) (.spT (.lf 15077049 15077049) (.lf 16167208 16514917))) (.lf 21439157 21439157))) (.spC (.spT (.lf 26554103 26554103) (.lf 28751094 29404637)) (.spT (.lf 26520480 26520480) (.lf 28723044 29376588)))) (.spT (.spC (.spT (.spC (.spT (.lf 15056226 15056226) (.lf 16143602 16488079)) (.spT (.lf 15035515 15035515) (.lf 16119920 16472291))) (.lf 21402272 21402272)) (.spT (.spC (.spT (.lf 15014916 15014916) (.lf 16104162 16447533)) (.spT (.lf 14994427 14994427) (.lf 16088405 16431776))) (.lf 21365885 21365885))) (.spC (.spT (.lf 26487403 26487403) (.lf 28694994 29345106)) (.spT (.lf 26454866 26454866) (.lf 28667026 29303154)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩) (by decide +kernel) c4_B0c_sub_140_p0 c4_B0c_sub_140_p1) c4_B0c_sub_140_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_140_p3 c4_B0c_sub_140_p4)) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩) (by decide +kernel) c4_B0c_sub_140_p5 c4_B0c_sub_140_p6) c4_B0c_sub_140_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩) (by decide +kernel) c4_B0c_sub_140_p8 c4_B0c_sub_140_p9) c4_B0c_sub_140_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩) (by decide +kernel) c4_B0c_sub_140_p11 c4_B0c_sub_140_p12) c4_B0c_sub_140_p13)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 192645946 192645946) (.lf 232365556 232365556)) (.spT (.lf 192249895 192249895) (.lf 231946053 231946053))) (.spC (.spT (.lf 272085165 272085165) (.lf 282595285 300317452)) (.spT (.lf 271642210 271642210) (.lf 282043072 300041345)))) (.spT (.spC (.spT (.lf 191934161 191934161) (.lf 231621081 231621081)) (.spT (.lf 191692416 191692416) (.lf 231383203 231383203))) (.spC (.spT (.lf 271308002 271308002) (.lf 281906096 299483344)) (.spT (.lf 271073991 271073991) (.lf 281906096 299069992))))) (.spC (.spT (.spC (.spT (.lf 191519033 191519033) (.lf 231225804 231225804)) (.spT (.lf 191408995 191408995) (.lf 231142985 231142985))) (.spC (.spT (.lf 270932575 270932575) (.lf 281906365 298806100)) (.spT (.lf 270876976 270876976) (.lf 281906365 298530532)))) (.spT (.spC (.spT (.lf 191357813 191357813) (.lf 231129473 231129473)) (.spT (.lf 191361462 191361462) (.lf 231180539 231180539))) (.spC (.spT (.lf 270901134 270901134) (.lf 282044014 298450137)) (.spT (.lf 270999617 270999617) (.lf 282319717 298450137)))))) (.spC (.spC (.spT (.spC (.spT (.lf 191416323 191416323) (.lf 231291932 231291932)) (.spT (.lf 191519137 191519137) (.lf 231459824 231459824))) (.spC (.spT (.lf 271167542 271167542) (.lf 282450781 298505609)) (.spT (.lf 271400511 271400511) (.lf 283002982 298781710)))) (.spT (.spC (.spT (.lf 191666958 191666958) (.lf 231680757 231680757)) (.spT (.lf 191857124 191857124) (.lf 231951604 231951604))) (.spC (.spT (.lf 271694555 271694555) (.lf 283418349 298847413)) (.spT (.lf 272046085 272046085) (.lf 283833715 299262779))))) (.spC (.spT (.spC (.spT (.lf 192087218 192087218) (.lf 232269533 232269533)) (.spT (.lf 192355049 192355049) (.lf 232631970 232631970))) (.spC (.spT (.lf 272451847 272451847) (.lf 284388219 299469905)) (.spT (.lf 272908890 272908890) (.lf 284944208 299886896)))) (.spT (.spC (.spT (.lf 192658622 192658622) (.lf 233036576 233036576)) (.spT (.lf 192996120 192996120) (.lf 233481222 233481222))) (.spC (.spT (.lf 273414529 273414529) (.lf 285640826 300354452)) (.spT (.lf 273966323 273966323) (.lf 286338532 300773076))))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 357883690 383150276) (.lf 431928592 466450790)) (.spT (.lf 356834178 382693377) (.lf 430661939 465749608))) (.spC (.spT (.lf 505652306 550641480) (.lf 542754677 593044189)) (.spT (.lf 504208920 550013292) (.lf 540638674 592250688)))) (.spT (.spC (.spT (.lf 357009864 381922293) (.lf 430873974 465019417)) (.spT (.lf 357884031 381627639) (.lf 431929003 464928232))) (.spC (.spT (.lf 504984425 549638741) (.lf 540903819 591896852)) (.spT (.lf 505971687 549291754) (.lf 541961305 591632481))))) (.spC (.spT (.spC (.spT (.lf 358743871 381910172) (.lf 432966741 465410900)) (.spT (.lf 359974855 382349051) (.lf 434452411 466136302))) (.spC (.spT (.lf 506872011 549501854) (.lf 544063877 592006845)) (.spT (.lf 508853915 550399320) (.lf 546191204 593070508)))) (.spT (.spC (.spT (.lf 361554097 383067475) (.lf 436358393 467222308)) (.spT (.lf 363329903 384036514) (.lf 438501607 468604681))) (.spC (.spT (.lf 511916499 552301926) (.lf 548328969 594069172)) (.spT (.lf 513847574 553127432) (.lf 551551275 596217376)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 686154105 762107548) (.lf 828117023 933646074)) (.spT (.lf 684150735 761989533) (.lf 822750238 933027217))) (.spC (.spT (.lf 960706416 1108290879) (.lf 1029041183 1196724105)) (.spT (.lf 959301875 1104909792) (.lf 1027536736 1193213731)))) (.spT (.spC (.spT (.lf 689143477 761976376) (.lf 831724886 934262245)) (.spT (.lf 696575417 765903480) (.lf 839193228 937044854))) (.spC (.spT (.lf 966302594 1104386398) (.lf 1035035414 1193334753)) (.spT (.lf 976723504 1111065452) (.lf 1046197561 1196886346))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1288422952 1546588605) (.lf 1288422952 1546588605)) (.lf 1530690516 1898977788)) (.spT (.spC (.lf 1301692635 1544115054) (.lf 1301692635 1544115054)) (.lf 1546455352 1889007974))) (.spC (.spT (.lf 1751136494 2257797780) (.lf 1969120290 2621104107)) (.spT (.lf 1771819209 2231880022) (.lf 1996053590 2581097501)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15319277 15319277) (.lf 16389778 16747451)) (.spT (.lf 15308191 15308191) (.lf 16381783 16747451))) (.lf 21641257 21641257)) (.spT (.spC (.spT (.lf 15297137 15297137) (.lf 16373788 16731533)) (.spT (.lf 15286112 15286112) (.lf 16365793 16723538))) (.lf 21621381 21621381))) (.spC (.spT (.lf 26703279 26703279) (.lf 28891810 29566305)) (.spT (.lf 26685190 26685190) (.lf 28863568 29538062)))) (.spT (.spT (.spC (.spC (.spT (.lf 15275118 15275118) (.lf 16354700 16712881)) (.spT (.lf 15264154 15264154) (.lf 16346718 16704899))) (.spT (.lf 15247764 15247764) (.lf 16330754 16688936))) (.lf 21591820 21591820)) (.spT (.lf 26658329 26658329) (.lf 28863623 29501129)))) (.spT (.spC (.spT (.spC (.spT (.lf 15226015 15226015) (.lf 16302035 16659331)) (.spT (.lf 15204385 15204385) (.lf 16286115 16643411))) (.lf 21552872 21552872)) (.spT (.spC (.spT (.lf 15182873 15182873) (.lf 16262294 16619730)) (.spT (.lf 15161478 15161478) (.lf 16246412 16595908))) (.lf 21514450 21514450))) (.spC (.spT (.lf 26623020 26623020) (.lf 28807358 29472816)) (.spT (.lf 26588281 26588281) (.lf 28779226 29444684))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15140199 15140199) (.lf 16222614 16576883)) (.spT (.lf 15119035 15119035) (.lf 16206756 16553096))) (.lf 21476547 21476547)) (.spT (.spC (.spT (.lf 15097985 15097985) (.lf 16183027 16530736)) (.spT (.lf 15077049 15077049) (.lf 16167208 16514917))) (.lf 21439157 21439157))) (.spC (.spT (.lf 26554103 26554103) (.lf 28751094 29404637)) (.spT (.lf 26520480 26520480) (.lf 28723044 29376588)))) (.spT (.spC (.spT (.spC (.spT (.lf 15056226 15056226) (.lf 16143602 16488079)) (.spT (.lf 15035515 15035515) (.lf 16119920 16472291))) (.lf 21402272 21402272)) (.spT (.spC (.spT (.lf 15014916 15014916) (.lf 16104162 16447533)) (.spT (.lf 14994427 14994427) (.lf 16088405 16431776))) (.lf 21365885 21365885))) (.spC (.spT (.lf 26487403 26487403) (.lf 28694994 29345106)) (.spT (.lf 26454866 26454866) (.lf 28667026 29303154)))))) = true) :=
  ⟨c4_B0c_sub_135, c4_B0c_sub_136, c4_B0c_sub_137, c4_B0c_sub_138, c4_B0c_bot_s1_2, c4_B0c_sub_140⟩
