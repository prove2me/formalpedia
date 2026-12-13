-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:53.954678+00:00
-- url     : https://prove2.me/submissions/b353d51a-566e-4851-8275-6627d5ecfc29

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

private theorem c4_B13_sub_57_p0 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 15370809 24372079) (.lf 19479838 30763901)) (.spT (.lf 15333338 24264191) (.lf 19432349 30640430))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p1 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15303419 24143923) (.lf 15303419 24143923)) (.lf 19394432 30507721)) (.spT (.spC (.lf 15273559 24042812) (.spT (.lf 13270909 20770007) (.lf 15303390 23998065))) (.lf 19356589 30394193))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p2 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13244925 20722268) (.lf 15273427 23944006)) (.spT (.lf 13232028 20665917) (.lf 15258555 23884519))) (.lf 19299880 30261907)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p3 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13206210 20675682) (.lf 15228782 23828516)) (.spT (.lf 13186902 20620920) (.lf 15206518 23769144))) (.lf 19262221 30148932)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p4 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13167595 20573093) (.lf 15184254 23716708)) (.spT (.lf 13148325 20466618) (.lf 15162033 23664860))) (.lf 19224637 30017385)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p5 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13129081 20467263) (.lf 15139841 23601683)) (.spT (.lf 13109849 20420107) (.lf 15117663 23549935))) (.lf 19187125 29904851)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p6 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13090886 20310858) (.lf 15095797 23495128)) (.spT (.lf 13078090 20254945) (.lf 15081041 23436102))) (.lf 19150008 29793481)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p7 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13052572 20213006) (.lf 15051614 23387956)) (.spT (.lf 13027028 20152945) (.lf 15022159 23321682))) (.lf 19112642 29681383)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p8 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13014356 20115353) (.lf 15007546 23281007)) (.spT (.lf 13001610 20059658) (.lf 14992847 23222212))) (.lf 19075349 29569504)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p9 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12988963 20022140) (.lf 14978263 23181617)) (.spT (.lf 12917789 19966553) (.lf 14963593 23122936))) (.lf 19038129 29457844)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p10 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12892682 19917934) (.lf 14934509 23068182)) (.spT (.lf 12925625 19880186) (.lf 14905226 23024257))) (.lf 19001126 29346852)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p11 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12865027 19826747) (.lf 14902475 22970238)) (.spT (.lf 12840046 19789446) (.lf 14873538 22926833))) (.lf 18964050 29254163)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p12 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12814993 19740225) (.lf 14844516 22871490)) (.spT (.lf 12802527 19699950) (.lf 14830076 22828170))) (.lf 18927047 29143154)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_57_p13 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12789988 19647780) (.lf 14815552 22772935)) (.spT (.lf 12777546 19607584) (.lf 14801139 22729699))) (.lf 18890116 29032361)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_57 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 15370809 24372079) (.lf 19479838 30763901)) (.spT (.lf 15333338 24264191) (.lf 19432349 30640430))) (.spC (.spT (.spC (.lf 15303419 24143923) (.lf 15303419 24143923)) (.lf 19394432 30507721)) (.spT (.spC (.lf 15273559 24042812) (.spT (.lf 13270909 20770007) (.lf 15303390 23998065))) (.lf 19356589 30394193)))) (.spC (.spC (.spT (.spC (.spT (.lf 13244925 20722268) (.lf 15273427 23944006)) (.spT (.lf 13232028 20665917) (.lf 15258555 23884519))) (.lf 19299880 30261907)) (.spT (.spC (.spT (.lf 13206210 20675682) (.lf 15228782 23828516)) (.spT (.lf 13186902 20620920) (.lf 15206518 23769144))) (.lf 19262221 30148932))) (.spC (.spT (.spC (.spT (.lf 13167595 20573093) (.lf 15184254 23716708)) (.spT (.lf 13148325 20466618) (.lf 15162033 23664860))) (.lf 19224637 30017385)) (.spT (.spC (.spT (.lf 13129081 20467263) (.lf 15139841 23601683)) (.spT (.lf 13109849 20420107) (.lf 15117663 23549935))) (.lf 19187125 29904851))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13090886 20310858) (.lf 15095797 23495128)) (.spT (.lf 13078090 20254945) (.lf 15081041 23436102))) (.lf 19150008 29793481)) (.spT (.spC (.spT (.lf 13052572 20213006) (.lf 15051614 23387956)) (.spT (.lf 13027028 20152945) (.lf 15022159 23321682))) (.lf 19112642 29681383))) (.spC (.spT (.spC (.spT (.lf 13014356 20115353) (.lf 15007546 23281007)) (.spT (.lf 13001610 20059658) (.lf 14992847 23222212))) (.lf 19075349 29569504)) (.spT (.spC (.spT (.lf 12988963 20022140) (.lf 14978263 23181617)) (.spT (.lf 12917789 19966553) (.lf 14963593 23122936))) (.lf 19038129 29457844)))) (.spC (.spC (.spT (.spC (.spT (.lf 12892682 19917934) (.lf 14934509 23068182)) (.spT (.lf 12925625 19880186) (.lf 14905226 23024257))) (.lf 19001126 29346852)) (.spT (.spC (.spT (.lf 12865027 19826747) (.lf 14902475 22970238)) (.spT (.lf 12840046 19789446) (.lf 14873538 22926833))) (.lf 18964050 29254163))) (.spC (.spT (.spC (.spT (.lf 12814993 19740225) (.lf 14844516 22871490)) (.spT (.lf 12802527 19699950) (.lf 14830076 22828170))) (.lf 18927047 29143154)) (.spT (.spC (.spT (.lf 12789988 19647780) (.lf 14815552 22772935)) (.spT (.lf 12777546 19607584) (.lf 14801139 22729699))) (.lf 18890116 29032361)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) c4_B13_sub_57_p0 c4_B13_sub_57_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B13_sub_57_p2 c4_B13_sub_57_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B13_sub_57_p4 c4_B13_sub_57_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B13_sub_57_p6 c4_B13_sub_57_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B13_sub_57_p8 c4_B13_sub_57_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B13_sub_57_p10 c4_B13_sub_57_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B13_sub_57_p12 c4_B13_sub_57_p13))))

private theorem c4_B13_sub_58_p0 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12753313 19556519) (.lf 14773069 22672713)) (.spT (.lf 12683244 19458748) (.lf 14758684 22629559))) (.lf 18854291 28934653)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p1 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12722232 19457655) (.lf 14737065 22566254)) (.spT (.lf 12652321 19374447) (.lf 14722701 22537527))) (.lf 18826672 28833385)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p2 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12633809 19382552) (.lf 14701159 22483578)) (.spT (.lf 12621483 19342550) (.lf 14686817 22440550))) (.lf 18799126 28741539)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p3 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12603007 19296306) (.lf 14665317 22389771)) (.spT (.lf 12590705 19256381) (.lf 14651002 22346827))) (.lf 18762444 28649836)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p4 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12572084 19212732) (.lf 14629334 22298607)) (.spT (.lf 12559807 19172886) (.lf 14615048 22255747))) (.lf 18725548 28539218)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p5 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12547553 19126361) (.lf 14600789 22206215)) (.spT (.lf 12523022 19089564) (.lf 14572244 22163397))) (.lf 18707279 28447874)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p6 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12510841 18999583) (.lf 14558069 22127293)) (.spT (.lf 12498599 18959909) (.lf 14543824 22084559))) (.lf 18670795 28356779)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p7 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12486429 18969303) (.lf 14529663 22034154)) (.spT (.lf 12417511 18872950) (.lf 14515446 21991503))) (.lf 18634364 28265702)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p8 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12405488 18833882) (.lf 14501392 21949416)) (.spT (.lf 12393337 18794324) (.lf 14487189 21906806))) (.lf 18616322 28174930)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p9 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12375201 18754687) (.lf 14465988 21862614)) (.spT (.lf 12407333 18718233) (.lf 14437623 21820067))) (.lf 18589078 28093200)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p10 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12344985 18675656) (.lf 14430667 21775995)) (.spT (.lf 12332870 18594061) (.lf 14416505 21747671))) (.lf 18561888 28011629)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p11 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12317391 18547964) (.lf 14398411 21697616)) (.spT (.lf 12305420 18509047) (.lf 14384418 21655638))) (.lf 18525670 27921083)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p12 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12237327 18470131) (.lf 14370439 21613664)) (.spT (.lf 12225423 18431252) (.lf 14356460 21571727))) (.lf 18507666 27831083)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p13 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12213449 18398115) (.lf 14342399 21535515)) (.spT (.lf 12201569 18359311) (.lf 14328448 21493659))) (.lf 18471554 27740802)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p14 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12177807 18308624) (.lf 14300544 21436868)) (.spT (.lf 12177807 18280748) (.lf 14300544 21408992))) (.lf 18453550 27668771)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_58_p15 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12159997 18250008) (.lf 14279630 21373677)) (.spT (.lf 12154069 18216719) (.lf 14272668 21338865))) (.lf 18435547 27587755)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_58 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12753313 19556519) (.lf 14773069 22672713)) (.spT (.lf 12683244 19458748) (.lf 14758684 22629559))) (.lf 18854291 28934653)) (.spT (.spC (.spT (.lf 12722232 19457655) (.lf 14737065 22566254)) (.spT (.lf 12652321 19374447) (.lf 14722701 22537527))) (.lf 18826672 28833385))) (.spC (.spT (.spC (.spT (.lf 12633809 19382552) (.lf 14701159 22483578)) (.spT (.lf 12621483 19342550) (.lf 14686817 22440550))) (.lf 18799126 28741539)) (.spT (.spC (.spT (.lf 12603007 19296306) (.lf 14665317 22389771)) (.spT (.lf 12590705 19256381) (.lf 14651002 22346827))) (.lf 18762444 28649836)))) (.spC (.spC (.spT (.spC (.spT (.lf 12572084 19212732) (.lf 14629334 22298607)) (.spT (.lf 12559807 19172886) (.lf 14615048 22255747))) (.lf 18725548 28539218)) (.spT (.spC (.spT (.lf 12547553 19126361) (.lf 14600789 22206215)) (.spT (.lf 12523022 19089564) (.lf 14572244 22163397))) (.lf 18707279 28447874))) (.spC (.spT (.spC (.spT (.lf 12510841 18999583) (.lf 14558069 22127293)) (.spT (.lf 12498599 18959909) (.lf 14543824 22084559))) (.lf 18670795 28356779)) (.spT (.spC (.spT (.lf 12486429 18969303) (.lf 14529663 22034154)) (.spT (.lf 12417511 18872950) (.lf 14515446 21991503))) (.lf 18634364 28265702))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12405488 18833882) (.lf 14501392 21949416)) (.spT (.lf 12393337 18794324) (.lf 14487189 21906806))) (.lf 18616322 28174930)) (.spT (.spC (.spT (.lf 12375201 18754687) (.lf 14465988 21862614)) (.spT (.lf 12407333 18718233) (.lf 14437623 21820067))) (.lf 18589078 28093200))) (.spC (.spT (.spC (.spT (.lf 12344985 18675656) (.lf 14430667 21775995)) (.spT (.lf 12332870 18594061) (.lf 14416505 21747671))) (.lf 18561888 28011629)) (.spT (.spC (.spT (.lf 12317391 18547964) (.lf 14398411 21697616)) (.spT (.lf 12305420 18509047) (.lf 14384418 21655638))) (.lf 18525670 27921083)))) (.spC (.spC (.spT (.spC (.spT (.lf 12237327 18470131) (.lf 14370439 21613664)) (.spT (.lf 12225423 18431252) (.lf 14356460 21571727))) (.lf 18507666 27831083)) (.spT (.spC (.spT (.lf 12213449 18398115) (.lf 14342399 21535515)) (.spT (.lf 12201569 18359311) (.lf 14328448 21493659))) (.lf 18471554 27740802))) (.spC (.spT (.spC (.spT (.lf 12177807 18308624) (.lf 14300544 21436868)) (.spT (.lf 12177807 18280748) (.lf 14300544 21408992))) (.lf 18453550 27668771)) (.spT (.spC (.spT (.lf 12159997 18250008) (.lf 14279630 21373677)) (.spT (.lf 12154069 18216719) (.lf 14272668 21338865))) (.lf 18435547 27587755)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B13_sub_58_p0 c4_B13_sub_58_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B13_sub_58_p2 c4_B13_sub_58_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B13_sub_58_p4 c4_B13_sub_58_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B13_sub_58_p6 c4_B13_sub_58_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B13_sub_58_p8 c4_B13_sub_58_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B13_sub_58_p10 c4_B13_sub_58_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B13_sub_58_p12 c4_B13_sub_58_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B13_sub_58_p14 c4_B13_sub_58_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 15370809 24372079) (.lf 19479838 30763901)) (.spT (.lf 15333338 24264191) (.lf 19432349 30640430))) (.spC (.spT (.spC (.lf 15303419 24143923) (.lf 15303419 24143923)) (.lf 19394432 30507721)) (.spT (.spC (.lf 15273559 24042812) (.spT (.lf 13270909 20770007) (.lf 15303390 23998065))) (.lf 19356589 30394193)))) (.spC (.spC (.spT (.spC (.spT (.lf 13244925 20722268) (.lf 15273427 23944006)) (.spT (.lf 13232028 20665917) (.lf 15258555 23884519))) (.lf 19299880 30261907)) (.spT (.spC (.spT (.lf 13206210 20675682) (.lf 15228782 23828516)) (.spT (.lf 13186902 20620920) (.lf 15206518 23769144))) (.lf 19262221 30148932))) (.spC (.spT (.spC (.spT (.lf 13167595 20573093) (.lf 15184254 23716708)) (.spT (.lf 13148325 20466618) (.lf 15162033 23664860))) (.lf 19224637 30017385)) (.spT (.spC (.spT (.lf 13129081 20467263) (.lf 15139841 23601683)) (.spT (.lf 13109849 20420107) (.lf 15117663 23549935))) (.lf 19187125 29904851))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13090886 20310858) (.lf 15095797 23495128)) (.spT (.lf 13078090 20254945) (.lf 15081041 23436102))) (.lf 19150008 29793481)) (.spT (.spC (.spT (.lf 13052572 20213006) (.lf 15051614 23387956)) (.spT (.lf 13027028 20152945) (.lf 15022159 23321682))) (.lf 19112642 29681383))) (.spC (.spT (.spC (.spT (.lf 13014356 20115353) (.lf 15007546 23281007)) (.spT (.lf 13001610 20059658) (.lf 14992847 23222212))) (.lf 19075349 29569504)) (.spT (.spC (.spT (.lf 12988963 20022140) (.lf 14978263 23181617)) (.spT (.lf 12917789 19966553) (.lf 14963593 23122936))) (.lf 19038129 29457844)))) (.spC (.spC (.spT (.spC (.spT (.lf 12892682 19917934) (.lf 14934509 23068182)) (.spT (.lf 12925625 19880186) (.lf 14905226 23024257))) (.lf 19001126 29346852)) (.spT (.spC (.spT (.lf 12865027 19826747) (.lf 14902475 22970238)) (.spT (.lf 12840046 19789446) (.lf 14873538 22926833))) (.lf 18964050 29254163))) (.spC (.spT (.spC (.spT (.lf 12814993 19740225) (.lf 14844516 22871490)) (.spT (.lf 12802527 19699950) (.lf 14830076 22828170))) (.lf 18927047 29143154)) (.spT (.spC (.spT (.lf 12789988 19647780) (.lf 14815552 22772935)) (.spT (.lf 12777546 19607584) (.lf 14801139 22729699))) (.lf 18890116 29032361)))))) = true) ∧
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12753313 19556519) (.lf 14773069 22672713)) (.spT (.lf 12683244 19458748) (.lf 14758684 22629559))) (.lf 18854291 28934653)) (.spT (.spC (.spT (.lf 12722232 19457655) (.lf 14737065 22566254)) (.spT (.lf 12652321 19374447) (.lf 14722701 22537527))) (.lf 18826672 28833385))) (.spC (.spT (.spC (.spT (.lf 12633809 19382552) (.lf 14701159 22483578)) (.spT (.lf 12621483 19342550) (.lf 14686817 22440550))) (.lf 18799126 28741539)) (.spT (.spC (.spT (.lf 12603007 19296306) (.lf 14665317 22389771)) (.spT (.lf 12590705 19256381) (.lf 14651002 22346827))) (.lf 18762444 28649836)))) (.spC (.spC (.spT (.spC (.spT (.lf 12572084 19212732) (.lf 14629334 22298607)) (.spT (.lf 12559807 19172886) (.lf 14615048 22255747))) (.lf 18725548 28539218)) (.spT (.spC (.spT (.lf 12547553 19126361) (.lf 14600789 22206215)) (.spT (.lf 12523022 19089564) (.lf 14572244 22163397))) (.lf 18707279 28447874))) (.spC (.spT (.spC (.spT (.lf 12510841 18999583) (.lf 14558069 22127293)) (.spT (.lf 12498599 18959909) (.lf 14543824 22084559))) (.lf 18670795 28356779)) (.spT (.spC (.spT (.lf 12486429 18969303) (.lf 14529663 22034154)) (.spT (.lf 12417511 18872950) (.lf 14515446 21991503))) (.lf 18634364 28265702))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12405488 18833882) (.lf 14501392 21949416)) (.spT (.lf 12393337 18794324) (.lf 14487189 21906806))) (.lf 18616322 28174930)) (.spT (.spC (.spT (.lf 12375201 18754687) (.lf 14465988 21862614)) (.spT (.lf 12407333 18718233) (.lf 14437623 21820067))) (.lf 18589078 28093200))) (.spC (.spT (.spC (.spT (.lf 12344985 18675656) (.lf 14430667 21775995)) (.spT (.lf 12332870 18594061) (.lf 14416505 21747671))) (.lf 18561888 28011629)) (.spT (.spC (.spT (.lf 12317391 18547964) (.lf 14398411 21697616)) (.spT (.lf 12305420 18509047) (.lf 14384418 21655638))) (.lf 18525670 27921083)))) (.spC (.spC (.spT (.spC (.spT (.lf 12237327 18470131) (.lf 14370439 21613664)) (.spT (.lf 12225423 18431252) (.lf 14356460 21571727))) (.lf 18507666 27831083)) (.spT (.spC (.spT (.lf 12213449 18398115) (.lf 14342399 21535515)) (.spT (.lf 12201569 18359311) (.lf 14328448 21493659))) (.lf 18471554 27740802))) (.spC (.spT (.spC (.spT (.lf 12177807 18308624) (.lf 14300544 21436868)) (.spT (.lf 12177807 18280748) (.lf 14300544 21408992))) (.lf 18453550 27668771)) (.spT (.spC (.spT (.lf 12159997 18250008) (.lf 14279630 21373677)) (.spT (.lf 12154069 18216719) (.lf 14272668 21338865))) (.lf 18435547 27587755)))))) = true) :=
  ⟨c4_B13_sub_57, c4_B13_sub_58⟩
