-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:25:38.883107+00:00
-- url     : https://prove2.me/submissions/3e1c253f-2c71-4d37-913e-560e81f803d7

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_16_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13682424 13682424) (.lf 15203512 16462085)) (.spT (.lf 13618239 13618239) (.lf 15129204 16387776))) (.lf 24395402 24395402)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13554853 13554853) (.lf 15076618 16323400)) (.spT (.lf 13492252 13492252) (.lf 15025162 16257242))) (.lf 24280616 24280616)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13430422 13430422) (.lf 14966612 16196825)) (.spT (.lf 13369348 13369348) (.lf 14908148 16131054))) (.lf 24168912 24168912)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13309016 13309016) (.lf 14848521 16062191)) (.spT (.lf 13249413 13249413) (.lf 14797918 16004359))) (.lf 24060174 24060174)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p4 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13190525 13190525) (.lf 14740720 15949140)) (.spT (.lf 13132340 13132340) (.lf 14690410 15884456))) (.lf 23954294 23954294)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p5 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13074846 13074846) (.lf 14633124 15824939)) (.spT (.lf 13018030 13018030) (.lf 14583059 15767723))) (.lf 23851169 23851169)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p6 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12961880 12961880) (.lf 14529040 15713741)) (.spT (.lf 12906384 12906384) (.lf 14486764 15657373))) (.lf 23750700 23750700)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p7 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12851531 12851531) (.lf 14430258 15598486)) (.spT (.lf 12797310 12797310) (.lf 14388187 15542391))) (.lf 23652793 23652793)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p8 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12743710 12743710) (.lf 14325033 15486617)) (.spT (.lf 12690721 12690721) (.lf 14276237 15430850))) (.lf 23557360 23557360)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p9 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12638331 12638331) (.lf 14234413 15386665)) (.spT (.lf 12586532 12586532) (.lf 14185855 15324234))) (.lf 23464314 23464314)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p10 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12535312 12535312) (.lf 14130636 15270760)) (.spT (.lf 12484662 12484662) (.lf 14089217 15222439))) (.lf 23373574 23373574)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p11 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12434574 12434574) (.lf 14038664 15169563)) (.spT (.lf 12385037 12385037) (.lf 13997655 15121720))) (.lf 23285062 23285062)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p12 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12336042 12336042) (.lf 13949746 15068724)) (.spT (.lf 12287580 12287580) (.lf 13902136 15014312))) (.lf 23198704 23198704)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p13 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12239644 12239644) (.lf 13861460 14971320)) (.spT (.lf 12192224 12192224) (.lf 13814082 14917173))) (.lf 23114428 23114428)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p14 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12145312 12145312) (.lf 13777563 14875648)) (.spT (.lf 12098900 12098900) (.lf 13730655 14822038))) (.lf 23032167 23032167)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_16_p15 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12052980 12052980) (.lf 13683799 14779180)) (.spT (.lf 12007544 12007544) (.lf 13643749 14725780))) (.lf 22951855 22951855)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_16 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13682424 13682424) (.lf 15203512 16462085)) (.spT (.lf 13618239 13618239) (.lf 15129204 16387776))) (.lf 24395402 24395402)) (.spT (.spC (.spT (.lf 13554853 13554853) (.lf 15076618 16323400)) (.spT (.lf 13492252 13492252) (.lf 15025162 16257242))) (.lf 24280616 24280616))) (.spC (.spT (.spC (.spT (.lf 13430422 13430422) (.lf 14966612 16196825)) (.spT (.lf 13369348 13369348) (.lf 14908148 16131054))) (.lf 24168912 24168912)) (.spT (.spC (.spT (.lf 13309016 13309016) (.lf 14848521 16062191)) (.spT (.lf 13249413 13249413) (.lf 14797918 16004359))) (.lf 24060174 24060174)))) (.spC (.spC (.spT (.spC (.spT (.lf 13190525 13190525) (.lf 14740720 15949140)) (.spT (.lf 13132340 13132340) (.lf 14690410 15884456))) (.lf 23954294 23954294)) (.spT (.spC (.spT (.lf 13074846 13074846) (.lf 14633124 15824939)) (.spT (.lf 13018030 13018030) (.lf 14583059 15767723))) (.lf 23851169 23851169))) (.spC (.spT (.spC (.spT (.lf 12961880 12961880) (.lf 14529040 15713741)) (.spT (.lf 12906384 12906384) (.lf 14486764 15657373))) (.lf 23750700 23750700)) (.spT (.spC (.spT (.lf 12851531 12851531) (.lf 14430258 15598486)) (.spT (.lf 12797310 12797310) (.lf 14388187 15542391))) (.lf 23652793 23652793))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12743710 12743710) (.lf 14325033 15486617)) (.spT (.lf 12690721 12690721) (.lf 14276237 15430850))) (.lf 23557360 23557360)) (.spT (.spC (.spT (.lf 12638331 12638331) (.lf 14234413 15386665)) (.spT (.lf 12586532 12586532) (.lf 14185855 15324234))) (.lf 23464314 23464314))) (.spC (.spT (.spC (.spT (.lf 12535312 12535312) (.lf 14130636 15270760)) (.spT (.lf 12484662 12484662) (.lf 14089217 15222439))) (.lf 23373574 23373574)) (.spT (.spC (.spT (.lf 12434574 12434574) (.lf 14038664 15169563)) (.spT (.lf 12385037 12385037) (.lf 13997655 15121720))) (.lf 23285062 23285062)))) (.spC (.spC (.spT (.spC (.spT (.lf 12336042 12336042) (.lf 13949746 15068724)) (.spT (.lf 12287580 12287580) (.lf 13902136 15014312))) (.lf 23198704 23198704)) (.spT (.spC (.spT (.lf 12239644 12239644) (.lf 13861460 14971320)) (.spT (.lf 12192224 12192224) (.lf 13814082 14917173))) (.lf 23114428 23114428))) (.spC (.spT (.spC (.spT (.lf 12145312 12145312) (.lf 13777563 14875648)) (.spT (.lf 12098900 12098900) (.lf 13730655 14822038))) (.lf 23032167 23032167)) (.spT (.spC (.spT (.lf 12052980 12052980) (.lf 13683799 14779180)) (.spT (.lf 12007544 12007544) (.lf 13643749 14725780))) (.lf 22951855 22951855)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩) (by decide +kernel) c4_B1a_sub_16_p0 c4_B1a_sub_16_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩) (by decide +kernel) c4_B1a_sub_16_p2 c4_B1a_sub_16_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩) (by decide +kernel) c4_B1a_sub_16_p4 c4_B1a_sub_16_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩) (by decide +kernel) c4_B1a_sub_16_p6 c4_B1a_sub_16_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩) (by decide +kernel) c4_B1a_sub_16_p8 c4_B1a_sub_16_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩) (by decide +kernel) c4_B1a_sub_16_p10 c4_B1a_sub_16_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩) (by decide +kernel) c4_B1a_sub_16_p12 c4_B1a_sub_16_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩) (by decide +kernel) c4_B1a_sub_16_p14 c4_B1a_sub_16_p15))))

private theorem c4_B1a_sub_17_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11962585 11962585) (.lf 13602621 14682674)) (.spT (.lf 11918095 11918095) (.lf 13562750 14642803))) (.lf 22873430 22873430)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_17_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11874067 11874067) (.lf 13526557 14597284)) (.spT (.lf 11830493 11830493) (.lf 13480459 14551186))) (.lf 22796831 22796831)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_17_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11787367 11787367) (.lf 13440945 14506701)) (.spT (.lf 11744682 11744682) (.lf 13401606 14460805))) (.lf 22722003 22722003)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_17_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11702431 11702431) (.lf 13362445 14418926)) (.spT (.lf 11660608 11660608) (.lf 13323259 14373209))) (.lf 21743774 23554770)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_17_p4 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11619206 11619206) (.lf 13287529 14332504)) (.spT (.lf 11578218 11578218) (.lf 13248715 14293690))) (.lf 21716965 23457802)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_17_p5 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11537639 11537639) (.lf 13209951 14252155)) (.spT (.lf 11497462 11497462) (.lf 13171287 14207048))) (.lf 21632299 23354765)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_17_p6 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11457682 11457682) (.lf 13132774 14169920)) (.spT (.lf 11418293 11418293) (.lf 13094262 14124988))) (.lf 21547962 23269135)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_17_p7 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11379288 11379288) (.lf 13065030 14088740)) (.spT (.lf 10889645 11709810) (.lf 13026865 14050575))) (.lf 21531451 23242849)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_17 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11962585 11962585) (.lf 13602621 14682674)) (.spT (.lf 11918095 11918095) (.lf 13562750 14642803))) (.lf 22873430 22873430)) (.spT (.spC (.spT (.lf 11874067 11874067) (.lf 13526557 14597284)) (.spT (.lf 11830493 11830493) (.lf 13480459 14551186))) (.lf 22796831 22796831))) (.spC (.spT (.spC (.spT (.lf 11787367 11787367) (.lf 13440945 14506701)) (.spT (.lf 11744682 11744682) (.lf 13401606 14460805))) (.lf 22722003 22722003)) (.spT (.spC (.spT (.lf 11702431 11702431) (.lf 13362445 14418926)) (.spT (.lf 11660608 11660608) (.lf 13323259 14373209))) (.lf 21743774 23554770)))) (.spC (.spC (.spT (.spC (.spT (.lf 11619206 11619206) (.lf 13287529 14332504)) (.spT (.lf 11578218 11578218) (.lf 13248715 14293690))) (.lf 21716965 23457802)) (.spT (.spC (.spT (.lf 11537639 11537639) (.lf 13209951 14252155)) (.spT (.lf 11497462 11497462) (.lf 13171287 14207048))) (.lf 21632299 23354765))) (.spC (.spT (.spC (.spT (.lf 11457682 11457682) (.lf 13132774 14169920)) (.spT (.lf 11418293 11418293) (.lf 13094262 14124988))) (.lf 21547962 23269135)) (.spT (.spC (.spT (.lf 11379288 11379288) (.lf 13065030 14088740)) (.spT (.lf 10889645 11709810) (.lf 13026865 14050575))) (.lf 21531451 23242849))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) c4_B1a_sub_17_p0 c4_B1a_sub_17_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) c4_B1a_sub_17_p2 c4_B1a_sub_17_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) c4_B1a_sub_17_p4 c4_B1a_sub_17_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) c4_B1a_sub_17_p6 c4_B1a_sub_17_p7)))

private theorem c4_B1a_sub_18_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10863056 11676824) (.lf 12995058 14011874)) (.spT (.lf 10836574 11638165) (.lf 12963378 13967522))) (.lf 21447461 23149283)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10804878 11612706) (.lf 12925461 13935249)) (.spT (.lf 10773223 11581642) (.lf 12887594 13897382))) (.spC (.lf 21363845 23122940) (.lf 21363845 23122940))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10743619 11545487) (.lf 12852180 13854864)) (.spT (.lf 10717467 11513566) (.lf 12820895 13817321))) (.spC (.lf 21357729 23040356) (.lf 21357729 23040356))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 10691314 11487183) (.lf 10691314 11487183)) (.lf 12789609 13785315)) (.spT (.spC (.lf 10665263 11455386) (.lf 10623601 11444970)) (.lf 12758445 13747919))) (.spC (.lf 21274463 22947462) (.lf 21274463 22947462))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p4 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 10603065 11424041) (.lf 10587488 11403271)) (.lf 12721310 13709902)) (.spT (.spC (.spT (.lf 9875893 9875893) (.lf 10571991 11386054)) (.spT (.lf 9858140 9858140) (.lf 10551262 11370507))) (.lf 12696464 13672632))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p5 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 21202183 22932023) (.lf 21191831 22880260)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p6 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9840467 9840467) (.lf 10537417 11346989)) (.spT (.lf 9822876 9822876) (.lf 10521913 11326317))) (.lf 12661148 13642711)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p7 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9805364 9805364) (.lf 10510587 11315816)) (.spT (.lf 9787931 9787931) (.lf 10479943 11295387))) (.lf 15337717 15337717)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p8 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 21129856 22850074) (.spT (.lf 19770581 19770581) (.lf 21150491 22829439))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p9 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9770577 9770577) (.lf 10467824 11274296)) (.spT (.lf 9753302 9753302) (.lf 10457592 11258947))) (.lf 15305761 15305761)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p10 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9736104 9736104) (.lf 10439029 11239787)) (.spT (.lf 9718983 9718983) (.lf 10423782 11224540))) (.lf 15274113 15274113)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p11 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19740826 19740826) (.lf 21102847 22788945)) (.spT (.lf 19711376 19711376) (.lf 21082218 22758002))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p12 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9701939 9701939) (.lf 10408485 11211088)) (.spT (.lf 9684972 9684972) (.lf 10398350 11190819))) (.lf 15242769 15242769)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p13 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9668080 9668080) (.lf 10378061 11169819)) (.spT (.lf 9651263 9651263) (.lf 10362888 11154647))) (.lf 15211723 15211723)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_18_p14 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19682226 19682226) (.lf 21061670 22725777)) (.spT (.lf 19653373 19653373) (.lf 21030849 22705229))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_18 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10863056 11676824) (.lf 12995058 14011874)) (.spT (.lf 10836574 11638165) (.lf 12963378 13967522))) (.lf 21447461 23149283)) (.spT (.spC (.spT (.lf 10804878 11612706) (.lf 12925461 13935249)) (.spT (.lf 10773223 11581642) (.lf 12887594 13897382))) (.spC (.lf 21363845 23122940) (.lf 21363845 23122940)))) (.spC (.spT (.spC (.spT (.lf 10743619 11545487) (.lf 12852180 13854864)) (.spT (.lf 10717467 11513566) (.lf 12820895 13817321))) (.spC (.lf 21357729 23040356) (.lf 21357729 23040356))) (.spT (.spC (.spT (.spC (.lf 10691314 11487183) (.lf 10691314 11487183)) (.lf 12789609 13785315)) (.spT (.spC (.lf 10665263 11455386) (.lf 10623601 11444970)) (.lf 12758445 13747919))) (.spC (.lf 21274463 22947462) (.lf 21274463 22947462))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 10603065 11424041) (.lf 10587488 11403271)) (.lf 12721310 13709902)) (.spT (.spC (.spT (.lf 9875893 9875893) (.lf 10571991 11386054)) (.spT (.lf 9858140 9858140) (.lf 10551262 11370507))) (.lf 12696464 13672632))) (.spC (.lf 21202183 22932023) (.lf 21191831 22880260))) (.spT (.spC (.spT (.spC (.spT (.lf 9840467 9840467) (.lf 10537417 11346989)) (.spT (.lf 9822876 9822876) (.lf 10521913 11326317))) (.lf 12661148 13642711)) (.spT (.spC (.spT (.lf 9805364 9805364) (.lf 10510587 11315816)) (.spT (.lf 9787931 9787931) (.lf 10479943 11295387))) (.lf 15337717 15337717))) (.spC (.lf 21129856 22850074) (.spT (.lf 19770581 19770581) (.lf 21150491 22829439))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9770577 9770577) (.lf 10467824 11274296)) (.spT (.lf 9753302 9753302) (.lf 10457592 11258947))) (.lf 15305761 15305761)) (.spT (.spC (.spT (.lf 9736104 9736104) (.lf 10439029 11239787)) (.spT (.lf 9718983 9718983) (.lf 10423782 11224540))) (.lf 15274113 15274113))) (.spC (.spT (.lf 19740826 19740826) (.lf 21102847 22788945)) (.spT (.lf 19711376 19711376) (.lf 21082218 22758002)))) (.spT (.spC (.spT (.spC (.spT (.lf 9701939 9701939) (.lf 10408485 11211088)) (.spT (.lf 9684972 9684972) (.lf 10398350 11190819))) (.lf 15242769 15242769)) (.spT (.spC (.spT (.lf 9668080 9668080) (.lf 10378061 11169819)) (.spT (.lf 9651263 9651263) (.lf 10362888 11154647))) (.lf 15211723 15211723))) (.spC (.spT (.lf 19682226 19682226) (.lf 21061670 22725777)) (.spT (.lf 19653373 19653373) (.lf 21030849 22705229))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) c4_B1a_sub_18_p0 c4_B1a_sub_18_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) c4_B1a_sub_18_p2 c4_B1a_sub_18_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_18_p4 c4_B1a_sub_18_p5) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩) (by decide +kernel) c4_B1a_sub_18_p6 c4_B1a_sub_18_p7) c4_B1a_sub_18_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩) (by decide +kernel) c4_B1a_sub_18_p9 c4_B1a_sub_18_p10) c4_B1a_sub_18_p11) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩) (by decide +kernel) c4_B1a_sub_18_p12 c4_B1a_sub_18_p13) c4_B1a_sub_18_p14))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13682424 13682424) (.lf 15203512 16462085)) (.spT (.lf 13618239 13618239) (.lf 15129204 16387776))) (.lf 24395402 24395402)) (.spT (.spC (.spT (.lf 13554853 13554853) (.lf 15076618 16323400)) (.spT (.lf 13492252 13492252) (.lf 15025162 16257242))) (.lf 24280616 24280616))) (.spC (.spT (.spC (.spT (.lf 13430422 13430422) (.lf 14966612 16196825)) (.spT (.lf 13369348 13369348) (.lf 14908148 16131054))) (.lf 24168912 24168912)) (.spT (.spC (.spT (.lf 13309016 13309016) (.lf 14848521 16062191)) (.spT (.lf 13249413 13249413) (.lf 14797918 16004359))) (.lf 24060174 24060174)))) (.spC (.spC (.spT (.spC (.spT (.lf 13190525 13190525) (.lf 14740720 15949140)) (.spT (.lf 13132340 13132340) (.lf 14690410 15884456))) (.lf 23954294 23954294)) (.spT (.spC (.spT (.lf 13074846 13074846) (.lf 14633124 15824939)) (.spT (.lf 13018030 13018030) (.lf 14583059 15767723))) (.lf 23851169 23851169))) (.spC (.spT (.spC (.spT (.lf 12961880 12961880) (.lf 14529040 15713741)) (.spT (.lf 12906384 12906384) (.lf 14486764 15657373))) (.lf 23750700 23750700)) (.spT (.spC (.spT (.lf 12851531 12851531) (.lf 14430258 15598486)) (.spT (.lf 12797310 12797310) (.lf 14388187 15542391))) (.lf 23652793 23652793))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12743710 12743710) (.lf 14325033 15486617)) (.spT (.lf 12690721 12690721) (.lf 14276237 15430850))) (.lf 23557360 23557360)) (.spT (.spC (.spT (.lf 12638331 12638331) (.lf 14234413 15386665)) (.spT (.lf 12586532 12586532) (.lf 14185855 15324234))) (.lf 23464314 23464314))) (.spC (.spT (.spC (.spT (.lf 12535312 12535312) (.lf 14130636 15270760)) (.spT (.lf 12484662 12484662) (.lf 14089217 15222439))) (.lf 23373574 23373574)) (.spT (.spC (.spT (.lf 12434574 12434574) (.lf 14038664 15169563)) (.spT (.lf 12385037 12385037) (.lf 13997655 15121720))) (.lf 23285062 23285062)))) (.spC (.spC (.spT (.spC (.spT (.lf 12336042 12336042) (.lf 13949746 15068724)) (.spT (.lf 12287580 12287580) (.lf 13902136 15014312))) (.lf 23198704 23198704)) (.spT (.spC (.spT (.lf 12239644 12239644) (.lf 13861460 14971320)) (.spT (.lf 12192224 12192224) (.lf 13814082 14917173))) (.lf 23114428 23114428))) (.spC (.spT (.spC (.spT (.lf 12145312 12145312) (.lf 13777563 14875648)) (.spT (.lf 12098900 12098900) (.lf 13730655 14822038))) (.lf 23032167 23032167)) (.spT (.spC (.spT (.lf 12052980 12052980) (.lf 13683799 14779180)) (.spT (.lf 12007544 12007544) (.lf 13643749 14725780))) (.lf 22951855 22951855)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11962585 11962585) (.lf 13602621 14682674)) (.spT (.lf 11918095 11918095) (.lf 13562750 14642803))) (.lf 22873430 22873430)) (.spT (.spC (.spT (.lf 11874067 11874067) (.lf 13526557 14597284)) (.spT (.lf 11830493 11830493) (.lf 13480459 14551186))) (.lf 22796831 22796831))) (.spC (.spT (.spC (.spT (.lf 11787367 11787367) (.lf 13440945 14506701)) (.spT (.lf 11744682 11744682) (.lf 13401606 14460805))) (.lf 22722003 22722003)) (.spT (.spC (.spT (.lf 11702431 11702431) (.lf 13362445 14418926)) (.spT (.lf 11660608 11660608) (.lf 13323259 14373209))) (.lf 21743774 23554770)))) (.spC (.spC (.spT (.spC (.spT (.lf 11619206 11619206) (.lf 13287529 14332504)) (.spT (.lf 11578218 11578218) (.lf 13248715 14293690))) (.lf 21716965 23457802)) (.spT (.spC (.spT (.lf 11537639 11537639) (.lf 13209951 14252155)) (.spT (.lf 11497462 11497462) (.lf 13171287 14207048))) (.lf 21632299 23354765))) (.spC (.spT (.spC (.spT (.lf 11457682 11457682) (.lf 13132774 14169920)) (.spT (.lf 11418293 11418293) (.lf 13094262 14124988))) (.lf 21547962 23269135)) (.spT (.spC (.spT (.lf 11379288 11379288) (.lf 13065030 14088740)) (.spT (.lf 10889645 11709810) (.lf 13026865 14050575))) (.lf 21531451 23242849))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10863056 11676824) (.lf 12995058 14011874)) (.spT (.lf 10836574 11638165) (.lf 12963378 13967522))) (.lf 21447461 23149283)) (.spT (.spC (.spT (.lf 10804878 11612706) (.lf 12925461 13935249)) (.spT (.lf 10773223 11581642) (.lf 12887594 13897382))) (.spC (.lf 21363845 23122940) (.lf 21363845 23122940)))) (.spC (.spT (.spC (.spT (.lf 10743619 11545487) (.lf 12852180 13854864)) (.spT (.lf 10717467 11513566) (.lf 12820895 13817321))) (.spC (.lf 21357729 23040356) (.lf 21357729 23040356))) (.spT (.spC (.spT (.spC (.lf 10691314 11487183) (.lf 10691314 11487183)) (.lf 12789609 13785315)) (.spT (.spC (.lf 10665263 11455386) (.lf 10623601 11444970)) (.lf 12758445 13747919))) (.spC (.lf 21274463 22947462) (.lf 21274463 22947462))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 10603065 11424041) (.lf 10587488 11403271)) (.lf 12721310 13709902)) (.spT (.spC (.spT (.lf 9875893 9875893) (.lf 10571991 11386054)) (.spT (.lf 9858140 9858140) (.lf 10551262 11370507))) (.lf 12696464 13672632))) (.spC (.lf 21202183 22932023) (.lf 21191831 22880260))) (.spT (.spC (.spT (.spC (.spT (.lf 9840467 9840467) (.lf 10537417 11346989)) (.spT (.lf 9822876 9822876) (.lf 10521913 11326317))) (.lf 12661148 13642711)) (.spT (.spC (.spT (.lf 9805364 9805364) (.lf 10510587 11315816)) (.spT (.lf 9787931 9787931) (.lf 10479943 11295387))) (.lf 15337717 15337717))) (.spC (.lf 21129856 22850074) (.spT (.lf 19770581 19770581) (.lf 21150491 22829439))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9770577 9770577) (.lf 10467824 11274296)) (.spT (.lf 9753302 9753302) (.lf 10457592 11258947))) (.lf 15305761 15305761)) (.spT (.spC (.spT (.lf 9736104 9736104) (.lf 10439029 11239787)) (.spT (.lf 9718983 9718983) (.lf 10423782 11224540))) (.lf 15274113 15274113))) (.spC (.spT (.lf 19740826 19740826) (.lf 21102847 22788945)) (.spT (.lf 19711376 19711376) (.lf 21082218 22758002)))) (.spT (.spC (.spT (.spC (.spT (.lf 9701939 9701939) (.lf 10408485 11211088)) (.spT (.lf 9684972 9684972) (.lf 10398350 11190819))) (.lf 15242769 15242769)) (.spT (.spC (.spT (.lf 9668080 9668080) (.lf 10378061 11169819)) (.spT (.lf 9651263 9651263) (.lf 10362888 11154647))) (.lf 15211723 15211723))) (.spC (.spT (.lf 19682226 19682226) (.lf 21061670 22725777)) (.spT (.lf 19653373 19653373) (.lf 21030849 22705229))))))) = true) :=
  ⟨c4_B1a_sub_16, c4_B1a_sub_17, c4_B1a_sub_18⟩
