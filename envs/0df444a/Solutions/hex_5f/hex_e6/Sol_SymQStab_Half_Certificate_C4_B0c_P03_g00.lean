-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:10:51.742269+00:00
-- url     : https://prove2.me/submissions/87b190bb-2663-43b0-8097-690dbc38cf82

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

private theorem c4_B0c_sub_51_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 55756942 57933950) (.lf 55702492 57879500)) (.lf 75607519 75607519)) (.spT (.spC (.lf 55630221 57807230) (.spT (.lf 52044533 52044533) (.lf 55684548 57861556))) (.lf 75633373 75633373))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52025193 52025193) (.lf 55657385 57829876)) (.spT (.lf 52007130 52007130) (.lf 55657385 57829876))) (.lf 75663971 75663971)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51990305 51990305) (.lf 55657385 57829876)) (.spT (.lf 51974678 51974678) (.lf 55657385 57802713))) (.lf 75698989 75698989)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51960211 51960211) (.lf 55639061 57784142)) (.spT (.lf 51946868 51946868) (.lf 55639061 57784142))) (.lf 75738131 75738131)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51934614 51934614) (.lf 55639061 57784142)) (.spT (.lf 51923417 51923417) (.lf 55639061 57784142))) (.lf 75781123 75781123)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51913242 51913242) (.lf 55611973 57779351)) (.spT (.lf 51904061 51904061) (.lf 55611973 57779351))) (.lf 75827713 75827713)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51895843 51895843) (.lf 55639140 57752015)) (.spT (.lf 51888559 51888559) (.lf 55639140 57752015))) (.lf 75877669 75877669)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51882182 51882182) (.lf 55638888 57751517)) (.spT (.lf 51876685 51876685) (.lf 55638888 57751517))) (.lf 75930776 75930776)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51872042 51872042) (.lf 55638902 57746693)) (.spT (.lf 51868230 51868230) (.lf 55638902 57746693))) (.lf 75986836 75986836)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51865224 51865224) (.lf 55638888 57746445)) (.spT (.lf 51863001 51863001) (.lf 55666069 57746445))) (.lf 76045664 76045664)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51861539 51861539) (.lf 55666069 57746196)) (.spT (.lf 51860817 51860817) (.lf 55666069 57746196))) (.lf 76107090 76107090)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51860813 51860813) (.lf 55655726 57773157)) (.spT (.lf 51861510 51861510) (.lf 55682822 57773157))) (.lf 76170956 76170956)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p12 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51862886 51862886) (.lf 55693237 57772633)) (.spT (.lf 51864924 51864924) (.lf 55693237 57772633))) (.lf 76237114 76237114)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p13 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51867605 51867605) (.lf 55720364 57794689)) (.spT (.lf 51870912 51870912) (.lf 55720364 57794689))) (.lf 76305428 76305428)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_51_p14 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51874829 51874829) (.lf 55747585 57794400)) (.spT (.lf 51879339 51879339) (.lf 55747585 57821674))) (.lf 76375769 76375769)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_51 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 55756942 57933950) (.lf 55702492 57879500)) (.lf 75607519 75607519)) (.spT (.spC (.lf 55630221 57807230) (.spT (.lf 52044533 52044533) (.lf 55684548 57861556))) (.lf 75633373 75633373))) (.spC (.spT (.spC (.spT (.lf 52025193 52025193) (.lf 55657385 57829876)) (.spT (.lf 52007130 52007130) (.lf 55657385 57829876))) (.lf 75663971 75663971)) (.spT (.spC (.spT (.lf 51990305 51990305) (.lf 55657385 57829876)) (.spT (.lf 51974678 51974678) (.lf 55657385 57802713))) (.lf 75698989 75698989)))) (.spC (.spC (.spT (.spC (.spT (.lf 51960211 51960211) (.lf 55639061 57784142)) (.spT (.lf 51946868 51946868) (.lf 55639061 57784142))) (.lf 75738131 75738131)) (.spT (.spC (.spT (.lf 51934614 51934614) (.lf 55639061 57784142)) (.spT (.lf 51923417 51923417) (.lf 55639061 57784142))) (.lf 75781123 75781123))) (.spC (.spT (.spC (.spT (.lf 51913242 51913242) (.lf 55611973 57779351)) (.spT (.lf 51904061 51904061) (.lf 55611973 57779351))) (.lf 75827713 75827713)) (.spT (.spC (.spT (.lf 51895843 51895843) (.lf 55639140 57752015)) (.spT (.lf 51888559 51888559) (.lf 55639140 57752015))) (.lf 75877669 75877669))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 51882182 51882182) (.lf 55638888 57751517)) (.spT (.lf 51876685 51876685) (.lf 55638888 57751517))) (.lf 75930776 75930776)) (.spT (.spC (.spT (.lf 51872042 51872042) (.lf 55638902 57746693)) (.spT (.lf 51868230 51868230) (.lf 55638902 57746693))) (.lf 75986836 75986836))) (.spC (.spT (.spC (.spT (.lf 51865224 51865224) (.lf 55638888 57746445)) (.spT (.lf 51863001 51863001) (.lf 55666069 57746445))) (.lf 76045664 76045664)) (.spT (.spC (.spT (.lf 51861539 51861539) (.lf 55666069 57746196)) (.spT (.lf 51860817 51860817) (.lf 55666069 57746196))) (.lf 76107090 76107090)))) (.spC (.spC (.spT (.spC (.spT (.lf 51860813 51860813) (.lf 55655726 57773157)) (.spT (.lf 51861510 51861510) (.lf 55682822 57773157))) (.lf 76170956 76170956)) (.spT (.spC (.spT (.lf 51862886 51862886) (.lf 55693237 57772633)) (.spT (.lf 51864924 51864924) (.lf 55693237 57772633))) (.lf 76237114 76237114))) (.spC (.spT (.spC (.spT (.lf 51867605 51867605) (.lf 55720364 57794689)) (.spT (.lf 51870912 51870912) (.lf 55720364 57794689))) (.lf 76305428 76305428)) (.spT (.spC (.spT (.lf 51874829 51874829) (.lf 55747585 57794400)) (.spT (.lf 51879339 51879339) (.lf 55747585 57821674))) (.lf 76375769 76375769)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B0c_sub_51_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) c4_B0c_sub_51_p1 c4_B0c_sub_51_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) c4_B0c_sub_51_p3 c4_B0c_sub_51_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) c4_B0c_sub_51_p5 c4_B0c_sub_51_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) c4_B0c_sub_51_p7 c4_B0c_sub_51_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) c4_B0c_sub_51_p9 c4_B0c_sub_51_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) c4_B0c_sub_51_p11 c4_B0c_sub_51_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) c4_B0c_sub_51_p13 c4_B0c_sub_51_p14))))

private theorem c4_B0c_sub_52_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.lf 100381854 105777291) (.spT (.lf 94033049 94033049) (.lf 100283730 105679166))) (.lf 138721016 138721016)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93983071 93983071) (.lf 100332504 105700230)) (.spT (.lf 93948470 93948470) (.lf 100332504 105651095))) (.lf 138949025 138949025)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93927810 93927810) (.lf 100363466 105689249)) (.spT (.lf 93919819 93919819) (.lf 100412447 105689249))) (.lf 139227834 139227834)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93923364 93923364) (.lf 100412447 105677861)) (.spT (.lf 93937435 93937435) (.lf 100510602 105726938))) (.lf 139547699 139547699)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93961127 93961127) (.lf 100558917 105764189)) (.spT (.lf 93993628 93993628) (.lf 100608090 105862535))) (.lf 139900958 139900958)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94034207 94034207) (.lf 100706244 105859441)) (.spT (.lf 94082207 94082207) (.lf 100804782 105957979))) (.lf 140281512 140281512)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94137033 94137033) (.lf 100903129 106023908)) (.spT (.lf 94198144 94198144) (.lf 101001956 106122736))) (.lf 140684469 140684469)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94265054 94265054) (.lf 101050356 106207883)) (.spT (.lf 94337316 94337316) (.lf 101199032 106257442))) (.lf 141105864 141105864)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94414526 94414526) (.lf 101292724 106386909)) (.spT (.lf 94496314 94496314) (.lf 101392128 106486313))) (.lf 141542465 141542465)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94582344 94582344) (.lf 101540505 106631336)) (.spT (.lf 94672305 94672305) (.lf 101640152 106681160))) (.lf 141991614 141991614)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94765915 94765915) (.lf 101818625 106816004)) (.spT (.lf 94862913 94862913) (.lf 101918154 106915534))) (.lf 142451116 142451116)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94963060 94963060) (.lf 102067302 107060550)) (.spT (.lf 95066136 95066136) (.lf 102167124 107160371))) (.lf 142919147 142919147)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p12 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95171938 95171938) (.lf 102367416 107295665)) (.spT (.lf 95280278 95280278) (.lf 102467580 107445911))) (.lf 143394183 143394183)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p13 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95390983 95390983) (.lf 102567303 107591849)) (.spT (.lf 95503893 95503893) (.lf 102768218 107692307))) (.lf 143874946 143874946)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p14 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95618861 95618861) (.lf 102918538 107878867)) (.spT (.lf 95735747 95735747) (.lf 103019339 107979669))) (.lf 144360359 144360359)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_52_p15 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95854425 95854425) (.lf 103147207 108112383)) (.spT (.lf 95974776 95974776) (.lf 103348470 108263330))) (.lf 144849512 144849512)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_52 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 100381854 105777291) (.spT (.lf 94033049 94033049) (.lf 100283730 105679166))) (.lf 138721016 138721016)) (.spT (.spC (.spT (.lf 93983071 93983071) (.lf 100332504 105700230)) (.spT (.lf 93948470 93948470) (.lf 100332504 105651095))) (.lf 138949025 138949025))) (.spC (.spT (.spC (.spT (.lf 93927810 93927810) (.lf 100363466 105689249)) (.spT (.lf 93919819 93919819) (.lf 100412447 105689249))) (.lf 139227834 139227834)) (.spT (.spC (.spT (.lf 93923364 93923364) (.lf 100412447 105677861)) (.spT (.lf 93937435 93937435) (.lf 100510602 105726938))) (.lf 139547699 139547699)))) (.spC (.spC (.spT (.spC (.spT (.lf 93961127 93961127) (.lf 100558917 105764189)) (.spT (.lf 93993628 93993628) (.lf 100608090 105862535))) (.lf 139900958 139900958)) (.spT (.spC (.spT (.lf 94034207 94034207) (.lf 100706244 105859441)) (.spT (.lf 94082207 94082207) (.lf 100804782 105957979))) (.lf 140281512 140281512))) (.spC (.spT (.spC (.spT (.lf 94137033 94137033) (.lf 100903129 106023908)) (.spT (.lf 94198144 94198144) (.lf 101001956 106122736))) (.lf 140684469 140684469)) (.spT (.spC (.spT (.lf 94265054 94265054) (.lf 101050356 106207883)) (.spT (.lf 94337316 94337316) (.lf 101199032 106257442))) (.lf 141105864 141105864))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 94414526 94414526) (.lf 101292724 106386909)) (.spT (.lf 94496314 94496314) (.lf 101392128 106486313))) (.lf 141542465 141542465)) (.spT (.spC (.spT (.lf 94582344 94582344) (.lf 101540505 106631336)) (.spT (.lf 94672305 94672305) (.lf 101640152 106681160))) (.lf 141991614 141991614))) (.spC (.spT (.spC (.spT (.lf 94765915 94765915) (.lf 101818625 106816004)) (.spT (.lf 94862913 94862913) (.lf 101918154 106915534))) (.lf 142451116 142451116)) (.spT (.spC (.spT (.lf 94963060 94963060) (.lf 102067302 107060550)) (.spT (.lf 95066136 95066136) (.lf 102167124 107160371))) (.lf 142919147 142919147)))) (.spC (.spC (.spT (.spC (.spT (.lf 95171938 95171938) (.lf 102367416 107295665)) (.spT (.lf 95280278 95280278) (.lf 102467580 107445911))) (.lf 143394183 143394183)) (.spT (.spC (.spT (.lf 95390983 95390983) (.lf 102567303 107591849)) (.spT (.lf 95503893 95503893) (.lf 102768218 107692307))) (.lf 143874946 143874946))) (.spC (.spT (.spC (.spT (.lf 95618861 95618861) (.lf 102918538 107878867)) (.spT (.lf 95735747 95735747) (.lf 103019339 107979669))) (.lf 144360359 144360359)) (.spT (.spC (.spT (.lf 95854425 95854425) (.lf 103147207 108112383)) (.spT (.lf 95974776 95974776) (.lf 103348470 108263330))) (.lf 144849512 144849512)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B0c_sub_52_p0 c4_B0c_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B0c_sub_52_p2 c4_B0c_sub_52_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B0c_sub_52_p4 c4_B0c_sub_52_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B0c_sub_52_p6 c4_B0c_sub_52_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B0c_sub_52_p8 c4_B0c_sub_52_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B0c_sub_52_p10 c4_B0c_sub_52_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B0c_sub_52_p12 c4_B0c_sub_52_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B0c_sub_52_p14 c4_B0c_sub_52_p15))))

private theorem c4_B0c_sub_53_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 174446387 174446387) (.lf 185396497 199593437)) (.spT (.lf 174937092 174937092) (.lf 186123185 200229290))) (.spC (.lf 252901120 276749711) (.lf 252901120 276749711))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_53_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 175472257 175472257) (.lf 186808955 200855582)) (.spT (.lf 176042545 176042545) (.lf 187538677 201311659))) (.spC (.lf 255997457 279783852) (.lf 255997457 279783852))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_53_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 176640665 176640665) (.lf 188182616 202175695)) (.spT (.lf 177260868 177260868) (.lf 188918423 202911502))) (.spC (.lf 258131964 281854045) (.lf 258131964 281854045))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_53_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 177898577 177898577) (.lf 189750491 203592180)) (.spT (.lf 178550122 178550122) (.lf 190493155 204334843))) (.lf 260537313 284198662)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_53_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 179212541 179212541) (.lf 191240420 205036351)) (.spT (.lf 179883424 179883424) (.lf 192176955 205785579))) (.lf 262840245 286542634)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_53_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 180560804 180560804) (.lf 192929492 206573442)) (.spT (.lf 181243069 181243069) (.lf 193685337 207329288))) (.lf 265161700 288799604)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_53_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 181928888 181928888) (.lf 194440496 208122793)) (.spT (.lf 182617165 182617165) (.lf 195393636 208885305))) (.lf 267500418 291074187)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_53_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 183306988 183306988) (.lf 196156148 209799011)) (.spT (.lf 183997604 183997604) (.lf 196925387 210568251))) (.lf 269860716 293482329)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_53 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 174446387 174446387) (.lf 185396497 199593437)) (.spT (.lf 174937092 174937092) (.lf 186123185 200229290))) (.spC (.lf 252901120 276749711) (.lf 252901120 276749711))) (.spT (.spC (.spT (.lf 175472257 175472257) (.lf 186808955 200855582)) (.spT (.lf 176042545 176042545) (.lf 187538677 201311659))) (.spC (.lf 255997457 279783852) (.lf 255997457 279783852)))) (.spC (.spT (.spC (.spT (.lf 176640665 176640665) (.lf 188182616 202175695)) (.spT (.lf 177260868 177260868) (.lf 188918423 202911502))) (.spC (.lf 258131964 281854045) (.lf 258131964 281854045))) (.spT (.spC (.spT (.lf 177898577 177898577) (.lf 189750491 203592180)) (.spT (.lf 178550122 178550122) (.lf 190493155 204334843))) (.lf 260537313 284198662)))) (.spC (.spC (.spT (.spC (.spT (.lf 179212541 179212541) (.lf 191240420 205036351)) (.spT (.lf 179883424 179883424) (.lf 192176955 205785579))) (.lf 262840245 286542634)) (.spT (.spC (.spT (.lf 180560804 180560804) (.lf 192929492 206573442)) (.spT (.lf 181243069 181243069) (.lf 193685337 207329288))) (.lf 265161700 288799604))) (.spC (.spT (.spC (.spT (.lf 181928888 181928888) (.lf 194440496 208122793)) (.spT (.lf 182617165 182617165) (.lf 195393636 208885305))) (.lf 267500418 291074187)) (.spT (.spC (.spT (.lf 183306988 183306988) (.lf 196156148 209799011)) (.spT (.lf 183997604 183997604) (.lf 196925387 210568251))) (.lf 269860716 293482329))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B0c_sub_53_p0 c4_B0c_sub_53_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B0c_sub_53_p2 c4_B0c_sub_53_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B0c_sub_53_p4 c4_B0c_sub_53_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B0c_sub_53_p6 c4_B0c_sub_53_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 55756942 57933950) (.lf 55702492 57879500)) (.lf 75607519 75607519)) (.spT (.spC (.lf 55630221 57807230) (.spT (.lf 52044533 52044533) (.lf 55684548 57861556))) (.lf 75633373 75633373))) (.spC (.spT (.spC (.spT (.lf 52025193 52025193) (.lf 55657385 57829876)) (.spT (.lf 52007130 52007130) (.lf 55657385 57829876))) (.lf 75663971 75663971)) (.spT (.spC (.spT (.lf 51990305 51990305) (.lf 55657385 57829876)) (.spT (.lf 51974678 51974678) (.lf 55657385 57802713))) (.lf 75698989 75698989)))) (.spC (.spC (.spT (.spC (.spT (.lf 51960211 51960211) (.lf 55639061 57784142)) (.spT (.lf 51946868 51946868) (.lf 55639061 57784142))) (.lf 75738131 75738131)) (.spT (.spC (.spT (.lf 51934614 51934614) (.lf 55639061 57784142)) (.spT (.lf 51923417 51923417) (.lf 55639061 57784142))) (.lf 75781123 75781123))) (.spC (.spT (.spC (.spT (.lf 51913242 51913242) (.lf 55611973 57779351)) (.spT (.lf 51904061 51904061) (.lf 55611973 57779351))) (.lf 75827713 75827713)) (.spT (.spC (.spT (.lf 51895843 51895843) (.lf 55639140 57752015)) (.spT (.lf 51888559 51888559) (.lf 55639140 57752015))) (.lf 75877669 75877669))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 51882182 51882182) (.lf 55638888 57751517)) (.spT (.lf 51876685 51876685) (.lf 55638888 57751517))) (.lf 75930776 75930776)) (.spT (.spC (.spT (.lf 51872042 51872042) (.lf 55638902 57746693)) (.spT (.lf 51868230 51868230) (.lf 55638902 57746693))) (.lf 75986836 75986836))) (.spC (.spT (.spC (.spT (.lf 51865224 51865224) (.lf 55638888 57746445)) (.spT (.lf 51863001 51863001) (.lf 55666069 57746445))) (.lf 76045664 76045664)) (.spT (.spC (.spT (.lf 51861539 51861539) (.lf 55666069 57746196)) (.spT (.lf 51860817 51860817) (.lf 55666069 57746196))) (.lf 76107090 76107090)))) (.spC (.spC (.spT (.spC (.spT (.lf 51860813 51860813) (.lf 55655726 57773157)) (.spT (.lf 51861510 51861510) (.lf 55682822 57773157))) (.lf 76170956 76170956)) (.spT (.spC (.spT (.lf 51862886 51862886) (.lf 55693237 57772633)) (.spT (.lf 51864924 51864924) (.lf 55693237 57772633))) (.lf 76237114 76237114))) (.spC (.spT (.spC (.spT (.lf 51867605 51867605) (.lf 55720364 57794689)) (.spT (.lf 51870912 51870912) (.lf 55720364 57794689))) (.lf 76305428 76305428)) (.spT (.spC (.spT (.lf 51874829 51874829) (.lf 55747585 57794400)) (.spT (.lf 51879339 51879339) (.lf 55747585 57821674))) (.lf 76375769 76375769)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 100381854 105777291) (.spT (.lf 94033049 94033049) (.lf 100283730 105679166))) (.lf 138721016 138721016)) (.spT (.spC (.spT (.lf 93983071 93983071) (.lf 100332504 105700230)) (.spT (.lf 93948470 93948470) (.lf 100332504 105651095))) (.lf 138949025 138949025))) (.spC (.spT (.spC (.spT (.lf 93927810 93927810) (.lf 100363466 105689249)) (.spT (.lf 93919819 93919819) (.lf 100412447 105689249))) (.lf 139227834 139227834)) (.spT (.spC (.spT (.lf 93923364 93923364) (.lf 100412447 105677861)) (.spT (.lf 93937435 93937435) (.lf 100510602 105726938))) (.lf 139547699 139547699)))) (.spC (.spC (.spT (.spC (.spT (.lf 93961127 93961127) (.lf 100558917 105764189)) (.spT (.lf 93993628 93993628) (.lf 100608090 105862535))) (.lf 139900958 139900958)) (.spT (.spC (.spT (.lf 94034207 94034207) (.lf 100706244 105859441)) (.spT (.lf 94082207 94082207) (.lf 100804782 105957979))) (.lf 140281512 140281512))) (.spC (.spT (.spC (.spT (.lf 94137033 94137033) (.lf 100903129 106023908)) (.spT (.lf 94198144 94198144) (.lf 101001956 106122736))) (.lf 140684469 140684469)) (.spT (.spC (.spT (.lf 94265054 94265054) (.lf 101050356 106207883)) (.spT (.lf 94337316 94337316) (.lf 101199032 106257442))) (.lf 141105864 141105864))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 94414526 94414526) (.lf 101292724 106386909)) (.spT (.lf 94496314 94496314) (.lf 101392128 106486313))) (.lf 141542465 141542465)) (.spT (.spC (.spT (.lf 94582344 94582344) (.lf 101540505 106631336)) (.spT (.lf 94672305 94672305) (.lf 101640152 106681160))) (.lf 141991614 141991614))) (.spC (.spT (.spC (.spT (.lf 94765915 94765915) (.lf 101818625 106816004)) (.spT (.lf 94862913 94862913) (.lf 101918154 106915534))) (.lf 142451116 142451116)) (.spT (.spC (.spT (.lf 94963060 94963060) (.lf 102067302 107060550)) (.spT (.lf 95066136 95066136) (.lf 102167124 107160371))) (.lf 142919147 142919147)))) (.spC (.spC (.spT (.spC (.spT (.lf 95171938 95171938) (.lf 102367416 107295665)) (.spT (.lf 95280278 95280278) (.lf 102467580 107445911))) (.lf 143394183 143394183)) (.spT (.spC (.spT (.lf 95390983 95390983) (.lf 102567303 107591849)) (.spT (.lf 95503893 95503893) (.lf 102768218 107692307))) (.lf 143874946 143874946))) (.spC (.spT (.spC (.spT (.lf 95618861 95618861) (.lf 102918538 107878867)) (.spT (.lf 95735747 95735747) (.lf 103019339 107979669))) (.lf 144360359 144360359)) (.spT (.spC (.spT (.lf 95854425 95854425) (.lf 103147207 108112383)) (.spT (.lf 95974776 95974776) (.lf 103348470 108263330))) (.lf 144849512 144849512)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 174446387 174446387) (.lf 185396497 199593437)) (.spT (.lf 174937092 174937092) (.lf 186123185 200229290))) (.spC (.lf 252901120 276749711) (.lf 252901120 276749711))) (.spT (.spC (.spT (.lf 175472257 175472257) (.lf 186808955 200855582)) (.spT (.lf 176042545 176042545) (.lf 187538677 201311659))) (.spC (.lf 255997457 279783852) (.lf 255997457 279783852)))) (.spC (.spT (.spC (.spT (.lf 176640665 176640665) (.lf 188182616 202175695)) (.spT (.lf 177260868 177260868) (.lf 188918423 202911502))) (.spC (.lf 258131964 281854045) (.lf 258131964 281854045))) (.spT (.spC (.spT (.lf 177898577 177898577) (.lf 189750491 203592180)) (.spT (.lf 178550122 178550122) (.lf 190493155 204334843))) (.lf 260537313 284198662)))) (.spC (.spC (.spT (.spC (.spT (.lf 179212541 179212541) (.lf 191240420 205036351)) (.spT (.lf 179883424 179883424) (.lf 192176955 205785579))) (.lf 262840245 286542634)) (.spT (.spC (.spT (.lf 180560804 180560804) (.lf 192929492 206573442)) (.spT (.lf 181243069 181243069) (.lf 193685337 207329288))) (.lf 265161700 288799604))) (.spC (.spT (.spC (.spT (.lf 181928888 181928888) (.lf 194440496 208122793)) (.spT (.lf 182617165 182617165) (.lf 195393636 208885305))) (.lf 267500418 291074187)) (.spT (.spC (.spT (.lf 183306988 183306988) (.lf 196156148 209799011)) (.spT (.lf 183997604 183997604) (.lf 196925387 210568251))) (.lf 269860716 293482329))))) = true) :=
  ⟨c4_B0c_sub_51, c4_B0c_sub_52, c4_B0c_sub_53⟩
