-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:21:59.321998+00:00
-- url     : https://prove2.me/submissions/75e1a025-0c0e-4747-94cf-b1e2d3588328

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_81_p0 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15109776 19501251) (.lf 17502727 22646272)) (.spT (.lf 15034065 19460076) (.lf 17494185 22603562))) (.lf 27135619 35158506)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p1 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15026725 19422479) (.lf 17485643 22564430)) (.spT (.lf 15012050 19391395) (.lf 17468567 22530279))) (.lf 27165974 35079093)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p2 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15003882 19352248) (.lf 17459063 22489423)) (.spT (.lf 14996563 19311195) (.lf 17450546 22446840))) (.lf 27209566 35013618)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p3 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14989244 19272899) (.lf 17442030 22407014)) (.spT (.lf 14989244 19238833) (.lf 17442030 22372948))) (.lf 27209566 34948242)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p4 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14974628 19202798) (.lf 17425021 22333856)) (.spT (.lf 14967312 19161765) (.lf 17416509 22291294))) (.lf 27196313 34868976)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p5 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14959083 19132139) (.lf 17406932 22259947)) (.spT (.lf 14951785 19091209) (.lf 17398441 22217491))) (.lf 27239897 34803600)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p6 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14944488 19061323) (.lf 17389950 22186080)) (.spT (.lf 14937191 19028884) (.lf 17381459 22152115))) (.lf 27283481 34738224)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p7 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14928870 18990743) (.lf 17371776 22112234)) (.spT (.lf 14921591 18949916) (.lf 17363306 22069885))) (.lf 27283481 34672849)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p8 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14846520 18860619) (.lf 17354836 22046859)) (.spT (.lf 14907033 18887584) (.lf 17346366 22004509))) (.lf 27283481 34607473)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p9 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14907030 18855438) (.lf 17346362 21972362)) (.spT (.lf 14832021 18763812) (.lf 17337888 21946940))) (.lf 27296803 34556058)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p10 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14824765 18725451) (.lf 17329406 21907021)) (.spT (.lf 14817516 18701584) (.lf 17320932 21881599))) (.lf 27296790 34490711)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p11 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14815184 18661774) (.lf 17318206 21841289)) (.spT (.lf 14800759 18631145) (.lf 17301344 21807563))) (.lf 27384000 34523388)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p12 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14740373 18605871) (.lf 17309796 21783841)) (.spT (.lf 14726006 18566790) (.lf 17292924 21741663))) (.lf 27397377 34472135)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p13 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14726006 18537564) (.lf 17292924 21712437)) (.spT (.lf 14718823 18505370) (.lf 17284489 21678694))) (.lf 27397377 34417602)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p14 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14711625 18478149) (.lf 17276037 21649921)) (.spT (.lf 14711625 18444407) (.lf 17276037 21616179))) (.lf 27397351 34264925)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_81_p15 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14711625 18428290) (.lf 17276037 21600062)) (.spT (.lf 14697244 18397615) (.lf 17259149 21566287))) (.lf 27424133 34227397)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_81 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15109776 19501251) (.lf 17502727 22646272)) (.spT (.lf 15034065 19460076) (.lf 17494185 22603562))) (.lf 27135619 35158506)) (.spT (.spC (.spT (.lf 15026725 19422479) (.lf 17485643 22564430)) (.spT (.lf 15012050 19391395) (.lf 17468567 22530279))) (.lf 27165974 35079093))) (.spC (.spT (.spC (.spT (.lf 15003882 19352248) (.lf 17459063 22489423)) (.spT (.lf 14996563 19311195) (.lf 17450546 22446840))) (.lf 27209566 35013618)) (.spT (.spC (.spT (.lf 14989244 19272899) (.lf 17442030 22407014)) (.spT (.lf 14989244 19238833) (.lf 17442030 22372948))) (.lf 27209566 34948242)))) (.spC (.spC (.spT (.spC (.spT (.lf 14974628 19202798) (.lf 17425021 22333856)) (.spT (.lf 14967312 19161765) (.lf 17416509 22291294))) (.lf 27196313 34868976)) (.spT (.spC (.spT (.lf 14959083 19132139) (.lf 17406932 22259947)) (.spT (.lf 14951785 19091209) (.lf 17398441 22217491))) (.lf 27239897 34803600))) (.spC (.spT (.spC (.spT (.lf 14944488 19061323) (.lf 17389950 22186080)) (.spT (.lf 14937191 19028884) (.lf 17381459 22152115))) (.lf 27283481 34738224)) (.spT (.spC (.spT (.lf 14928870 18990743) (.lf 17371776 22112234)) (.spT (.lf 14921591 18949916) (.lf 17363306 22069885))) (.lf 27283481 34672849))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14846520 18860619) (.lf 17354836 22046859)) (.spT (.lf 14907033 18887584) (.lf 17346366 22004509))) (.lf 27283481 34607473)) (.spT (.spC (.spT (.lf 14907030 18855438) (.lf 17346362 21972362)) (.spT (.lf 14832021 18763812) (.lf 17337888 21946940))) (.lf 27296803 34556058))) (.spC (.spT (.spC (.spT (.lf 14824765 18725451) (.lf 17329406 21907021)) (.spT (.lf 14817516 18701584) (.lf 17320932 21881599))) (.lf 27296790 34490711)) (.spT (.spC (.spT (.lf 14815184 18661774) (.lf 17318206 21841289)) (.spT (.lf 14800759 18631145) (.lf 17301344 21807563))) (.lf 27384000 34523388)))) (.spC (.spC (.spT (.spC (.spT (.lf 14740373 18605871) (.lf 17309796 21783841)) (.spT (.lf 14726006 18566790) (.lf 17292924 21741663))) (.lf 27397377 34472135)) (.spT (.spC (.spT (.lf 14726006 18537564) (.lf 17292924 21712437)) (.spT (.lf 14718823 18505370) (.lf 17284489 21678694))) (.lf 27397377 34417602))) (.spC (.spT (.spC (.spT (.lf 14711625 18478149) (.lf 17276037 21649921)) (.spT (.lf 14711625 18444407) (.lf 17276037 21616179))) (.lf 27397351 34264925)) (.spT (.spC (.spT (.lf 14711625 18428290) (.lf 17276037 21600062)) (.spT (.lf 14697244 18397615) (.lf 17259149 21566287))) (.lf 27424133 34227397)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B11_sub_81_p0 c4_B11_sub_81_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B11_sub_81_p2 c4_B11_sub_81_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B11_sub_81_p4 c4_B11_sub_81_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B11_sub_81_p6 c4_B11_sub_81_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B11_sub_81_p8 c4_B11_sub_81_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B11_sub_81_p10 c4_B11_sub_81_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B11_sub_81_p12 c4_B11_sub_81_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B11_sub_81_p14 c4_B11_sub_81_p15))))

private theorem c4_B11_sub_82_p0 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14697115 18360179) (.lf 17258997 21528823)) (.spT (.lf 14697115 18326404) (.lf 17258997 21495048))) (.lf 27423891 34172935)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p1 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14689907 18304016) (.lf 17250533 21471106)) (.spT (.lf 14675519 18273326) (.lf 17233637 21437315))) (.lf 27437288 34121394)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p2 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14682681 18241935) (.lf 17242048 21407467)) (.spT (.lf 14682681 18225031) (.lf 17242048 21390563))) (.lf 27450679 34080833)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p3 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14623807 18132851) (.lf 17252049 21367610)) (.spT (.lf 14676935 18169818) (.lf 17235300 21334111))) (.lf 27477486 34043269)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p4 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14662700 18134868) (.lf 17218583 21296092)) (.spT (.lf 14602538 18049288) (.lf 17226958 21279342))) (.lf 27652555 34163541)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p5 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14602566 18019156) (.lf 17226991 21249217)) (.spT (.lf 14588361 17988783) (.lf 17210233 21215701))) (.lf 27666057 34122948)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p6 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14595492 17973788) (.lf 17218644 21202284)) (.spT (.lf 14581280 17943400) (.lf 17201878 21168752))) (.lf 27679579 34082307)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p7 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14588403 17911638) (.lf 17210282 21138566)) (.spT (.lf 14588403 17894864) (.lf 17210282 21121792))) (.lf 27693101 34041656)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p8 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14581308 17863150) (.lf 17201911 21088509)) (.spT (.lf 14588424 17844786) (.lf 17210307 21071718))) (.lf 27720158 34004206)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p9 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14581308 17816152) (.lf 17201911 21041511)) (.spT (.lf 14574188 17792529) (.lf 17193512 21016313))) (.lf 27733694 33963514)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p10 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14540596 17764885) (.lf 17193500 20988666)) (.spT (.lf 14540596 17748078) (.lf 17193500 20971859))) (.lf 27747229 33933783)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p11 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14540576 17714665) (.lf 17193475 20938441)) (.spT (.lf 14540576 17697841) (.lf 17193475 20921618))) (.lf 27774339 33896206)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p12 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14533406 17663402) (.lf 17184998 20885589)) (.spT (.lf 14533406 17646570) (.lf 17184998 20868757))) (.lf 27787835 33866481)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p13 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14499793 17596382) (.lf 17184940 20852122)) (.spT (.lf 14499793 17562686) (.lf 17184940 20818426))) (.lf 27814984 33828850)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p14 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14506870 17541769) (.lf 17193327 20799098)) (.spT (.lf 14506870 17524912) (.lf 17193327 20782242))) (.lf 28004689 33799015)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_82_p15 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14513787 17500477) (.lf 17201525 20759360)) (.spT (.lf 14499696 17486940) (.lf 17184825 20742659))) (.lf 28032065 33772328)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_82 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14697115 18360179) (.lf 17258997 21528823)) (.spT (.lf 14697115 18326404) (.lf 17258997 21495048))) (.lf 27423891 34172935)) (.spT (.spC (.spT (.lf 14689907 18304016) (.lf 17250533 21471106)) (.spT (.lf 14675519 18273326) (.lf 17233637 21437315))) (.lf 27437288 34121394))) (.spC (.spT (.spC (.spT (.lf 14682681 18241935) (.lf 17242048 21407467)) (.spT (.lf 14682681 18225031) (.lf 17242048 21390563))) (.lf 27450679 34080833)) (.spT (.spC (.spT (.lf 14623807 18132851) (.lf 17252049 21367610)) (.spT (.lf 14676935 18169818) (.lf 17235300 21334111))) (.lf 27477486 34043269)))) (.spC (.spC (.spT (.spC (.spT (.lf 14662700 18134868) (.lf 17218583 21296092)) (.spT (.lf 14602538 18049288) (.lf 17226958 21279342))) (.lf 27652555 34163541)) (.spT (.spC (.spT (.lf 14602566 18019156) (.lf 17226991 21249217)) (.spT (.lf 14588361 17988783) (.lf 17210233 21215701))) (.lf 27666057 34122948))) (.spC (.spT (.spC (.spT (.lf 14595492 17973788) (.lf 17218644 21202284)) (.spT (.lf 14581280 17943400) (.lf 17201878 21168752))) (.lf 27679579 34082307)) (.spT (.spC (.spT (.lf 14588403 17911638) (.lf 17210282 21138566)) (.spT (.lf 14588403 17894864) (.lf 17210282 21121792))) (.lf 27693101 34041656))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14581308 17863150) (.lf 17201911 21088509)) (.spT (.lf 14588424 17844786) (.lf 17210307 21071718))) (.lf 27720158 34004206)) (.spT (.spC (.spT (.lf 14581308 17816152) (.lf 17201911 21041511)) (.spT (.lf 14574188 17792529) (.lf 17193512 21016313))) (.lf 27733694 33963514))) (.spC (.spT (.spC (.spT (.lf 14540596 17764885) (.lf 17193500 20988666)) (.spT (.lf 14540596 17748078) (.lf 17193500 20971859))) (.lf 27747229 33933783)) (.spT (.spC (.spT (.lf 14540576 17714665) (.lf 17193475 20938441)) (.spT (.lf 14540576 17697841) (.lf 17193475 20921618))) (.lf 27774339 33896206)))) (.spC (.spC (.spT (.spC (.spT (.lf 14533406 17663402) (.lf 17184998 20885589)) (.spT (.lf 14533406 17646570) (.lf 17184998 20868757))) (.lf 27787835 33866481)) (.spT (.spC (.spT (.lf 14499793 17596382) (.lf 17184940 20852122)) (.spT (.lf 14499793 17562686) (.lf 17184940 20818426))) (.lf 27814984 33828850))) (.spC (.spT (.spC (.spT (.lf 14506870 17541769) (.lf 17193327 20799098)) (.spT (.lf 14506870 17524912) (.lf 17193327 20782242))) (.lf 28004689 33799015)) (.spT (.spC (.spT (.lf 14513787 17500477) (.lf 17201525 20759360)) (.spT (.lf 14499696 17486940) (.lf 17184825 20742659))) (.lf 28032065 33772328)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B11_sub_82_p0 c4_B11_sub_82_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B11_sub_82_p2 c4_B11_sub_82_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B11_sub_82_p4 c4_B11_sub_82_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B11_sub_82_p6 c4_B11_sub_82_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B11_sub_82_p8 c4_B11_sub_82_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B11_sub_82_p10 c4_B11_sub_82_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B11_sub_82_p12 c4_B11_sub_82_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B11_sub_82_p14 c4_B11_sub_82_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15109776 19501251) (.lf 17502727 22646272)) (.spT (.lf 15034065 19460076) (.lf 17494185 22603562))) (.lf 27135619 35158506)) (.spT (.spC (.spT (.lf 15026725 19422479) (.lf 17485643 22564430)) (.spT (.lf 15012050 19391395) (.lf 17468567 22530279))) (.lf 27165974 35079093))) (.spC (.spT (.spC (.spT (.lf 15003882 19352248) (.lf 17459063 22489423)) (.spT (.lf 14996563 19311195) (.lf 17450546 22446840))) (.lf 27209566 35013618)) (.spT (.spC (.spT (.lf 14989244 19272899) (.lf 17442030 22407014)) (.spT (.lf 14989244 19238833) (.lf 17442030 22372948))) (.lf 27209566 34948242)))) (.spC (.spC (.spT (.spC (.spT (.lf 14974628 19202798) (.lf 17425021 22333856)) (.spT (.lf 14967312 19161765) (.lf 17416509 22291294))) (.lf 27196313 34868976)) (.spT (.spC (.spT (.lf 14959083 19132139) (.lf 17406932 22259947)) (.spT (.lf 14951785 19091209) (.lf 17398441 22217491))) (.lf 27239897 34803600))) (.spC (.spT (.spC (.spT (.lf 14944488 19061323) (.lf 17389950 22186080)) (.spT (.lf 14937191 19028884) (.lf 17381459 22152115))) (.lf 27283481 34738224)) (.spT (.spC (.spT (.lf 14928870 18990743) (.lf 17371776 22112234)) (.spT (.lf 14921591 18949916) (.lf 17363306 22069885))) (.lf 27283481 34672849))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14846520 18860619) (.lf 17354836 22046859)) (.spT (.lf 14907033 18887584) (.lf 17346366 22004509))) (.lf 27283481 34607473)) (.spT (.spC (.spT (.lf 14907030 18855438) (.lf 17346362 21972362)) (.spT (.lf 14832021 18763812) (.lf 17337888 21946940))) (.lf 27296803 34556058))) (.spC (.spT (.spC (.spT (.lf 14824765 18725451) (.lf 17329406 21907021)) (.spT (.lf 14817516 18701584) (.lf 17320932 21881599))) (.lf 27296790 34490711)) (.spT (.spC (.spT (.lf 14815184 18661774) (.lf 17318206 21841289)) (.spT (.lf 14800759 18631145) (.lf 17301344 21807563))) (.lf 27384000 34523388)))) (.spC (.spC (.spT (.spC (.spT (.lf 14740373 18605871) (.lf 17309796 21783841)) (.spT (.lf 14726006 18566790) (.lf 17292924 21741663))) (.lf 27397377 34472135)) (.spT (.spC (.spT (.lf 14726006 18537564) (.lf 17292924 21712437)) (.spT (.lf 14718823 18505370) (.lf 17284489 21678694))) (.lf 27397377 34417602))) (.spC (.spT (.spC (.spT (.lf 14711625 18478149) (.lf 17276037 21649921)) (.spT (.lf 14711625 18444407) (.lf 17276037 21616179))) (.lf 27397351 34264925)) (.spT (.spC (.spT (.lf 14711625 18428290) (.lf 17276037 21600062)) (.spT (.lf 14697244 18397615) (.lf 17259149 21566287))) (.lf 27424133 34227397)))))) = true) ∧
    (evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14697115 18360179) (.lf 17258997 21528823)) (.spT (.lf 14697115 18326404) (.lf 17258997 21495048))) (.lf 27423891 34172935)) (.spT (.spC (.spT (.lf 14689907 18304016) (.lf 17250533 21471106)) (.spT (.lf 14675519 18273326) (.lf 17233637 21437315))) (.lf 27437288 34121394))) (.spC (.spT (.spC (.spT (.lf 14682681 18241935) (.lf 17242048 21407467)) (.spT (.lf 14682681 18225031) (.lf 17242048 21390563))) (.lf 27450679 34080833)) (.spT (.spC (.spT (.lf 14623807 18132851) (.lf 17252049 21367610)) (.spT (.lf 14676935 18169818) (.lf 17235300 21334111))) (.lf 27477486 34043269)))) (.spC (.spC (.spT (.spC (.spT (.lf 14662700 18134868) (.lf 17218583 21296092)) (.spT (.lf 14602538 18049288) (.lf 17226958 21279342))) (.lf 27652555 34163541)) (.spT (.spC (.spT (.lf 14602566 18019156) (.lf 17226991 21249217)) (.spT (.lf 14588361 17988783) (.lf 17210233 21215701))) (.lf 27666057 34122948))) (.spC (.spT (.spC (.spT (.lf 14595492 17973788) (.lf 17218644 21202284)) (.spT (.lf 14581280 17943400) (.lf 17201878 21168752))) (.lf 27679579 34082307)) (.spT (.spC (.spT (.lf 14588403 17911638) (.lf 17210282 21138566)) (.spT (.lf 14588403 17894864) (.lf 17210282 21121792))) (.lf 27693101 34041656))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14581308 17863150) (.lf 17201911 21088509)) (.spT (.lf 14588424 17844786) (.lf 17210307 21071718))) (.lf 27720158 34004206)) (.spT (.spC (.spT (.lf 14581308 17816152) (.lf 17201911 21041511)) (.spT (.lf 14574188 17792529) (.lf 17193512 21016313))) (.lf 27733694 33963514))) (.spC (.spT (.spC (.spT (.lf 14540596 17764885) (.lf 17193500 20988666)) (.spT (.lf 14540596 17748078) (.lf 17193500 20971859))) (.lf 27747229 33933783)) (.spT (.spC (.spT (.lf 14540576 17714665) (.lf 17193475 20938441)) (.spT (.lf 14540576 17697841) (.lf 17193475 20921618))) (.lf 27774339 33896206)))) (.spC (.spC (.spT (.spC (.spT (.lf 14533406 17663402) (.lf 17184998 20885589)) (.spT (.lf 14533406 17646570) (.lf 17184998 20868757))) (.lf 27787835 33866481)) (.spT (.spC (.spT (.lf 14499793 17596382) (.lf 17184940 20852122)) (.spT (.lf 14499793 17562686) (.lf 17184940 20818426))) (.lf 27814984 33828850))) (.spC (.spT (.spC (.spT (.lf 14506870 17541769) (.lf 17193327 20799098)) (.spT (.lf 14506870 17524912) (.lf 17193327 20782242))) (.lf 28004689 33799015)) (.spT (.spC (.spT (.lf 14513787 17500477) (.lf 17201525 20759360)) (.spT (.lf 14499696 17486940) (.lf 17184825 20742659))) (.lf 28032065 33772328)))))) = true) :=
  ⟨c4_B11_sub_81, c4_B11_sub_82⟩
