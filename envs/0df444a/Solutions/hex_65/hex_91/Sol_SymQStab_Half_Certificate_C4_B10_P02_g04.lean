-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:04.090407+00:00
-- url     : https://prove2.me/submissions/3cfb8f6d-1f21-451b-b771-5de7bdaeed22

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

theorem c4_B10_sub_79 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1232432564 1735926448) (.lf 1348302292 1914997846)) (.lf 1791579758 2592227308)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B10_sub_81_p0 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15194676 19506619) (.lf 17681077 22614621)) (.spT (.lf 15179808 19466409) (.lf 17663777 22571370))) (.lf 27410825 35104224)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p1 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15170847 19428720) (.lf 17653349 22531847)) (.spT (.lf 15170847 19394308) (.lf 17653349 22497435))) (.lf 27485542 35024087)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p2 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15156050 19351588) (.lf 17636131 22451689)) (.spT (.lf 15148660 19249847) (.lf 17627532 22417294))) (.lf 27472121 34955026)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p3 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15141271 19219716) (.lf 17618933 22385618)) (.spT (.lf 15133881 19178267) (.lf 17610334 22342624))) (.lf 27472121 34888955)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p4 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15126466 19147878) (.lf 17601706 22310684)) (.spT (.lf 15119077 19106429) (.lf 17593107 22267690))) (.lf 27472076 34822599)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p5 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15104297 19077875) (.lf 17575910 22236047)) (.spT (.lf 15104297 19043480) (.lf 17575910 22201652))) (.lf 27472076 34756561)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p6 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15094928 19014579) (.lf 17565007 22170791)) (.spT (.lf 15080230 18974894) (.lf 17547904 22128033))) (.lf 27546670 34775607)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p7 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15072892 18932974) (.lf 17539365 22084579)) (.spT (.lf 15004379 18907307) (.lf 17539365 22058912))) (.lf 27560127 34712664)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p8 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14989769 18881642) (.lf 17522287 22030178)) (.spT (.lf 14989769 18847419) (.lf 17522287 21995955))) (.lf 27560180 34658287)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p9 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15043510 18818678) (.lf 17505175 21964140)) (.spT (.lf 14975130 18775899) (.lf 17505175 21921361))) (.lf 27560180 34592248)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p10 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14960492 18749609) (.lf 17488064 21891996)) (.spT (.lf 14960492 18715386) (.lf 17488064 21857772))) (.lf 27560180 34537216)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p11 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14889836 18683893) (.lf 17485312 21825785)) (.spT (.lf 14882587 18651371) (.lf 17476799 21791734))) (.lf 27648231 34471177)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p12 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14936298 18624170) (.lf 17459782 21761474)) (.spT (.lf 14868095 18590102) (.lf 17459782 21727406))) (.lf 27661732 34430075)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p13 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14936298 18566050) (.lf 17459782 21703355)) (.spT (.lf 14860839 18465328) (.lf 17451261 21669270))) (.lf 27675232 34378138)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p14 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14853597 18440433) (.lf 17442756 21642814)) (.spT (.lf 14853597 18406365) (.lf 17442756 21608746))) (.lf 27661745 34319938)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_81_p15 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14846341 18383817) (.lf 17434235 21584634)) (.spT (.lf 14839085 18351297) (.lf 17425714 21550549))) (.lf 27675258 34267951)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_81 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15194676 19506619) (.lf 17681077 22614621)) (.spT (.lf 15179808 19466409) (.lf 17663777 22571370))) (.lf 27410825 35104224)) (.spT (.spC (.spT (.lf 15170847 19428720) (.lf 17653349 22531847)) (.spT (.lf 15170847 19394308) (.lf 17653349 22497435))) (.lf 27485542 35024087))) (.spC (.spT (.spC (.spT (.lf 15156050 19351588) (.lf 17636131 22451689)) (.spT (.lf 15148660 19249847) (.lf 17627532 22417294))) (.lf 27472121 34955026)) (.spT (.spC (.spT (.lf 15141271 19219716) (.lf 17618933 22385618)) (.spT (.lf 15133881 19178267) (.lf 17610334 22342624))) (.lf 27472121 34888955)))) (.spC (.spC (.spT (.spC (.spT (.lf 15126466 19147878) (.lf 17601706 22310684)) (.spT (.lf 15119077 19106429) (.lf 17593107 22267690))) (.lf 27472076 34822599)) (.spT (.spC (.spT (.lf 15104297 19077875) (.lf 17575910 22236047)) (.spT (.lf 15104297 19043480) (.lf 17575910 22201652))) (.lf 27472076 34756561))) (.spC (.spT (.spC (.spT (.lf 15094928 19014579) (.lf 17565007 22170791)) (.spT (.lf 15080230 18974894) (.lf 17547904 22128033))) (.lf 27546670 34775607)) (.spT (.spC (.spT (.lf 15072892 18932974) (.lf 17539365 22084579)) (.spT (.lf 15004379 18907307) (.lf 17539365 22058912))) (.lf 27560127 34712664))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14989769 18881642) (.lf 17522287 22030178)) (.spT (.lf 14989769 18847419) (.lf 17522287 21995955))) (.lf 27560180 34658287)) (.spT (.spC (.spT (.lf 15043510 18818678) (.lf 17505175 21964140)) (.spT (.lf 14975130 18775899) (.lf 17505175 21921361))) (.lf 27560180 34592248))) (.spC (.spT (.spC (.spT (.lf 14960492 18749609) (.lf 17488064 21891996)) (.spT (.lf 14960492 18715386) (.lf 17488064 21857772))) (.lf 27560180 34537216)) (.spT (.spC (.spT (.lf 14889836 18683893) (.lf 17485312 21825785)) (.spT (.lf 14882587 18651371) (.lf 17476799 21791734))) (.lf 27648231 34471177)))) (.spC (.spC (.spT (.spC (.spT (.lf 14936298 18624170) (.lf 17459782 21761474)) (.spT (.lf 14868095 18590102) (.lf 17459782 21727406))) (.lf 27661732 34430075)) (.spT (.spC (.spT (.lf 14936298 18566050) (.lf 17459782 21703355)) (.spT (.lf 14860839 18465328) (.lf 17451261 21669270))) (.lf 27675232 34378138))) (.spC (.spT (.spC (.spT (.lf 14853597 18440433) (.lf 17442756 21642814)) (.spT (.lf 14853597 18406365) (.lf 17442756 21608746))) (.lf 27661745 34319938)) (.spT (.spC (.spT (.lf 14846341 18383817) (.lf 17434235 21584634)) (.spT (.lf 14839085 18351297) (.lf 17425714 21550549))) (.lf 27675258 34267951)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B10_sub_81_p0 c4_B10_sub_81_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B10_sub_81_p2 c4_B10_sub_81_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B10_sub_81_p4 c4_B10_sub_81_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B10_sub_81_p6 c4_B10_sub_81_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B10_sub_81_p8 c4_B10_sub_81_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B10_sub_81_p10 c4_B10_sub_81_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B10_sub_81_p12 c4_B10_sub_81_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B10_sub_81_p14 c4_B10_sub_81_p15))))

private theorem c4_B10_sub_82_p0 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14838979 18321744) (.lf 17425590 21520973)) (.spT (.lf 14824459 18299298) (.lf 17408539 21495397))) (.lf 27688600 34227455)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p1 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14831701 18265067) (.lf 17417044 21462728)) (.spT (.lf 14824438 18241045) (.lf 17408514 21437139))) (.lf 27702127 34175417)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p2 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14817171 18215571) (.lf 17399981 21410099)) (.spT (.lf 14817171 18181454) (.lf 17399981 21375981))) (.lf 27702120 34131315)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p3 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14809876 18158866) (.lf 17391414 21351821)) (.spT (.lf 14809876 18124732) (.lf 17391414 21317687))) (.lf 27715653 34079251)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p4 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14796981 18097645) (.lf 17376272 21287820)) (.spT (.lf 14796981 18080742) (.lf 17376272 21270917))) (.lf 27729179 34038193)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p5 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14789806 18051917) (.lf 17367845 21240544)) (.spT (.lf 14721962 18018094) (.lf 17367845 21206722))) (.lf 27919424 33997143)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p6 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14729161 17969073) (.lf 17376338 21193198)) (.spT (.lf 14714819 17972278) (.lf 17359418 21159359))) (.lf 27933077 33956034)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p7 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14722004 17917439) (.lf 17367895 21139997)) (.spT (.lf 14722004 17900511) (.lf 17367895 21123070))) (.lf 27946716 33925993)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p8 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14714833 17871602) (.lf 17359435 21092591)) (.spT (.lf 14714833 17837730) (.lf 17359435 21058719))) (.lf 27960355 33884827)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p9 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14707656 17817325) (.lf 17350967 21036742)) (.spT (.lf 14707656 17791908) (.lf 17350967 21011326))) (.lf 27974008 33843696)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p10 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14673760 17772508) (.lf 17350959 20991924)) (.spT (.lf 14700464 17740175) (.lf 17342482 20958019))) (.lf 27987660 33902173)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p11 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14666577 17719647) (.lf 17342466 20937487)) (.spT (.lf 14666577 17702678) (.lf 17342466 20920518))) (.lf 28015019 33864166)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p12 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14656774 17664802) (.lf 17350909 20901153)) (.spT (.lf 14659360 17650941) (.lf 17333932 20867198))) (.lf 28028658 33834125)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p13 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14649561 17618310) (.lf 17342371 20853068)) (.spT (.lf 14642383 17594403) (.lf 17333874 20827577))) (.lf 28056043 33807173)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p14 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14632423 17548581) (.lf 17342131 20800231)) (.spT (.lf 14632423 17531744) (.lf 17342131 20783393))) (.lf 28083455 33780184)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_82_p15 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14625358 17513636) (.lf 17333757 20763716)) (.spT (.lf 14605683 17493633) (.lf 17350602 20746870))) (.lf 28275004 33838926)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_82 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14838979 18321744) (.lf 17425590 21520973)) (.spT (.lf 14824459 18299298) (.lf 17408539 21495397))) (.lf 27688600 34227455)) (.spT (.spC (.spT (.lf 14831701 18265067) (.lf 17417044 21462728)) (.spT (.lf 14824438 18241045) (.lf 17408514 21437139))) (.lf 27702127 34175417))) (.spC (.spT (.spC (.spT (.lf 14817171 18215571) (.lf 17399981 21410099)) (.spT (.lf 14817171 18181454) (.lf 17399981 21375981))) (.lf 27702120 34131315)) (.spT (.spC (.spT (.lf 14809876 18158866) (.lf 17391414 21351821)) (.spT (.lf 14809876 18124732) (.lf 17391414 21317687))) (.lf 27715653 34079251)))) (.spC (.spC (.spT (.spC (.spT (.lf 14796981 18097645) (.lf 17376272 21287820)) (.spT (.lf 14796981 18080742) (.lf 17376272 21270917))) (.lf 27729179 34038193)) (.spT (.spC (.spT (.lf 14789806 18051917) (.lf 17367845 21240544)) (.spT (.lf 14721962 18018094) (.lf 17367845 21206722))) (.lf 27919424 33997143))) (.spC (.spT (.spC (.spT (.lf 14729161 17969073) (.lf 17376338 21193198)) (.spT (.lf 14714819 17972278) (.lf 17359418 21159359))) (.lf 27933077 33956034)) (.spT (.spC (.spT (.lf 14722004 17917439) (.lf 17367895 21139997)) (.spT (.lf 14722004 17900511) (.lf 17367895 21123070))) (.lf 27946716 33925993))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14714833 17871602) (.lf 17359435 21092591)) (.spT (.lf 14714833 17837730) (.lf 17359435 21058719))) (.lf 27960355 33884827)) (.spT (.spC (.spT (.lf 14707656 17817325) (.lf 17350967 21036742)) (.spT (.lf 14707656 17791908) (.lf 17350967 21011326))) (.lf 27974008 33843696))) (.spC (.spT (.spC (.spT (.lf 14673760 17772508) (.lf 17350959 20991924)) (.spT (.lf 14700464 17740175) (.lf 17342482 20958019))) (.lf 27987660 33902173)) (.spT (.spC (.spT (.lf 14666577 17719647) (.lf 17342466 20937487)) (.spT (.lf 14666577 17702678) (.lf 17342466 20920518))) (.lf 28015019 33864166)))) (.spC (.spC (.spT (.spC (.spT (.lf 14656774 17664802) (.lf 17350909 20901153)) (.spT (.lf 14659360 17650941) (.lf 17333932 20867198))) (.lf 28028658 33834125)) (.spT (.spC (.spT (.lf 14649561 17618310) (.lf 17342371 20853068)) (.spT (.lf 14642383 17594403) (.lf 17333874 20827577))) (.lf 28056043 33807173))) (.spC (.spT (.spC (.spT (.lf 14632423 17548581) (.lf 17342131 20800231)) (.spT (.lf 14632423 17531744) (.lf 17342131 20783393))) (.lf 28083455 33780184)) (.spT (.spC (.spT (.lf 14625358 17513636) (.lf 17333757 20763716)) (.spT (.lf 14605683 17493633) (.lf 17350602 20746870))) (.lf 28275004 33838926)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B10_sub_82_p0 c4_B10_sub_82_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B10_sub_82_p2 c4_B10_sub_82_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B10_sub_82_p4 c4_B10_sub_82_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B10_sub_82_p6 c4_B10_sub_82_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B10_sub_82_p8 c4_B10_sub_82_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B10_sub_82_p10 c4_B10_sub_82_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B10_sub_82_p12 c4_B10_sub_82_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B10_sub_82_p14 c4_B10_sub_82_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1232432564 1735926448) (.lf 1348302292 1914997846)) (.lf 1791579758 2592227308)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15194676 19506619) (.lf 17681077 22614621)) (.spT (.lf 15179808 19466409) (.lf 17663777 22571370))) (.lf 27410825 35104224)) (.spT (.spC (.spT (.lf 15170847 19428720) (.lf 17653349 22531847)) (.spT (.lf 15170847 19394308) (.lf 17653349 22497435))) (.lf 27485542 35024087))) (.spC (.spT (.spC (.spT (.lf 15156050 19351588) (.lf 17636131 22451689)) (.spT (.lf 15148660 19249847) (.lf 17627532 22417294))) (.lf 27472121 34955026)) (.spT (.spC (.spT (.lf 15141271 19219716) (.lf 17618933 22385618)) (.spT (.lf 15133881 19178267) (.lf 17610334 22342624))) (.lf 27472121 34888955)))) (.spC (.spC (.spT (.spC (.spT (.lf 15126466 19147878) (.lf 17601706 22310684)) (.spT (.lf 15119077 19106429) (.lf 17593107 22267690))) (.lf 27472076 34822599)) (.spT (.spC (.spT (.lf 15104297 19077875) (.lf 17575910 22236047)) (.spT (.lf 15104297 19043480) (.lf 17575910 22201652))) (.lf 27472076 34756561))) (.spC (.spT (.spC (.spT (.lf 15094928 19014579) (.lf 17565007 22170791)) (.spT (.lf 15080230 18974894) (.lf 17547904 22128033))) (.lf 27546670 34775607)) (.spT (.spC (.spT (.lf 15072892 18932974) (.lf 17539365 22084579)) (.spT (.lf 15004379 18907307) (.lf 17539365 22058912))) (.lf 27560127 34712664))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14989769 18881642) (.lf 17522287 22030178)) (.spT (.lf 14989769 18847419) (.lf 17522287 21995955))) (.lf 27560180 34658287)) (.spT (.spC (.spT (.lf 15043510 18818678) (.lf 17505175 21964140)) (.spT (.lf 14975130 18775899) (.lf 17505175 21921361))) (.lf 27560180 34592248))) (.spC (.spT (.spC (.spT (.lf 14960492 18749609) (.lf 17488064 21891996)) (.spT (.lf 14960492 18715386) (.lf 17488064 21857772))) (.lf 27560180 34537216)) (.spT (.spC (.spT (.lf 14889836 18683893) (.lf 17485312 21825785)) (.spT (.lf 14882587 18651371) (.lf 17476799 21791734))) (.lf 27648231 34471177)))) (.spC (.spC (.spT (.spC (.spT (.lf 14936298 18624170) (.lf 17459782 21761474)) (.spT (.lf 14868095 18590102) (.lf 17459782 21727406))) (.lf 27661732 34430075)) (.spT (.spC (.spT (.lf 14936298 18566050) (.lf 17459782 21703355)) (.spT (.lf 14860839 18465328) (.lf 17451261 21669270))) (.lf 27675232 34378138))) (.spC (.spT (.spC (.spT (.lf 14853597 18440433) (.lf 17442756 21642814)) (.spT (.lf 14853597 18406365) (.lf 17442756 21608746))) (.lf 27661745 34319938)) (.spT (.spC (.spT (.lf 14846341 18383817) (.lf 17434235 21584634)) (.spT (.lf 14839085 18351297) (.lf 17425714 21550549))) (.lf 27675258 34267951)))))) = true) ∧
    (evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14838979 18321744) (.lf 17425590 21520973)) (.spT (.lf 14824459 18299298) (.lf 17408539 21495397))) (.lf 27688600 34227455)) (.spT (.spC (.spT (.lf 14831701 18265067) (.lf 17417044 21462728)) (.spT (.lf 14824438 18241045) (.lf 17408514 21437139))) (.lf 27702127 34175417))) (.spC (.spT (.spC (.spT (.lf 14817171 18215571) (.lf 17399981 21410099)) (.spT (.lf 14817171 18181454) (.lf 17399981 21375981))) (.lf 27702120 34131315)) (.spT (.spC (.spT (.lf 14809876 18158866) (.lf 17391414 21351821)) (.spT (.lf 14809876 18124732) (.lf 17391414 21317687))) (.lf 27715653 34079251)))) (.spC (.spC (.spT (.spC (.spT (.lf 14796981 18097645) (.lf 17376272 21287820)) (.spT (.lf 14796981 18080742) (.lf 17376272 21270917))) (.lf 27729179 34038193)) (.spT (.spC (.spT (.lf 14789806 18051917) (.lf 17367845 21240544)) (.spT (.lf 14721962 18018094) (.lf 17367845 21206722))) (.lf 27919424 33997143))) (.spC (.spT (.spC (.spT (.lf 14729161 17969073) (.lf 17376338 21193198)) (.spT (.lf 14714819 17972278) (.lf 17359418 21159359))) (.lf 27933077 33956034)) (.spT (.spC (.spT (.lf 14722004 17917439) (.lf 17367895 21139997)) (.spT (.lf 14722004 17900511) (.lf 17367895 21123070))) (.lf 27946716 33925993))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14714833 17871602) (.lf 17359435 21092591)) (.spT (.lf 14714833 17837730) (.lf 17359435 21058719))) (.lf 27960355 33884827)) (.spT (.spC (.spT (.lf 14707656 17817325) (.lf 17350967 21036742)) (.spT (.lf 14707656 17791908) (.lf 17350967 21011326))) (.lf 27974008 33843696))) (.spC (.spT (.spC (.spT (.lf 14673760 17772508) (.lf 17350959 20991924)) (.spT (.lf 14700464 17740175) (.lf 17342482 20958019))) (.lf 27987660 33902173)) (.spT (.spC (.spT (.lf 14666577 17719647) (.lf 17342466 20937487)) (.spT (.lf 14666577 17702678) (.lf 17342466 20920518))) (.lf 28015019 33864166)))) (.spC (.spC (.spT (.spC (.spT (.lf 14656774 17664802) (.lf 17350909 20901153)) (.spT (.lf 14659360 17650941) (.lf 17333932 20867198))) (.lf 28028658 33834125)) (.spT (.spC (.spT (.lf 14649561 17618310) (.lf 17342371 20853068)) (.spT (.lf 14642383 17594403) (.lf 17333874 20827577))) (.lf 28056043 33807173))) (.spC (.spT (.spC (.spT (.lf 14632423 17548581) (.lf 17342131 20800231)) (.spT (.lf 14632423 17531744) (.lf 17342131 20783393))) (.lf 28083455 33780184)) (.spT (.spC (.spT (.lf 14625358 17513636) (.lf 17333757 20763716)) (.spT (.lf 14605683 17493633) (.lf 17350602 20746870))) (.lf 28275004 33838926)))))) = true) :=
  ⟨c4_B10_sub_79, c4_B10_bot_s1_3, c4_B10_sub_81, c4_B10_sub_82⟩
