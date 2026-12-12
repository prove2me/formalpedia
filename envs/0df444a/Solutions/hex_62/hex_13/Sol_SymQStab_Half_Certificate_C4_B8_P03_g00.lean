-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:28:40.850547+00:00
-- url     : https://prove2.me/submissions/76969ed8-270d-4505-97db-2a50d3f997c9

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_81_p0 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15986762 19769957) (.lf 18518603 22952842)) (.spT (.lf 15971211 19737025) (.lf 18500588 22916813))) (.lf 28684379 35647092)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p1 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15955660 19706975) (.lf 18482574 22883667)) (.spT (.lf 15919561 19652932) (.lf 18482574 22829625))) (.lf 28684379 35577917)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p2 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15875710 19624485) (.lf 18473554 22799627)) (.spT (.lf 15888529 19593116) (.lf 18446546 22763617))) (.lf 28762567 35597875)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p3 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15873020 19566179) (.lf 18428540 22733585)) (.spT (.lf 15837027 19494193) (.lf 18428540 22697592))) (.lf 28748523 35525583)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p4 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15821569 19457842) (.lf 18410553 22658114)) (.spT (.lf 15806103 19424977) (.lf 18392556 22622121))) (.lf 28748537 35468115)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p5 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15798389 19396561) (.lf 18383580 22592145)) (.spT (.lf 15798389 19360586) (.lf 18383580 22556169))) (.lf 28734506 35395894)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p6 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15790675 19325686) (.lf 18374603 22519708)) (.spT (.lf 15775224 19292853) (.lf 18356624 22483750))) (.lf 28720476 35335185)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p7 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15731637 19251717) (.lf 18347604 22441047)) (.spT (.lf 15695802 19197894) (.lf 18347604 22423059))) (.lf 28734506 35280772)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p8 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15683509 19145523) (.lf 18333234 22368162)) (.spT (.lf 15683509 19127724) (.lf 18333234 22350363))) (.lf 28904554 35219944)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p9 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15668282 19091091) (.lf 18315435 22310601)) (.spT (.lf 15653055 19067521) (.lf 18297635 22283902))) (.lf 28904554 35162383)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p10 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15645408 19041360) (.lf 18288697 22256170)) (.spT (.lf 15637799 19007343) (.lf 18279801 22220589))) (.lf 28890433 35101674)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p11 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15637829 18982226) (.lf 18279836 22195479)) (.spT (.lf 15622602 18949757) (.lf 18262037 22159880))) (.lf 28904554 35047261)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p12 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15614970 18914882) (.lf 18253116 22123437)) (.spT (.lf 15543669 18888196) (.lf 18253116 22096752))) (.lf 28890433 34986732)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p13 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15536101 18864168) (.lf 18244229 22071161)) (.spT (.lf 15528519 18830117) (.lf 18235325 22035545))) (.lf 28918647 34947017)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p14 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15592148 18806558) (.lf 18226438 22010424)) (.spT (.lf 15513373 18772524) (.lf 18217539 21974825))) (.lf 28904554 34897804)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_81_p15 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15505787 18680460) (.lf 18208630 21952323)) (.spT (.lf 15505787 18653748) (.lf 18208630 21925611))) (.lf 28918674 34854903)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_81 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15986762 19769957) (.lf 18518603 22952842)) (.spT (.lf 15971211 19737025) (.lf 18500588 22916813))) (.lf 28684379 35647092)) (.spT (.spC (.spT (.lf 15955660 19706975) (.lf 18482574 22883667)) (.spT (.lf 15919561 19652932) (.lf 18482574 22829625))) (.lf 28684379 35577917))) (.spC (.spT (.spC (.spT (.lf 15875710 19624485) (.lf 18473554 22799627)) (.spT (.lf 15888529 19593116) (.lf 18446546 22763617))) (.lf 28762567 35597875)) (.spT (.spC (.spT (.lf 15873020 19566179) (.lf 18428540 22733585)) (.spT (.lf 15837027 19494193) (.lf 18428540 22697592))) (.lf 28748523 35525583)))) (.spC (.spC (.spT (.spC (.spT (.lf 15821569 19457842) (.lf 18410553 22658114)) (.spT (.lf 15806103 19424977) (.lf 18392556 22622121))) (.lf 28748537 35468115)) (.spT (.spC (.spT (.lf 15798389 19396561) (.lf 18383580 22592145)) (.spT (.lf 15798389 19360586) (.lf 18383580 22556169))) (.lf 28734506 35395894))) (.spC (.spT (.spC (.spT (.lf 15790675 19325686) (.lf 18374603 22519708)) (.spT (.lf 15775224 19292853) (.lf 18356624 22483750))) (.lf 28720476 35335185)) (.spT (.spC (.spT (.lf 15731637 19251717) (.lf 18347604 22441047)) (.spT (.lf 15695802 19197894) (.lf 18347604 22423059))) (.lf 28734506 35280772))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15683509 19145523) (.lf 18333234 22368162)) (.spT (.lf 15683509 19127724) (.lf 18333234 22350363))) (.lf 28904554 35219944)) (.spT (.spC (.spT (.lf 15668282 19091091) (.lf 18315435 22310601)) (.spT (.lf 15653055 19067521) (.lf 18297635 22283902))) (.lf 28904554 35162383))) (.spC (.spT (.spC (.spT (.lf 15645408 19041360) (.lf 18288697 22256170)) (.spT (.lf 15637799 19007343) (.lf 18279801 22220589))) (.lf 28890433 35101674)) (.spT (.spC (.spT (.lf 15637829 18982226) (.lf 18279836 22195479)) (.spT (.lf 15622602 18949757) (.lf 18262037 22159880))) (.lf 28904554 35047261)))) (.spC (.spC (.spT (.spC (.spT (.lf 15614970 18914882) (.lf 18253116 22123437)) (.spT (.lf 15543669 18888196) (.lf 18253116 22096752))) (.lf 28890433 34986732)) (.spT (.spC (.spT (.lf 15536101 18864168) (.lf 18244229 22071161)) (.spT (.lf 15528519 18830117) (.lf 18235325 22035545))) (.lf 28918647 34947017))) (.spC (.spT (.spC (.spT (.lf 15592148 18806558) (.lf 18226438 22010424)) (.spT (.lf 15513373 18772524) (.lf 18217539 21974825))) (.lf 28904554 34897804)) (.spT (.spC (.spT (.lf 15505787 18680460) (.lf 18208630 21952323)) (.spT (.lf 15505787 18653748) (.lf 18208630 21925611))) (.lf 28918674 34854903)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B8_sub_81_p0 c4_B8_sub_81_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B8_sub_81_p2 c4_B8_sub_81_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B8_sub_81_p4 c4_B8_sub_81_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B8_sub_81_p6 c4_B8_sub_81_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B8_sub_81_p8 c4_B8_sub_81_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B8_sub_81_p10 c4_B8_sub_81_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B8_sub_81_p12 c4_B8_sub_81_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B8_sub_81_p14 c4_B8_sub_81_p15))))

private theorem c4_B8_sub_82_p0 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15498179 18624846) (.lf 18199696 21895104)) (.spT (.lf 15490596 18599734) (.lf 18190792 21868392))) (.lf 28918626 34797663)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p1 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15491745 18571431) (.lf 18192141 21840331)) (.spT (.lf 15456214 18553803) (.lf 18192141 21822703))) (.lf 29102821 34751614)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p2 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15469276 18520813) (.lf 18165755 21784972)) (.spT (.lf 15469276 18485539) (.lf 18165755 21749698))) (.lf 29117038 34720199)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p3 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15476829 18469981) (.lf 18174625 21735734)) (.spT (.lf 15461803 18437861) (.lf 18156980 21700443))) (.lf 29131256 34677277)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p4 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15390877 18409396) (.lf 18156980 21671978)) (.spT (.lf 15383399 18393336) (.lf 18148157 21654333))) (.lf 29131256 34631166)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p5 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15383428 18361704) (.lf 18148192 21622707)) (.spT (.lf 15368464 18347223) (.lf 18130538 21605054))) (.lf 29145480 34772689)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p6 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15361000 18311029) (.lf 18121732 21567278)) (.spT (.lf 15361000 18275704) (.lf 18121732 21531953))) (.lf 29159718 34556790)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p7 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15361000 18264890) (.lf 18121732 21521139)) (.spT (.lf 15361000 18229565) (.lf 18121732 21485814))) (.lf 29159718 34602929)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p8 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15353496 18224845) (.lf 18112880 21479503)) (.spT (.lf 15353496 18198338) (.lf 18112880 21452996))) (.lf 29173908 34571626)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p9 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15346010 18170921) (.lf 18104048 21423992)) (.spT (.lf 15346010 18153241) (.lf 18104048 21406312))) (.lf 29188160 34540190)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p10 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15338517 18125765) (.lf 18095209 21377248)) (.spT (.lf 15338517 18099233) (.lf 18095209 21350715))) (.lf 29202426 34508701)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p11 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15264228 18014819) (.lf 18090937 21336202)) (.spT (.lf 15264228 17988396) (.lf 18090937 21309779))) (.lf 29323461 34480440)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p12 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15256807 17969786) (.lf 18082142 21289554)) (.spT (.lf 15327441 17952162) (.lf 18082142 21271930))) (.lf 29337772 34449019)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p13 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15264257 17930242) (.lf 18090971 21251631)) (.spT (.lf 15249380 17898214) (.lf 18073339 21216366))) (.lf 29352097 34417522)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p14 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15252624 17890079) (.lf 18077184 21208937)) (.spT (.lf 15252624 17872528) (.lf 18077184 21191386))) (.lf 29459060 34478686)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_82_p15 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15252696 17842890) (.lf 18077269 21161764)) (.spT (.lf 15252696 17825323) (.lf 18077269 21144196))) (.lf 29487829 34462040)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_82 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15498179 18624846) (.lf 18199696 21895104)) (.spT (.lf 15490596 18599734) (.lf 18190792 21868392))) (.lf 28918626 34797663)) (.spT (.spC (.spT (.lf 15491745 18571431) (.lf 18192141 21840331)) (.spT (.lf 15456214 18553803) (.lf 18192141 21822703))) (.lf 29102821 34751614))) (.spC (.spT (.spC (.spT (.lf 15469276 18520813) (.lf 18165755 21784972)) (.spT (.lf 15469276 18485539) (.lf 18165755 21749698))) (.lf 29117038 34720199)) (.spT (.spC (.spT (.lf 15476829 18469981) (.lf 18174625 21735734)) (.spT (.lf 15461803 18437861) (.lf 18156980 21700443))) (.lf 29131256 34677277)))) (.spC (.spC (.spT (.spC (.spT (.lf 15390877 18409396) (.lf 18156980 21671978)) (.spT (.lf 15383399 18393336) (.lf 18148157 21654333))) (.lf 29131256 34631166)) (.spT (.spC (.spT (.lf 15383428 18361704) (.lf 18148192 21622707)) (.spT (.lf 15368464 18347223) (.lf 18130538 21605054))) (.lf 29145480 34772689))) (.spC (.spT (.spC (.spT (.lf 15361000 18311029) (.lf 18121732 21567278)) (.spT (.lf 15361000 18275704) (.lf 18121732 21531953))) (.lf 29159718 34556790)) (.spT (.spC (.spT (.lf 15361000 18264890) (.lf 18121732 21521139)) (.spT (.lf 15361000 18229565) (.lf 18121732 21485814))) (.lf 29159718 34602929))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15353496 18224845) (.lf 18112880 21479503)) (.spT (.lf 15353496 18198338) (.lf 18112880 21452996))) (.lf 29173908 34571626)) (.spT (.spC (.spT (.lf 15346010 18170921) (.lf 18104048 21423992)) (.spT (.lf 15346010 18153241) (.lf 18104048 21406312))) (.lf 29188160 34540190))) (.spC (.spT (.spC (.spT (.lf 15338517 18125765) (.lf 18095209 21377248)) (.spT (.lf 15338517 18099233) (.lf 18095209 21350715))) (.lf 29202426 34508701)) (.spT (.spC (.spT (.lf 15264228 18014819) (.lf 18090937 21336202)) (.spT (.lf 15264228 17988396) (.lf 18090937 21309779))) (.lf 29323461 34480440)))) (.spC (.spC (.spT (.spC (.spT (.lf 15256807 17969786) (.lf 18082142 21289554)) (.spT (.lf 15327441 17952162) (.lf 18082142 21271930))) (.lf 29337772 34449019)) (.spT (.spC (.spT (.lf 15264257 17930242) (.lf 18090971 21251631)) (.spT (.lf 15249380 17898214) (.lf 18073339 21216366))) (.lf 29352097 34417522))) (.spC (.spT (.spC (.spT (.lf 15252624 17890079) (.lf 18077184 21208937)) (.spT (.lf 15252624 17872528) (.lf 18077184 21191386))) (.lf 29459060 34478686)) (.spT (.spC (.spT (.lf 15252696 17842890) (.lf 18077269 21161764)) (.spT (.lf 15252696 17825323) (.lf 18077269 21144196))) (.lf 29487829 34462040)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B8_sub_82_p0 c4_B8_sub_82_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B8_sub_82_p2 c4_B8_sub_82_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B8_sub_82_p4 c4_B8_sub_82_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B8_sub_82_p6 c4_B8_sub_82_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B8_sub_82_p8 c4_B8_sub_82_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B8_sub_82_p10 c4_B8_sub_82_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B8_sub_82_p12 c4_B8_sub_82_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B8_sub_82_p14 c4_B8_sub_82_p15))))

private theorem c4_B8_sub_83_p0 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39043205 48284943) (.lf 44031104 54648813)) (.spT (.lf 39100453 48232570) (.lf 44095666 54605772))) (.spC (.spT (.lf 38985247 48201700) (.lf 44160280 54584241)) (.spT (.lf 39023337 48152318) (.lf 44203426 54541094)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_83_p1 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39080398 48099861) (.lf 44268062 54497980)) (.spT (.lf 39137701 48068843) (.lf 44332971 54476343))) (.spC (.spT (.lf 39195050 48037807) (.lf 44397933 54454696)) (.spT (.lf 39233345 47988159) (.lf 44441312 54411318)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_83_p2 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39290606 47957094) (.lf 44506173 54389626)) (.spT (.lf 39348217 47925909) (.lf 44571432 54367874))) (.spC (.spT (.lf 39425172 47891515) (.lf 44658602 54346078)) (.spT (.lf 39482924 47860254) (.lf 44724020 54324272)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_83_p3 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39540846 47828762) (.lf 44789631 54302264)) (.spT (.lf 39598795 47819275) (.lf 44855273 54302264))) (.spC (.spT (.lf 39656877 47787842) (.lf 44921064 54280340)) (.spT (.lf 39558592 47775149) (.lf 45008887 54280340)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_83_p4 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39616061 47743043) (.lf 45074274 54257684)) (.spT (.lf 39693512 47730307) (.lf 45162396 54257684))) (.spC (.spT (.lf 39751666 47698681) (.lf 45228563 54235621)) (.spT (.lf 39829382 47685901) (.lf 45316986 54235621)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_83_p5 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39887699 47676311) (.lf 45383337 54235621)) (.spT (.lf 39965680 47663487) (.lf 45472063 54235621))) (.spC (.spT (.lf 40043815 47650639) (.lf 45560963 54235621)) (.spT (.lf 40102530 47640983) (.lf 45627768 54235621)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_83_p6 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40180711 47628105) (.lf 45716720 54235600)) (.spT (.lf 40259266 47615187) (.lf 45806098 54235600))) (.spC (.spT (.lf 40337974 47602244) (.lf 45895651 54235600)) (.spT (.lf 40416836 47611707) (.lf 45985378 54258032)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_83_p7 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40495700 47598673) (.lf 46075107 54257966)) (.spT (.lf 40574870 47585654) (.lf 46165185 54257966))) (.spC (.spT (.lf 40654195 47595173) (.lf 46255440 54280530)) (.spT (.lf 40733676 47672622) (.lf 46345871 54280530)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_83 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39043205 48284943) (.lf 44031104 54648813)) (.spT (.lf 39100453 48232570) (.lf 44095666 54605772))) (.spC (.spT (.lf 38985247 48201700) (.lf 44160280 54584241)) (.spT (.lf 39023337 48152318) (.lf 44203426 54541094)))) (.spC (.spC (.spT (.lf 39080398 48099861) (.lf 44268062 54497980)) (.spT (.lf 39137701 48068843) (.lf 44332971 54476343))) (.spC (.spT (.lf 39195050 48037807) (.lf 44397933 54454696)) (.spT (.lf 39233345 47988159) (.lf 44441312 54411318))))) (.spC (.spC (.spC (.spT (.lf 39290606 47957094) (.lf 44506173 54389626)) (.spT (.lf 39348217 47925909) (.lf 44571432 54367874))) (.spC (.spT (.lf 39425172 47891515) (.lf 44658602 54346078)) (.spT (.lf 39482924 47860254) (.lf 44724020 54324272)))) (.spC (.spC (.spT (.lf 39540846 47828762) (.lf 44789631 54302264)) (.spT (.lf 39598795 47819275) (.lf 44855273 54302264))) (.spC (.spT (.lf 39656877 47787842) (.lf 44921064 54280340)) (.spT (.lf 39558592 47775149) (.lf 45008887 54280340)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39616061 47743043) (.lf 45074274 54257684)) (.spT (.lf 39693512 47730307) (.lf 45162396 54257684))) (.spC (.spT (.lf 39751666 47698681) (.lf 45228563 54235621)) (.spT (.lf 39829382 47685901) (.lf 45316986 54235621)))) (.spC (.spC (.spT (.lf 39887699 47676311) (.lf 45383337 54235621)) (.spT (.lf 39965680 47663487) (.lf 45472063 54235621))) (.spC (.spT (.lf 40043815 47650639) (.lf 45560963 54235621)) (.spT (.lf 40102530 47640983) (.lf 45627768 54235621))))) (.spC (.spC (.spC (.spT (.lf 40180711 47628105) (.lf 45716720 54235600)) (.spT (.lf 40259266 47615187) (.lf 45806098 54235600))) (.spC (.spT (.lf 40337974 47602244) (.lf 45895651 54235600)) (.spT (.lf 40416836 47611707) (.lf 45985378 54258032)))) (.spC (.spC (.spT (.lf 40495700 47598673) (.lf 46075107 54257966)) (.spT (.lf 40574870 47585654) (.lf 46165185 54257966))) (.spC (.spT (.lf 40654195 47595173) (.lf 46255440 54280530)) (.spT (.lf 40733676 47672622) (.lf 46345871 54280530))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B8_sub_83_p0 c4_B8_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B8_sub_83_p2 c4_B8_sub_83_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B8_sub_83_p4 c4_B8_sub_83_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B8_sub_83_p6 c4_B8_sub_83_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15986762 19769957) (.lf 18518603 22952842)) (.spT (.lf 15971211 19737025) (.lf 18500588 22916813))) (.lf 28684379 35647092)) (.spT (.spC (.spT (.lf 15955660 19706975) (.lf 18482574 22883667)) (.spT (.lf 15919561 19652932) (.lf 18482574 22829625))) (.lf 28684379 35577917))) (.spC (.spT (.spC (.spT (.lf 15875710 19624485) (.lf 18473554 22799627)) (.spT (.lf 15888529 19593116) (.lf 18446546 22763617))) (.lf 28762567 35597875)) (.spT (.spC (.spT (.lf 15873020 19566179) (.lf 18428540 22733585)) (.spT (.lf 15837027 19494193) (.lf 18428540 22697592))) (.lf 28748523 35525583)))) (.spC (.spC (.spT (.spC (.spT (.lf 15821569 19457842) (.lf 18410553 22658114)) (.spT (.lf 15806103 19424977) (.lf 18392556 22622121))) (.lf 28748537 35468115)) (.spT (.spC (.spT (.lf 15798389 19396561) (.lf 18383580 22592145)) (.spT (.lf 15798389 19360586) (.lf 18383580 22556169))) (.lf 28734506 35395894))) (.spC (.spT (.spC (.spT (.lf 15790675 19325686) (.lf 18374603 22519708)) (.spT (.lf 15775224 19292853) (.lf 18356624 22483750))) (.lf 28720476 35335185)) (.spT (.spC (.spT (.lf 15731637 19251717) (.lf 18347604 22441047)) (.spT (.lf 15695802 19197894) (.lf 18347604 22423059))) (.lf 28734506 35280772))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15683509 19145523) (.lf 18333234 22368162)) (.spT (.lf 15683509 19127724) (.lf 18333234 22350363))) (.lf 28904554 35219944)) (.spT (.spC (.spT (.lf 15668282 19091091) (.lf 18315435 22310601)) (.spT (.lf 15653055 19067521) (.lf 18297635 22283902))) (.lf 28904554 35162383))) (.spC (.spT (.spC (.spT (.lf 15645408 19041360) (.lf 18288697 22256170)) (.spT (.lf 15637799 19007343) (.lf 18279801 22220589))) (.lf 28890433 35101674)) (.spT (.spC (.spT (.lf 15637829 18982226) (.lf 18279836 22195479)) (.spT (.lf 15622602 18949757) (.lf 18262037 22159880))) (.lf 28904554 35047261)))) (.spC (.spC (.spT (.spC (.spT (.lf 15614970 18914882) (.lf 18253116 22123437)) (.spT (.lf 15543669 18888196) (.lf 18253116 22096752))) (.lf 28890433 34986732)) (.spT (.spC (.spT (.lf 15536101 18864168) (.lf 18244229 22071161)) (.spT (.lf 15528519 18830117) (.lf 18235325 22035545))) (.lf 28918647 34947017))) (.spC (.spT (.spC (.spT (.lf 15592148 18806558) (.lf 18226438 22010424)) (.spT (.lf 15513373 18772524) (.lf 18217539 21974825))) (.lf 28904554 34897804)) (.spT (.spC (.spT (.lf 15505787 18680460) (.lf 18208630 21952323)) (.spT (.lf 15505787 18653748) (.lf 18208630 21925611))) (.lf 28918674 34854903)))))) = true) ∧
    (evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15498179 18624846) (.lf 18199696 21895104)) (.spT (.lf 15490596 18599734) (.lf 18190792 21868392))) (.lf 28918626 34797663)) (.spT (.spC (.spT (.lf 15491745 18571431) (.lf 18192141 21840331)) (.spT (.lf 15456214 18553803) (.lf 18192141 21822703))) (.lf 29102821 34751614))) (.spC (.spT (.spC (.spT (.lf 15469276 18520813) (.lf 18165755 21784972)) (.spT (.lf 15469276 18485539) (.lf 18165755 21749698))) (.lf 29117038 34720199)) (.spT (.spC (.spT (.lf 15476829 18469981) (.lf 18174625 21735734)) (.spT (.lf 15461803 18437861) (.lf 18156980 21700443))) (.lf 29131256 34677277)))) (.spC (.spC (.spT (.spC (.spT (.lf 15390877 18409396) (.lf 18156980 21671978)) (.spT (.lf 15383399 18393336) (.lf 18148157 21654333))) (.lf 29131256 34631166)) (.spT (.spC (.spT (.lf 15383428 18361704) (.lf 18148192 21622707)) (.spT (.lf 15368464 18347223) (.lf 18130538 21605054))) (.lf 29145480 34772689))) (.spC (.spT (.spC (.spT (.lf 15361000 18311029) (.lf 18121732 21567278)) (.spT (.lf 15361000 18275704) (.lf 18121732 21531953))) (.lf 29159718 34556790)) (.spT (.spC (.spT (.lf 15361000 18264890) (.lf 18121732 21521139)) (.spT (.lf 15361000 18229565) (.lf 18121732 21485814))) (.lf 29159718 34602929))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15353496 18224845) (.lf 18112880 21479503)) (.spT (.lf 15353496 18198338) (.lf 18112880 21452996))) (.lf 29173908 34571626)) (.spT (.spC (.spT (.lf 15346010 18170921) (.lf 18104048 21423992)) (.spT (.lf 15346010 18153241) (.lf 18104048 21406312))) (.lf 29188160 34540190))) (.spC (.spT (.spC (.spT (.lf 15338517 18125765) (.lf 18095209 21377248)) (.spT (.lf 15338517 18099233) (.lf 18095209 21350715))) (.lf 29202426 34508701)) (.spT (.spC (.spT (.lf 15264228 18014819) (.lf 18090937 21336202)) (.spT (.lf 15264228 17988396) (.lf 18090937 21309779))) (.lf 29323461 34480440)))) (.spC (.spC (.spT (.spC (.spT (.lf 15256807 17969786) (.lf 18082142 21289554)) (.spT (.lf 15327441 17952162) (.lf 18082142 21271930))) (.lf 29337772 34449019)) (.spT (.spC (.spT (.lf 15264257 17930242) (.lf 18090971 21251631)) (.spT (.lf 15249380 17898214) (.lf 18073339 21216366))) (.lf 29352097 34417522))) (.spC (.spT (.spC (.spT (.lf 15252624 17890079) (.lf 18077184 21208937)) (.spT (.lf 15252624 17872528) (.lf 18077184 21191386))) (.lf 29459060 34478686)) (.spT (.spC (.spT (.lf 15252696 17842890) (.lf 18077269 21161764)) (.spT (.lf 15252696 17825323) (.lf 18077269 21144196))) (.lf 29487829 34462040)))))) = true) ∧
    (evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39043205 48284943) (.lf 44031104 54648813)) (.spT (.lf 39100453 48232570) (.lf 44095666 54605772))) (.spC (.spT (.lf 38985247 48201700) (.lf 44160280 54584241)) (.spT (.lf 39023337 48152318) (.lf 44203426 54541094)))) (.spC (.spC (.spT (.lf 39080398 48099861) (.lf 44268062 54497980)) (.spT (.lf 39137701 48068843) (.lf 44332971 54476343))) (.spC (.spT (.lf 39195050 48037807) (.lf 44397933 54454696)) (.spT (.lf 39233345 47988159) (.lf 44441312 54411318))))) (.spC (.spC (.spC (.spT (.lf 39290606 47957094) (.lf 44506173 54389626)) (.spT (.lf 39348217 47925909) (.lf 44571432 54367874))) (.spC (.spT (.lf 39425172 47891515) (.lf 44658602 54346078)) (.spT (.lf 39482924 47860254) (.lf 44724020 54324272)))) (.spC (.spC (.spT (.lf 39540846 47828762) (.lf 44789631 54302264)) (.spT (.lf 39598795 47819275) (.lf 44855273 54302264))) (.spC (.spT (.lf 39656877 47787842) (.lf 44921064 54280340)) (.spT (.lf 39558592 47775149) (.lf 45008887 54280340)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39616061 47743043) (.lf 45074274 54257684)) (.spT (.lf 39693512 47730307) (.lf 45162396 54257684))) (.spC (.spT (.lf 39751666 47698681) (.lf 45228563 54235621)) (.spT (.lf 39829382 47685901) (.lf 45316986 54235621)))) (.spC (.spC (.spT (.lf 39887699 47676311) (.lf 45383337 54235621)) (.spT (.lf 39965680 47663487) (.lf 45472063 54235621))) (.spC (.spT (.lf 40043815 47650639) (.lf 45560963 54235621)) (.spT (.lf 40102530 47640983) (.lf 45627768 54235621))))) (.spC (.spC (.spC (.spT (.lf 40180711 47628105) (.lf 45716720 54235600)) (.spT (.lf 40259266 47615187) (.lf 45806098 54235600))) (.spC (.spT (.lf 40337974 47602244) (.lf 45895651 54235600)) (.spT (.lf 40416836 47611707) (.lf 45985378 54258032)))) (.spC (.spC (.spT (.lf 40495700 47598673) (.lf 46075107 54257966)) (.spT (.lf 40574870 47585654) (.lf 46165185 54257966))) (.spC (.spT (.lf 40654195 47595173) (.lf 46255440 54280530)) (.spT (.lf 40733676 47672622) (.lf 46345871 54280530))))))) = true) :=
  ⟨c4_B8_sub_81, c4_B8_sub_82, c4_B8_sub_83⟩
