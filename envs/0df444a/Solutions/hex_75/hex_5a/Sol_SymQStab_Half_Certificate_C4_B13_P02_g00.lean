-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:15.985709+00:00
-- url     : https://prove2.me/submissions/7082deef-5a9b-4adc-9f78-7176bd151269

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

private theorem c4_B13_sub_60_p0 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11740806 17103767) (.lf 13850904 20187757)) (.spT (.lf 11729340 17072963) (.lf 13837378 20153941))) (.lf 18090977 26365952)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p1 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11717891 17045183) (.lf 13823872 20123154)) (.spT (.lf 11712164 17012904) (.lf 13817115 20089371))) (.lf 18073319 26295318)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p2 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11679480 16965494) (.lf 13810378 20067435)) (.spT (.lf 11668063 16934777) (.lf 13796878 20033685))) (.lf 18055678 26233574)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p3 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11656674 16902400) (.lf 13783412 19998283)) (.spT (.lf 11645268 16878455) (.lf 13769925 19971310))) (.lf 18038054 26171891)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p4 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11615712 16847461) (.lf 13766769 19939606)) (.spT (.lf 11604396 16823650) (.lf 13753358 19912784))) (.lf 18029280 26110349)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p5 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11598721 16796413) (.lf 13746633 19884036)) (.spT (.lf 11587417 16765927) (.lf 13733234 19850540))) (.lf 18011682 26048755)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p6 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11576103 16715494) (.lf 13719826 19823892)) (.spT (.lf 11570457 16710331) (.lf 13713134 19790429))) (.lf 22281753 32181449)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p7 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11564807 16660038) (.lf 13706438 19765403)) (.spT (.lf 11559163 16634796) (.lf 13699749 19738645))) (.lf 22270873 32116925)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p8 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11544812 16610443) (.lf 13682740 19710439)) (.spT (.lf 11533593 16600262) (.lf 13669443 19670547))) (.lf 22319428 32050032)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p9 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11527964 16552070) (.lf 13662772 19647541)) (.spT (.lf 11516750 16528500) (.lf 13649481 19620960))) (.lf 22308535 31994403)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p10 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11490047 16499721) (.lf 13649429 19592170)) (.spT (.lf 11478870 16476174) (.lf 13636152 19565614))) (.lf 22286749 31926974)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p11 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11473265 16454686) (.lf 13629493 19542618)) (.spT (.lf 11462093 16424515) (.lf 13616222 19509440))) (.lf 22275867 31871400)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p12 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11435494 16397993) (.lf 13616216 19482917)) (.spT (.lf 11424359 16374480) (.lf 13602957 19456401))) (.lf 22254166 31812946)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p13 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11418780 16353029) (.lf 13596315 19433444)) (.spT (.lf 11460710 16329528) (.lf 13583064 19406941))) (.lf 22243300 31757453)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p14 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11455111 16308066) (.lf 13576428 19383976)) (.spT (.lf 11443935 16277954) (.lf 13563183 19350863))) (.lf 22232434 31701964)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_60_p15 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11385395 16249928) (.lf 13556563 19321337)) (.spT (.lf 11432765 16231569) (.lf 13549944 19301478))) (.lf 22221583 31646552)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_60 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11740806 17103767) (.lf 13850904 20187757)) (.spT (.lf 11729340 17072963) (.lf 13837378 20153941))) (.lf 18090977 26365952)) (.spT (.spC (.spT (.lf 11717891 17045183) (.lf 13823872 20123154)) (.spT (.lf 11712164 17012904) (.lf 13817115 20089371))) (.lf 18073319 26295318))) (.spC (.spT (.spC (.spT (.lf 11679480 16965494) (.lf 13810378 20067435)) (.spT (.lf 11668063 16934777) (.lf 13796878 20033685))) (.lf 18055678 26233574)) (.spT (.spC (.spT (.lf 11656674 16902400) (.lf 13783412 19998283)) (.spT (.lf 11645268 16878455) (.lf 13769925 19971310))) (.lf 18038054 26171891)))) (.spC (.spC (.spT (.spC (.spT (.lf 11615712 16847461) (.lf 13766769 19939606)) (.spT (.lf 11604396 16823650) (.lf 13753358 19912784))) (.lf 18029280 26110349)) (.spT (.spC (.spT (.lf 11598721 16796413) (.lf 13746633 19884036)) (.spT (.lf 11587417 16765927) (.lf 13733234 19850540))) (.lf 18011682 26048755))) (.spC (.spT (.spC (.spT (.lf 11576103 16715494) (.lf 13719826 19823892)) (.spT (.lf 11570457 16710331) (.lf 13713134 19790429))) (.lf 22281753 32181449)) (.spT (.spC (.spT (.lf 11564807 16660038) (.lf 13706438 19765403)) (.spT (.lf 11559163 16634796) (.lf 13699749 19738645))) (.lf 22270873 32116925))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11544812 16610443) (.lf 13682740 19710439)) (.spT (.lf 11533593 16600262) (.lf 13669443 19670547))) (.lf 22319428 32050032)) (.spT (.spC (.spT (.lf 11527964 16552070) (.lf 13662772 19647541)) (.spT (.lf 11516750 16528500) (.lf 13649481 19620960))) (.lf 22308535 31994403))) (.spC (.spT (.spC (.spT (.lf 11490047 16499721) (.lf 13649429 19592170)) (.spT (.lf 11478870 16476174) (.lf 13636152 19565614))) (.lf 22286749 31926974)) (.spT (.spC (.spT (.lf 11473265 16454686) (.lf 13629493 19542618)) (.spT (.lf 11462093 16424515) (.lf 13616222 19509440))) (.lf 22275867 31871400)))) (.spC (.spC (.spT (.spC (.spT (.lf 11435494 16397993) (.lf 13616216 19482917)) (.spT (.lf 11424359 16374480) (.lf 13602957 19456401))) (.lf 22254166 31812946)) (.spT (.spC (.spT (.lf 11418780 16353029) (.lf 13596315 19433444)) (.spT (.lf 11460710 16329528) (.lf 13583064 19406941))) (.lf 22243300 31757453))) (.spC (.spT (.spC (.spT (.lf 11455111 16308066) (.lf 13576428 19383976)) (.spT (.lf 11443935 16277954) (.lf 13563183 19350863))) (.lf 22232434 31701964)) (.spT (.spC (.spT (.lf 11385395 16249928) (.lf 13556563 19321337)) (.spT (.lf 11432765 16231569) (.lf 13549944 19301478))) (.lf 22221583 31646552)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B13_sub_60_p0 c4_B13_sub_60_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B13_sub_60_p2 c4_B13_sub_60_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B13_sub_60_p4 c4_B13_sub_60_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B13_sub_60_p6 c4_B13_sub_60_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B13_sub_60_p8 c4_B13_sub_60_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B13_sub_60_p10 c4_B13_sub_60_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B13_sub_60_p12 c4_B13_sub_60_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B13_sub_60_p14 c4_B13_sub_60_p15))))

private theorem c4_B13_sub_61_p0 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35548905 56067849) (.lf 35548905 56067849)) (.spC (.lf 35444859 55478258) (.lf 35444859 55478258))) (.spC (.spC (.lf 35341286 54908554) (.lf 35341286 54908554)) (.spC (.lf 35237949 54391869) (.lf 35237949 54391869)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_61_p1 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35169827 53896820) (.lf 35169827 53896820)) (.spC (.lf 35101136 53450328) (.lf 35101136 53450328))) (.spC (.spC (.lf 35101136 53038985) (.lf 35101136 53038985)) (.spC (.lf 35032713 52628445) (.lf 35032713 52628445)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_61_p2 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35033113 52290329) (.lf 35033113 52290329)) (.spC (.lf 35033113 51931102) (.lf 35033113 51931102))) (.spC (.spC (.lf 35016007 51606088) (.lf 35016007 51606088)) (.spC (.lf 35033113 51298180) (.lf 35033113 51298180)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_61_p3 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 35050136 51025102) (.spC (.lf 35067250 50956644) (.lf 35067250 50956644))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_61_p4 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35067225 50836819) (.spT (.lf 30850902 44632393) (.lf 35101470 50802574))) (.spC (.spT (.lf 30850931 44563796) (.lf 35101504 50733982)) (.spT (.lf 30850931 44512378) (.lf 35101504 50682564)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_61_p5 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30866010 44440855) (.lf 35118660 50614057)) (.spT (.lf 30866010 44389411) (.lf 35118660 50562613))) (.spC (.spT (.lf 30881089 44317763) (.lf 35135816 50493980)) (.spT (.lf 30896167 44263278) (.lf 35152972 50442512)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_61_p6 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30896094 44194802) (.lf 35152889 50374021)) (.spT (.lf 30911187 44140265) (.lf 35170062 50322503))) (.spC (.spT (.lf 30926295 44085616) (.lf 35187251 50270875)) (.spT (.lf 30803878 44031052) (.lf 35204433 50219331)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_61 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35548905 56067849) (.lf 35548905 56067849)) (.spC (.lf 35444859 55478258) (.lf 35444859 55478258))) (.spC (.spC (.lf 35341286 54908554) (.lf 35341286 54908554)) (.spC (.lf 35237949 54391869) (.lf 35237949 54391869)))) (.spC (.spC (.spC (.lf 35169827 53896820) (.lf 35169827 53896820)) (.spC (.lf 35101136 53450328) (.lf 35101136 53450328))) (.spC (.spC (.lf 35101136 53038985) (.lf 35101136 53038985)) (.spC (.lf 35032713 52628445) (.lf 35032713 52628445))))) (.spC (.spC (.spC (.spC (.lf 35033113 52290329) (.lf 35033113 52290329)) (.spC (.lf 35033113 51931102) (.lf 35033113 51931102))) (.spC (.spC (.lf 35016007 51606088) (.lf 35016007 51606088)) (.spC (.lf 35033113 51298180) (.lf 35033113 51298180)))) (.spC (.spC (.spC (.lf 35050136 51025102) (.spC (.lf 35067250 50956644) (.lf 35067250 50956644))) (.spC (.spC (.lf 35067225 50836819) (.spT (.lf 30850902 44632393) (.lf 35101470 50802574))) (.spC (.spT (.lf 30850931 44563796) (.lf 35101504 50733982)) (.spT (.lf 30850931 44512378) (.lf 35101504 50682564))))) (.spC (.spC (.spC (.spT (.lf 30866010 44440855) (.lf 35118660 50614057)) (.spT (.lf 30866010 44389411) (.lf 35118660 50562613))) (.spC (.spT (.lf 30881089 44317763) (.lf 35135816 50493980)) (.spT (.lf 30896167 44263278) (.lf 35152972 50442512)))) (.spC (.spC (.spT (.lf 30896094 44194802) (.lf 35152889 50374021)) (.spT (.lf 30911187 44140265) (.lf 35170062 50322503))) (.spC (.spT (.lf 30926295 44085616) (.lf 35187251 50270875)) (.spT (.lf 30803878 44031052) (.lf 35204433 50219331)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B13_sub_61_p0 c4_B13_sub_61_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B13_sub_61_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B13_sub_61_p3 c4_B13_sub_61_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B13_sub_61_p5 c4_B13_sub_61_p6))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11740806 17103767) (.lf 13850904 20187757)) (.spT (.lf 11729340 17072963) (.lf 13837378 20153941))) (.lf 18090977 26365952)) (.spT (.spC (.spT (.lf 11717891 17045183) (.lf 13823872 20123154)) (.spT (.lf 11712164 17012904) (.lf 13817115 20089371))) (.lf 18073319 26295318))) (.spC (.spT (.spC (.spT (.lf 11679480 16965494) (.lf 13810378 20067435)) (.spT (.lf 11668063 16934777) (.lf 13796878 20033685))) (.lf 18055678 26233574)) (.spT (.spC (.spT (.lf 11656674 16902400) (.lf 13783412 19998283)) (.spT (.lf 11645268 16878455) (.lf 13769925 19971310))) (.lf 18038054 26171891)))) (.spC (.spC (.spT (.spC (.spT (.lf 11615712 16847461) (.lf 13766769 19939606)) (.spT (.lf 11604396 16823650) (.lf 13753358 19912784))) (.lf 18029280 26110349)) (.spT (.spC (.spT (.lf 11598721 16796413) (.lf 13746633 19884036)) (.spT (.lf 11587417 16765927) (.lf 13733234 19850540))) (.lf 18011682 26048755))) (.spC (.spT (.spC (.spT (.lf 11576103 16715494) (.lf 13719826 19823892)) (.spT (.lf 11570457 16710331) (.lf 13713134 19790429))) (.lf 22281753 32181449)) (.spT (.spC (.spT (.lf 11564807 16660038) (.lf 13706438 19765403)) (.spT (.lf 11559163 16634796) (.lf 13699749 19738645))) (.lf 22270873 32116925))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11544812 16610443) (.lf 13682740 19710439)) (.spT (.lf 11533593 16600262) (.lf 13669443 19670547))) (.lf 22319428 32050032)) (.spT (.spC (.spT (.lf 11527964 16552070) (.lf 13662772 19647541)) (.spT (.lf 11516750 16528500) (.lf 13649481 19620960))) (.lf 22308535 31994403))) (.spC (.spT (.spC (.spT (.lf 11490047 16499721) (.lf 13649429 19592170)) (.spT (.lf 11478870 16476174) (.lf 13636152 19565614))) (.lf 22286749 31926974)) (.spT (.spC (.spT (.lf 11473265 16454686) (.lf 13629493 19542618)) (.spT (.lf 11462093 16424515) (.lf 13616222 19509440))) (.lf 22275867 31871400)))) (.spC (.spC (.spT (.spC (.spT (.lf 11435494 16397993) (.lf 13616216 19482917)) (.spT (.lf 11424359 16374480) (.lf 13602957 19456401))) (.lf 22254166 31812946)) (.spT (.spC (.spT (.lf 11418780 16353029) (.lf 13596315 19433444)) (.spT (.lf 11460710 16329528) (.lf 13583064 19406941))) (.lf 22243300 31757453))) (.spC (.spT (.spC (.spT (.lf 11455111 16308066) (.lf 13576428 19383976)) (.spT (.lf 11443935 16277954) (.lf 13563183 19350863))) (.lf 22232434 31701964)) (.spT (.spC (.spT (.lf 11385395 16249928) (.lf 13556563 19321337)) (.spT (.lf 11432765 16231569) (.lf 13549944 19301478))) (.lf 22221583 31646552)))))) = true) ∧
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35548905 56067849) (.lf 35548905 56067849)) (.spC (.lf 35444859 55478258) (.lf 35444859 55478258))) (.spC (.spC (.lf 35341286 54908554) (.lf 35341286 54908554)) (.spC (.lf 35237949 54391869) (.lf 35237949 54391869)))) (.spC (.spC (.spC (.lf 35169827 53896820) (.lf 35169827 53896820)) (.spC (.lf 35101136 53450328) (.lf 35101136 53450328))) (.spC (.spC (.lf 35101136 53038985) (.lf 35101136 53038985)) (.spC (.lf 35032713 52628445) (.lf 35032713 52628445))))) (.spC (.spC (.spC (.spC (.lf 35033113 52290329) (.lf 35033113 52290329)) (.spC (.lf 35033113 51931102) (.lf 35033113 51931102))) (.spC (.spC (.lf 35016007 51606088) (.lf 35016007 51606088)) (.spC (.lf 35033113 51298180) (.lf 35033113 51298180)))) (.spC (.spC (.spC (.lf 35050136 51025102) (.spC (.lf 35067250 50956644) (.lf 35067250 50956644))) (.spC (.spC (.lf 35067225 50836819) (.spT (.lf 30850902 44632393) (.lf 35101470 50802574))) (.spC (.spT (.lf 30850931 44563796) (.lf 35101504 50733982)) (.spT (.lf 30850931 44512378) (.lf 35101504 50682564))))) (.spC (.spC (.spC (.spT (.lf 30866010 44440855) (.lf 35118660 50614057)) (.spT (.lf 30866010 44389411) (.lf 35118660 50562613))) (.spC (.spT (.lf 30881089 44317763) (.lf 35135816 50493980)) (.spT (.lf 30896167 44263278) (.lf 35152972 50442512)))) (.spC (.spC (.spT (.lf 30896094 44194802) (.lf 35152889 50374021)) (.spT (.lf 30911187 44140265) (.lf 35170062 50322503))) (.spC (.spT (.lf 30926295 44085616) (.lf 35187251 50270875)) (.spT (.lf 30803878 44031052) (.lf 35204433 50219331)))))))) = true) :=
  ⟨c4_B13_sub_60, c4_B13_sub_61⟩
