-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P10_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:18:13.267918+00:00
-- url     : https://prove2.me/submissions/b8eb95c8-b4cb-4d56-8988-ff59336de5e8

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_186_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15143534 15143534) (.lf 16379081 16511938)) (.spT (.lf 15139038 15139038) (.lf 16379081 16511938))) (.lf 21761922 21761922)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_186_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15134569 15134569) (.lf 16371083 16503950)) (.spT (.lf 15130126 15130126) (.lf 16371083 16495956))) (.lf 21749075 21749075)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_186_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27058433 27058433) (.lf 29543678 29789950)) (.spT (.lf 27042460 27042460) (.lf 29529253 29775524))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_186_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15125710 15125710) (.lf 16363097 16496042)) (.spT (.lf 15121320 15121320) (.lf 16363097 16488053))) (.lf 21736380 21736380)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_186_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15116957 15116957) (.lf 16355107 16485500)) (.spT (.lf 15112620 15112620) (.lf 16355107 16477518))) (.lf 21723838 21723838)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_186_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27026676 27026676) (.lf 29514848 29761050)) (.spT (.lf 27011080 27011080) (.lf 29500444 29732241))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_186_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15108309 15108309) (.lf 16347125 16469608)) (.spT (.lf 15104025 15104025) (.lf 16347125 16469608))) (.lf 21711447 21711447)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_186_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15099766 15099766) (.lf 16339143 16461639)) (.spT (.lf 15095534 15095534) (.lf 16339143 16461639))) (.lf 21699207 21699207)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_186_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26995674 26995674) (.lf 29486039 29720374)) (.spT (.lf 26980455 26980455) (.lf 29471649 29705984))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_186_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15091329 15091329) (.lf 16331169 16451148)) (.spT (.lf 15087149 15087149) (.lf 16331169 16451148))) (.lf 21687117 21687117)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_186_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15082995 15082995) (.lf 16323195 16444466)) (.spT (.lf 15078867 15078867) (.lf 16315228 16436500))) (.lf 21675177 21675177)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_186_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26965422 26965422) (.lf 29457258 29691547)) (.spT (.lf 26950576 26950576) (.lf 29442882 29662794))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_186 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15143534 15143534) (.lf 16379081 16511938)) (.spT (.lf 15139038 15139038) (.lf 16379081 16511938))) (.lf 21761922 21761922)) (.spT (.spC (.spT (.lf 15134569 15134569) (.lf 16371083 16503950)) (.spT (.lf 15130126 15130126) (.lf 16371083 16495956))) (.lf 21749075 21749075))) (.spC (.spT (.lf 27058433 27058433) (.lf 29543678 29789950)) (.spT (.lf 27042460 27042460) (.lf 29529253 29775524)))) (.spT (.spC (.spT (.spC (.spT (.lf 15125710 15125710) (.lf 16363097 16496042)) (.spT (.lf 15121320 15121320) (.lf 16363097 16488053))) (.lf 21736380 21736380)) (.spT (.spC (.spT (.lf 15116957 15116957) (.lf 16355107 16485500)) (.spT (.lf 15112620 15112620) (.lf 16355107 16477518))) (.lf 21723838 21723838))) (.spC (.spT (.lf 27026676 27026676) (.lf 29514848 29761050)) (.spT (.lf 27011080 27011080) (.lf 29500444 29732241))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15108309 15108309) (.lf 16347125 16469608)) (.spT (.lf 15104025 15104025) (.lf 16347125 16469608))) (.lf 21711447 21711447)) (.spT (.spC (.spT (.lf 15099766 15099766) (.lf 16339143 16461639)) (.spT (.lf 15095534 15095534) (.lf 16339143 16461639))) (.lf 21699207 21699207))) (.spC (.spT (.lf 26995674 26995674) (.lf 29486039 29720374)) (.spT (.lf 26980455 26980455) (.lf 29471649 29705984)))) (.spT (.spC (.spT (.spC (.spT (.lf 15091329 15091329) (.lf 16331169 16451148)) (.spT (.lf 15087149 15087149) (.lf 16331169 16451148))) (.lf 21687117 21687117)) (.spT (.spC (.spT (.lf 15082995 15082995) (.lf 16323195 16444466)) (.spT (.lf 15078867 15078867) (.lf 16315228 16436500))) (.lf 21675177 21675177))) (.spC (.spT (.lf 26965422 26965422) (.lf 29457258 29691547)) (.spT (.lf 26950576 26950576) (.lf 29442882 29662794)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩) (by decide +kernel) c4_B0d_sub_186_p0 c4_B0d_sub_186_p1) c4_B0d_sub_186_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩) (by decide +kernel) c4_B0d_sub_186_p3 c4_B0d_sub_186_p4) c4_B0d_sub_186_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩) (by decide +kernel) c4_B0d_sub_186_p6 c4_B0d_sub_186_p7) c4_B0d_sub_186_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩) (by decide +kernel) c4_B0d_sub_186_p9 c4_B0d_sub_186_p10) c4_B0d_sub_186_p11)))

private theorem c4_B0d_sub_187_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240549198395873358016042500096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15074765 15074765) (.lf 16315197 16433959)) (.spT (.lf 15070690 15070690) (.lf 16307235 16425996))) (.lf 21663386 21663386)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_187_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240549198395873358016042500096, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15066639 15066639) (.lf 16309784 16426011)) (.spT (.lf 15062615 15062615) (.lf 16301817 16418043))) (.lf 21651744 21651744)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_187_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26935916 26935916) (.lf 29428449 29650882)) (.spT (.lf 26921440 26921440) (.lf 29414087 29636520))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_187_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240703940900784030550404890624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15058616 15058616) (.lf 16301825 16418098)) (.spT (.lf 15054644 15054644) (.lf 16293861 16410134))) (.lf 21640250 21640250)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_187_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240703940900784030550404890624, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15050696 15050696) (.lf 16291314 16410139)) (.spT (.lf 15046775 15046775) (.lf 16283363 16402189))) (.lf 21628904 21628904)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_187_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26907149 26907149) (.lf 29399724 29622112)) (.spT (.lf 26893041 26893041) (.lf 29385376 29593415))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_187_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240858683405694703084767281152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15042879 15042879) (.lf 16283363 16394288)) (.spT (.lf 15039008 15039008) (.lf 16283363 16394288))) (.lf 21617704 21617704)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_187_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240858683405694703084767281152, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15035163 15035163) (.lf 16275412 16386350)) (.spT (.lf 15031343 15031343) (.lf 16275412 16386350))) (.lf 21606652 21606652)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_187_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26879116 26879116) (.lf 29371028 29579035)) (.spT (.lf 26865373 26865373) (.lf 29356693 29564700))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_187_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241013425910605375619129671680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15027549 15027549) (.lf 16267469 16375899)) (.spT (.lf 15023780 15023780) (.lf 16267469 16375899))) (.lf 21595745 21595745)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_187_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241013425910605375619129671680, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15020037 15020037) (.lf 16259530 16366682)) (.spT (.lf 15016318 15016318) (.lf 16259530 16366682))) (.lf 21584984 21584984)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_187_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26851812 26851812) (.lf 29342359 29552880)) (.spT (.lf 26838432 26838432) (.lf 29328039 29538559))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_187 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15074765 15074765) (.lf 16315197 16433959)) (.spT (.lf 15070690 15070690) (.lf 16307235 16425996))) (.lf 21663386 21663386)) (.spT (.spC (.spT (.lf 15066639 15066639) (.lf 16309784 16426011)) (.spT (.lf 15062615 15062615) (.lf 16301817 16418043))) (.lf 21651744 21651744))) (.spC (.spT (.lf 26935916 26935916) (.lf 29428449 29650882)) (.spT (.lf 26921440 26921440) (.lf 29414087 29636520)))) (.spT (.spC (.spT (.spC (.spT (.lf 15058616 15058616) (.lf 16301825 16418098)) (.spT (.lf 15054644 15054644) (.lf 16293861 16410134))) (.lf 21640250 21640250)) (.spT (.spC (.spT (.lf 15050696 15050696) (.lf 16291314 16410139)) (.spT (.lf 15046775 15046775) (.lf 16283363 16402189))) (.lf 21628904 21628904))) (.spC (.spT (.lf 26907149 26907149) (.lf 29399724 29622112)) (.spT (.lf 26893041 26893041) (.lf 29385376 29593415))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15042879 15042879) (.lf 16283363 16394288)) (.spT (.lf 15039008 15039008) (.lf 16283363 16394288))) (.lf 21617704 21617704)) (.spT (.spC (.spT (.lf 15035163 15035163) (.lf 16275412 16386350)) (.spT (.lf 15031343 15031343) (.lf 16275412 16386350))) (.lf 21606652 21606652))) (.spC (.spT (.lf 26879116 26879116) (.lf 29371028 29579035)) (.spT (.lf 26865373 26865373) (.lf 29356693 29564700)))) (.spT (.spC (.spT (.spC (.spT (.lf 15027549 15027549) (.lf 16267469 16375899)) (.spT (.lf 15023780 15023780) (.lf 16267469 16375899))) (.lf 21595745 21595745)) (.spT (.spC (.spT (.lf 15020037 15020037) (.lf 16259530 16366682)) (.spT (.lf 15016318 15016318) (.lf 16259530 16366682))) (.lf 21584984 21584984))) (.spC (.spT (.lf 26851812 26851812) (.lf 29342359 29552880)) (.spT (.lf 26838432 26838432) (.lf 29328039 29538559)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240549198395873358016042500096, 0, true⟩) (by decide +kernel) c4_B0d_sub_187_p0 c4_B0d_sub_187_p1) c4_B0d_sub_187_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240703940900784030550404890624, 0, true⟩) (by decide +kernel) c4_B0d_sub_187_p3 c4_B0d_sub_187_p4) c4_B0d_sub_187_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240858683405694703084767281152, 0, true⟩) (by decide +kernel) c4_B0d_sub_187_p6 c4_B0d_sub_187_p7) c4_B0d_sub_187_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241013425910605375619129671680, 0, true⟩) (by decide +kernel) c4_B0d_sub_187_p9 c4_B0d_sub_187_p10) c4_B0d_sub_187_p11)))

private theorem c4_B0d_sub_188_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15012625 15012625) (.lf 16251737 16358940)) (.spT (.lf 15008957 15008957) (.lf 16251737 16358940))) (.lf 21574368 21574368)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_188_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15005315 15005315) (.lf 16243805 16351018)) (.spT (.lf 15001697 15001697) (.lf 16243805 16351018))) (.lf 21563897 21563897)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_188_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26825232 26825232) (.lf 29313983 29510157)) (.spT (.lf 26812212 26812212) (.lf 29299676 29495851))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_188_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14998104 14998104) (.lf 16235878 16340570)) (.spT (.lf 14994537 14994537) (.lf 16235878 16340570))) (.lf 21553570 21553570)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_188_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14990994 14990994) (.lf 16227950 16332651)) (.spT (.lf 14987476 14987476) (.lf 16227950 16332651))) (.lf 21543387 21543387)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_188_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26799372 26799372) (.lf 29285377 29484083)) (.spT (.lf 26786710 26786710) (.lf 29271077 29469783))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_188_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14983984 14983984) (.lf 16220022 16324766)) (.spT (.lf 14980516 14980516) (.lf 16220022 16324766))) (.lf 21533346 21533346)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_188_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14977073 14977073) (.lf 16220018 16316855)) (.spT (.lf 14973654 14973654) (.lf 16212102 16316855))) (.lf 21523449 21523449)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_188_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26774226 26774226) (.lf 29256778 29455444)) (.spT (.lf 26761920 26761920) (.lf 29256778 29441158))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_188_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14970261 14970261) (.lf 16212102 16307706)) (.spT (.lf 14966892 14966892) (.lf 16204190 16307706))) (.lf 21513694 21513694)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_188_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14963548 14963548) (.lf 16204186 16299799)) (.spT (.lf 14960228 14960228) (.lf 16204186 16299799))) (.lf 21504081 21504081)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_188_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26749791 26749791) (.lf 29242492 29426841)) (.spT (.lf 26737838 26737838) (.lf 29228221 29412569))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_188 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15012625 15012625) (.lf 16251737 16358940)) (.spT (.lf 15008957 15008957) (.lf 16251737 16358940))) (.lf 21574368 21574368)) (.spT (.spC (.spT (.lf 15005315 15005315) (.lf 16243805 16351018)) (.spT (.lf 15001697 15001697) (.lf 16243805 16351018))) (.lf 21563897 21563897))) (.spC (.spT (.lf 26825232 26825232) (.lf 29313983 29510157)) (.spT (.lf 26812212 26812212) (.lf 29299676 29495851)))) (.spT (.spC (.spT (.spC (.spT (.lf 14998104 14998104) (.lf 16235878 16340570)) (.spT (.lf 14994537 14994537) (.lf 16235878 16340570))) (.lf 21553570 21553570)) (.spT (.spC (.spT (.lf 14990994 14990994) (.lf 16227950 16332651)) (.spT (.lf 14987476 14987476) (.lf 16227950 16332651))) (.lf 21543387 21543387))) (.spC (.spT (.lf 26799372 26799372) (.lf 29285377 29484083)) (.spT (.lf 26786710 26786710) (.lf 29271077 29469783))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14983984 14983984) (.lf 16220022 16324766)) (.spT (.lf 14980516 14980516) (.lf 16220022 16324766))) (.lf 21533346 21533346)) (.spT (.spC (.spT (.lf 14977073 14977073) (.lf 16220018 16316855)) (.spT (.lf 14973654 14973654) (.lf 16212102 16316855))) (.lf 21523449 21523449))) (.spC (.spT (.lf 26774226 26774226) (.lf 29256778 29455444)) (.spT (.lf 26761920 26761920) (.lf 29256778 29441158)))) (.spT (.spC (.spT (.spC (.spT (.lf 14970261 14970261) (.lf 16212102 16307706)) (.spT (.lf 14966892 14966892) (.lf 16204190 16307706))) (.lf 21513694 21513694)) (.spT (.spC (.spT (.lf 14963548 14963548) (.lf 16204186 16299799)) (.spT (.lf 14960228 14960228) (.lf 16204186 16299799))) (.lf 21504081 21504081))) (.spC (.spT (.lf 26749791 26749791) (.lf 29242492 29426841)) (.spT (.lf 26737838 26737838) (.lf 29228221 29412569)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩) (by decide +kernel) c4_B0d_sub_188_p0 c4_B0d_sub_188_p1) c4_B0d_sub_188_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩) (by decide +kernel) c4_B0d_sub_188_p3 c4_B0d_sub_188_p4) c4_B0d_sub_188_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩) (by decide +kernel) c4_B0d_sub_188_p6 c4_B0d_sub_188_p7) c4_B0d_sub_188_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩) (by decide +kernel) c4_B0d_sub_188_p9 c4_B0d_sub_188_p10) c4_B0d_sub_188_p11)))

private theorem c4_B0d_sub_189_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14956933 14956933) (.lf 16196309 16297295)) (.spT (.lf 14953662 14953662) (.lf 16196309 16289386))) (.lf 21494610 21494610)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_189_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14950417 14950417) (.lf 16188401 16289392)) (.spT (.lf 14947195 14947195) (.lf 16188401 16281487))) (.lf 21485279 21485279)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_189_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26726061 26726061) (.lf 29214005 29400867)) (.spT (.lf 26714460 26714460) (.lf 29199740 29386603))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_189_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14943998 14943998) (.lf 16188401 16281524)) (.spT (.lf 14940825 14940825) (.lf 16180500 16273623))) (.lf 21476089 21476089)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_189_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14937677 14937677) (.lf 16183030 16273637)) (.spT (.lf 14934553 14934553) (.lf 16175124 16265732))) (.lf 21467040 21467040)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_189_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26703034 26703034) (.lf 29199740 29372306)) (.spT (.lf 26691781 26691781) (.lf 29185489 29358055))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_189_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14931454 14931454) (.lf 16175128 16265762)) (.spT (.lf 14928379 14928379) (.lf 16167226 16257860))) (.lf 21458130 21458130)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_189_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14925328 14925328) (.lf 16164702 16256589)) (.spT (.lf 14922301 14922301) (.lf 16164702 16256589))) (.lf 21449360 21449360)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_189_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26680703 26680703) (.lf 29171232 29343754)) (.spT (.lf 26669798 26669798) (.lf 29156995 29329518))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_189_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14919298 14919298) (.lf 16156810 16246179)) (.spT (.lf 14916320 14916320) (.lf 16156810 16246179))) (.lf 21440728 21440728)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_189_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14913365 14913365) (.lf 16156806 16246180)) (.spT (.lf 14910435 14910435) (.lf 16148920 16238295))) (.lf 21432236 21432236)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_189_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26659066 26659066) (.lf 29156988 29317795)) (.spT (.lf 26648507 26648507) (.lf 29142758 29303565))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_189 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14956933 14956933) (.lf 16196309 16297295)) (.spT (.lf 14953662 14953662) (.lf 16196309 16289386))) (.lf 21494610 21494610)) (.spT (.spC (.spT (.lf 14950417 14950417) (.lf 16188401 16289392)) (.spT (.lf 14947195 14947195) (.lf 16188401 16281487))) (.lf 21485279 21485279))) (.spC (.spT (.lf 26726061 26726061) (.lf 29214005 29400867)) (.spT (.lf 26714460 26714460) (.lf 29199740 29386603)))) (.spT (.spC (.spT (.spC (.spT (.lf 14943998 14943998) (.lf 16188401 16281524)) (.spT (.lf 14940825 14940825) (.lf 16180500 16273623))) (.lf 21476089 21476089)) (.spT (.spC (.spT (.lf 14937677 14937677) (.lf 16183030 16273637)) (.spT (.lf 14934553 14934553) (.lf 16175124 16265732))) (.lf 21467040 21467040))) (.spC (.spT (.lf 26703034 26703034) (.lf 29199740 29372306)) (.spT (.lf 26691781 26691781) (.lf 29185489 29358055))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14931454 14931454) (.lf 16175128 16265762)) (.spT (.lf 14928379 14928379) (.lf 16167226 16257860))) (.lf 21458130 21458130)) (.spT (.spC (.spT (.lf 14925328 14925328) (.lf 16164702 16256589)) (.spT (.lf 14922301 14922301) (.lf 16164702 16256589))) (.lf 21449360 21449360))) (.spC (.spT (.lf 26680703 26680703) (.lf 29171232 29343754)) (.spT (.lf 26669798 26669798) (.lf 29156995 29329518)))) (.spT (.spC (.spT (.spC (.spT (.lf 14919298 14919298) (.lf 16156810 16246179)) (.spT (.lf 14916320 14916320) (.lf 16156810 16246179))) (.lf 21440728 21440728)) (.spT (.spC (.spT (.lf 14913365 14913365) (.lf 16156806 16246180)) (.spT (.lf 14910435 14910435) (.lf 16148920 16238295))) (.lf 21432236 21432236))) (.spC (.spT (.lf 26659066 26659066) (.lf 29156988 29317795)) (.spT (.lf 26648507 26648507) (.lf 29142758 29303565)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩) (by decide +kernel) c4_B0d_sub_189_p0 c4_B0d_sub_189_p1) c4_B0d_sub_189_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩) (by decide +kernel) c4_B0d_sub_189_p3 c4_B0d_sub_189_p4) c4_B0d_sub_189_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩) (by decide +kernel) c4_B0d_sub_189_p6 c4_B0d_sub_189_p7) c4_B0d_sub_189_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩) (by decide +kernel) c4_B0d_sub_189_p9 c4_B0d_sub_189_p10) c4_B0d_sub_189_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15143534 15143534) (.lf 16379081 16511938)) (.spT (.lf 15139038 15139038) (.lf 16379081 16511938))) (.lf 21761922 21761922)) (.spT (.spC (.spT (.lf 15134569 15134569) (.lf 16371083 16503950)) (.spT (.lf 15130126 15130126) (.lf 16371083 16495956))) (.lf 21749075 21749075))) (.spC (.spT (.lf 27058433 27058433) (.lf 29543678 29789950)) (.spT (.lf 27042460 27042460) (.lf 29529253 29775524)))) (.spT (.spC (.spT (.spC (.spT (.lf 15125710 15125710) (.lf 16363097 16496042)) (.spT (.lf 15121320 15121320) (.lf 16363097 16488053))) (.lf 21736380 21736380)) (.spT (.spC (.spT (.lf 15116957 15116957) (.lf 16355107 16485500)) (.spT (.lf 15112620 15112620) (.lf 16355107 16477518))) (.lf 21723838 21723838))) (.spC (.spT (.lf 27026676 27026676) (.lf 29514848 29761050)) (.spT (.lf 27011080 27011080) (.lf 29500444 29732241))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15108309 15108309) (.lf 16347125 16469608)) (.spT (.lf 15104025 15104025) (.lf 16347125 16469608))) (.lf 21711447 21711447)) (.spT (.spC (.spT (.lf 15099766 15099766) (.lf 16339143 16461639)) (.spT (.lf 15095534 15095534) (.lf 16339143 16461639))) (.lf 21699207 21699207))) (.spC (.spT (.lf 26995674 26995674) (.lf 29486039 29720374)) (.spT (.lf 26980455 26980455) (.lf 29471649 29705984)))) (.spT (.spC (.spT (.spC (.spT (.lf 15091329 15091329) (.lf 16331169 16451148)) (.spT (.lf 15087149 15087149) (.lf 16331169 16451148))) (.lf 21687117 21687117)) (.spT (.spC (.spT (.lf 15082995 15082995) (.lf 16323195 16444466)) (.spT (.lf 15078867 15078867) (.lf 16315228 16436500))) (.lf 21675177 21675177))) (.spC (.spT (.lf 26965422 26965422) (.lf 29457258 29691547)) (.spT (.lf 26950576 26950576) (.lf 29442882 29662794)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15074765 15074765) (.lf 16315197 16433959)) (.spT (.lf 15070690 15070690) (.lf 16307235 16425996))) (.lf 21663386 21663386)) (.spT (.spC (.spT (.lf 15066639 15066639) (.lf 16309784 16426011)) (.spT (.lf 15062615 15062615) (.lf 16301817 16418043))) (.lf 21651744 21651744))) (.spC (.spT (.lf 26935916 26935916) (.lf 29428449 29650882)) (.spT (.lf 26921440 26921440) (.lf 29414087 29636520)))) (.spT (.spC (.spT (.spC (.spT (.lf 15058616 15058616) (.lf 16301825 16418098)) (.spT (.lf 15054644 15054644) (.lf 16293861 16410134))) (.lf 21640250 21640250)) (.spT (.spC (.spT (.lf 15050696 15050696) (.lf 16291314 16410139)) (.spT (.lf 15046775 15046775) (.lf 16283363 16402189))) (.lf 21628904 21628904))) (.spC (.spT (.lf 26907149 26907149) (.lf 29399724 29622112)) (.spT (.lf 26893041 26893041) (.lf 29385376 29593415))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15042879 15042879) (.lf 16283363 16394288)) (.spT (.lf 15039008 15039008) (.lf 16283363 16394288))) (.lf 21617704 21617704)) (.spT (.spC (.spT (.lf 15035163 15035163) (.lf 16275412 16386350)) (.spT (.lf 15031343 15031343) (.lf 16275412 16386350))) (.lf 21606652 21606652))) (.spC (.spT (.lf 26879116 26879116) (.lf 29371028 29579035)) (.spT (.lf 26865373 26865373) (.lf 29356693 29564700)))) (.spT (.spC (.spT (.spC (.spT (.lf 15027549 15027549) (.lf 16267469 16375899)) (.spT (.lf 15023780 15023780) (.lf 16267469 16375899))) (.lf 21595745 21595745)) (.spT (.spC (.spT (.lf 15020037 15020037) (.lf 16259530 16366682)) (.spT (.lf 15016318 15016318) (.lf 16259530 16366682))) (.lf 21584984 21584984))) (.spC (.spT (.lf 26851812 26851812) (.lf 29342359 29552880)) (.spT (.lf 26838432 26838432) (.lf 29328039 29538559)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15012625 15012625) (.lf 16251737 16358940)) (.spT (.lf 15008957 15008957) (.lf 16251737 16358940))) (.lf 21574368 21574368)) (.spT (.spC (.spT (.lf 15005315 15005315) (.lf 16243805 16351018)) (.spT (.lf 15001697 15001697) (.lf 16243805 16351018))) (.lf 21563897 21563897))) (.spC (.spT (.lf 26825232 26825232) (.lf 29313983 29510157)) (.spT (.lf 26812212 26812212) (.lf 29299676 29495851)))) (.spT (.spC (.spT (.spC (.spT (.lf 14998104 14998104) (.lf 16235878 16340570)) (.spT (.lf 14994537 14994537) (.lf 16235878 16340570))) (.lf 21553570 21553570)) (.spT (.spC (.spT (.lf 14990994 14990994) (.lf 16227950 16332651)) (.spT (.lf 14987476 14987476) (.lf 16227950 16332651))) (.lf 21543387 21543387))) (.spC (.spT (.lf 26799372 26799372) (.lf 29285377 29484083)) (.spT (.lf 26786710 26786710) (.lf 29271077 29469783))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14983984 14983984) (.lf 16220022 16324766)) (.spT (.lf 14980516 14980516) (.lf 16220022 16324766))) (.lf 21533346 21533346)) (.spT (.spC (.spT (.lf 14977073 14977073) (.lf 16220018 16316855)) (.spT (.lf 14973654 14973654) (.lf 16212102 16316855))) (.lf 21523449 21523449))) (.spC (.spT (.lf 26774226 26774226) (.lf 29256778 29455444)) (.spT (.lf 26761920 26761920) (.lf 29256778 29441158)))) (.spT (.spC (.spT (.spC (.spT (.lf 14970261 14970261) (.lf 16212102 16307706)) (.spT (.lf 14966892 14966892) (.lf 16204190 16307706))) (.lf 21513694 21513694)) (.spT (.spC (.spT (.lf 14963548 14963548) (.lf 16204186 16299799)) (.spT (.lf 14960228 14960228) (.lf 16204186 16299799))) (.lf 21504081 21504081))) (.spC (.spT (.lf 26749791 26749791) (.lf 29242492 29426841)) (.spT (.lf 26737838 26737838) (.lf 29228221 29412569)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14956933 14956933) (.lf 16196309 16297295)) (.spT (.lf 14953662 14953662) (.lf 16196309 16289386))) (.lf 21494610 21494610)) (.spT (.spC (.spT (.lf 14950417 14950417) (.lf 16188401 16289392)) (.spT (.lf 14947195 14947195) (.lf 16188401 16281487))) (.lf 21485279 21485279))) (.spC (.spT (.lf 26726061 26726061) (.lf 29214005 29400867)) (.spT (.lf 26714460 26714460) (.lf 29199740 29386603)))) (.spT (.spC (.spT (.spC (.spT (.lf 14943998 14943998) (.lf 16188401 16281524)) (.spT (.lf 14940825 14940825) (.lf 16180500 16273623))) (.lf 21476089 21476089)) (.spT (.spC (.spT (.lf 14937677 14937677) (.lf 16183030 16273637)) (.spT (.lf 14934553 14934553) (.lf 16175124 16265732))) (.lf 21467040 21467040))) (.spC (.spT (.lf 26703034 26703034) (.lf 29199740 29372306)) (.spT (.lf 26691781 26691781) (.lf 29185489 29358055))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14931454 14931454) (.lf 16175128 16265762)) (.spT (.lf 14928379 14928379) (.lf 16167226 16257860))) (.lf 21458130 21458130)) (.spT (.spC (.spT (.lf 14925328 14925328) (.lf 16164702 16256589)) (.spT (.lf 14922301 14922301) (.lf 16164702 16256589))) (.lf 21449360 21449360))) (.spC (.spT (.lf 26680703 26680703) (.lf 29171232 29343754)) (.spT (.lf 26669798 26669798) (.lf 29156995 29329518)))) (.spT (.spC (.spT (.spC (.spT (.lf 14919298 14919298) (.lf 16156810 16246179)) (.spT (.lf 14916320 14916320) (.lf 16156810 16246179))) (.lf 21440728 21440728)) (.spT (.spC (.spT (.lf 14913365 14913365) (.lf 16156806 16246180)) (.spT (.lf 14910435 14910435) (.lf 16148920 16238295))) (.lf 21432236 21432236))) (.spC (.spT (.lf 26659066 26659066) (.lf 29156988 29317795)) (.spT (.lf 26648507 26648507) (.lf 29142758 29303565)))))) = true) :=
  ⟨c4_B0d_sub_186, c4_B0d_sub_187, c4_B0d_sub_188, c4_B0d_sub_189⟩
