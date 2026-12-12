-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P09_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:40:48.78862+00:00
-- url     : https://prove2.me/submissions/eabb3f60-10ec-44e3-b4a1-029752539b71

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_144_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12320187 12320187) (.lf 14810597 14810597)) (.spT (.lf 12310625 12310625) (.lf 14801403 14801403))) (.spC (.spT (.lf 17301006 17301006) (.lf 18473489 18613924)) (.spT (.lf 17292180 17292180) (.lf 18464469 18604904)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_144_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12301091 12301091) (.lf 14792238 14792238)) (.spT (.lf 12291585 12291585) (.lf 14783102 14783102))) (.spC (.spT (.lf 17283384 17283384) (.lf 18455395 18597042)) (.spT (.lf 17274619 17274619) (.lf 18455395 18588030)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_144_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23523071 23523071) (.lf 28504258 28504258)) (.spT (.lf 23507327 23507327) (.lf 28489990 28489990))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_144_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12282106 12282106) (.lf 14773996 14773996)) (.spT (.lf 12272655 12272655) (.lf 14764919 14764919))) (.spC (.spT (.lf 17265885 17265885) (.lf 18446446 18577916)) (.spT (.lf 17257182 17257182) (.lf 18437443 18568913)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_144_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12263231 12263231) (.lf 14755871 14755871)) (.spT (.lf 12253835 12253835) (.lf 14746851 14746851))) (.spC (.spT (.lf 17248510 17248510) (.lf 18425953 18566396)) (.spT (.lf 17239867 17239867) (.lf 18416952 18557394)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_144_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23491721 23491721) (.lf 28475873 28475873)) (.spT (.lf 23476253 23476253) (.lf 28461908 28461908))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_144_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12244466 12244466) (.lf 14737861 14737861)) (.spT (.lf 12235124 12235124) (.lf 14728899 14728899))) (.spC (.spT (.lf 17231255 17231255) (.lf 18412811 18544140)) (.spT (.lf 17222674 17222674) (.lf 18403820 18535149)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_144_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12225808 12225808) (.lf 14719965 14719965)) (.spT (.lf 12216520 12216520) (.lf 14711060 14711060))) (.spC (.spT (.lf 17214122 17214122) (.lf 18394856 18524939)) (.spT (.lf 17205600 17205600) (.lf 18385878 18515962)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_144_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23460923 23460923) (.lf 28448092 28448092)) (.spT (.lf 23445728 23445728) (.lf 28434424 28434424))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_144_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12207259 12207259) (.lf 14702183 14702183)) (.spT (.lf 12198024 12198024) (.lf 14693335 14693335))) (.spC (.spT (.lf 17197108 17197108) (.lf 18376888 18508248)) (.spT (.lf 17188646 17188646) (.lf 18367915 18499274)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_144_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12188815 12188815) (.lf 14684515 14684515)) (.spT (.lf 12179634 12179634) (.lf 14675722 14675722))) (.spC (.spT (.lf 17180214 17180214) (.lf 18358955 18490282)) (.spT (.lf 17171811 17171811) (.lf 18349995 18481322)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_144_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23430668 23430668) (.lf 28420904 28420904)) (.spT (.lf 23415743 23415743) (.lf 28407530 28407530))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_144 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12320187 12320187) (.lf 14810597 14810597)) (.spT (.lf 12310625 12310625) (.lf 14801403 14801403))) (.spC (.spT (.lf 17301006 17301006) (.lf 18473489 18613924)) (.spT (.lf 17292180 17292180) (.lf 18464469 18604904)))) (.spT (.spC (.spT (.lf 12301091 12301091) (.lf 14792238 14792238)) (.spT (.lf 12291585 12291585) (.lf 14783102 14783102))) (.spC (.spT (.lf 17283384 17283384) (.lf 18455395 18597042)) (.spT (.lf 17274619 17274619) (.lf 18455395 18588030))))) (.spC (.spT (.lf 23523071 23523071) (.lf 28504258 28504258)) (.spT (.lf 23507327 23507327) (.lf 28489990 28489990)))) (.spT (.spC (.spT (.spC (.spT (.lf 12282106 12282106) (.lf 14773996 14773996)) (.spT (.lf 12272655 12272655) (.lf 14764919 14764919))) (.spC (.spT (.lf 17265885 17265885) (.lf 18446446 18577916)) (.spT (.lf 17257182 17257182) (.lf 18437443 18568913)))) (.spT (.spC (.spT (.lf 12263231 12263231) (.lf 14755871 14755871)) (.spT (.lf 12253835 12253835) (.lf 14746851 14746851))) (.spC (.spT (.lf 17248510 17248510) (.lf 18425953 18566396)) (.spT (.lf 17239867 17239867) (.lf 18416952 18557394))))) (.spC (.spT (.lf 23491721 23491721) (.lf 28475873 28475873)) (.spT (.lf 23476253 23476253) (.lf 28461908 28461908))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12244466 12244466) (.lf 14737861 14737861)) (.spT (.lf 12235124 12235124) (.lf 14728899 14728899))) (.spC (.spT (.lf 17231255 17231255) (.lf 18412811 18544140)) (.spT (.lf 17222674 17222674) (.lf 18403820 18535149)))) (.spT (.spC (.spT (.lf 12225808 12225808) (.lf 14719965 14719965)) (.spT (.lf 12216520 12216520) (.lf 14711060 14711060))) (.spC (.spT (.lf 17214122 17214122) (.lf 18394856 18524939)) (.spT (.lf 17205600 17205600) (.lf 18385878 18515962))))) (.spC (.spT (.lf 23460923 23460923) (.lf 28448092 28448092)) (.spT (.lf 23445728 23445728) (.lf 28434424 28434424)))) (.spT (.spC (.spT (.spC (.spT (.lf 12207259 12207259) (.lf 14702183 14702183)) (.spT (.lf 12198024 12198024) (.lf 14693335 14693335))) (.spC (.spT (.lf 17197108 17197108) (.lf 18376888 18508248)) (.spT (.lf 17188646 17188646) (.lf 18367915 18499274)))) (.spT (.spC (.spT (.lf 12188815 12188815) (.lf 14684515 14684515)) (.spT (.lf 12179634 12179634) (.lf 14675722 14675722))) (.spC (.spT (.lf 17180214 17180214) (.lf 18358955 18490282)) (.spT (.lf 17171811 17171811) (.lf 18349995 18481322))))) (.spC (.spT (.lf 23430668 23430668) (.lf 28420904 28420904)) (.spT (.lf 23415743 23415743) (.lf 28407530 28407530)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩) (by decide +kernel) c4_B0a_sub_144_p0 c4_B0a_sub_144_p1) c4_B0a_sub_144_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩) (by decide +kernel) c4_B0a_sub_144_p3 c4_B0a_sub_144_p4) c4_B0a_sub_144_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩) (by decide +kernel) c4_B0a_sub_144_p6 c4_B0a_sub_144_p7) c4_B0a_sub_144_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩) (by decide +kernel) c4_B0a_sub_144_p9 c4_B0a_sub_144_p10) c4_B0a_sub_144_p11)))

private theorem c4_B0a_sub_145_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12170478 12170478) (.lf 14666958 14666958)) (.spT (.lf 12161349 12161349) (.lf 14658221 14658221))) (.spC (.spT (.lf 17163437 17163437) (.lf 18340940 18481271)) (.spT (.lf 17155093 17155093) (.lf 18340940 18472320)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_145_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12152246 12152246) (.lf 14649512 14649512)) (.spT (.lf 12143169 12143169) (.lf 14640830 14640830))) (.spC (.spT (.lf 17146778 17146778) (.lf 18331972 18463330)) (.spT (.lf 17138492 17138492) (.lf 18323029 18454388)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_145_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23400950 23400950) (.lf 28394301 28394301)) (.spT (.lf 23386290 23386290) (.lf 28381217 28381217))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_145_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12134118 12134118) (.lf 14632176 14632176)) (.spT (.lf 12125093 12125093) (.lf 14623550 14623550))) (.spC (.spT (.lf 17130235 17130235) (.lf 18309219 18444276)) (.spT (.lf 17122007 17122007) (.lf 18300274 18435332)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_145_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12116094 12116094) (.lf 14614950 14614950)) (.spT (.lf 12107120 12107120) (.lf 14606378 14606378))) (.spC (.spT (.lf 17113807 17113807) (.lf 18296184 18427574)) (.spT (.lf 17105636 17105636) (.lf 18287260 18418649)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_145_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23371761 23371761) (.lf 28368275 28368275)) (.spT (.lf 23357361 23357361) (.lf 28355476 28355476))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_145_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12098172 12098172) (.lf 14597833 14597833)) (.spT (.lf 12089250 12089250) (.lf 14589315 14589315))) (.spC (.spT (.lf 17097494 17097494) (.lf 18277505 18413833)) (.spT (.lf 17089380 17089380) (.lf 18268563 18404891)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_145_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12080352 12080352) (.lf 14580824 14580824)) (.spT (.lf 12071481 12071481) (.lf 14572359 14572359))) (.spC (.spT (.lf 17081295 17081295) (.lf 18259629 18395931)) (.spT (.lf 17073238 17073238) (.lf 18259629 18386998)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_145_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23343091 23343091) (.lf 28342818 28342818)) (.spT (.lf 23328950 23328950) (.lf 28330299 28330299))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_145_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12062634 12062634) (.lf 14563921 14563921)) (.spT (.lf 12053812 12053812) (.lf 14555510 14555510))) (.spC (.spT (.lf 17065209 17065209) (.lf 18250744 18378169)) (.spT (.lf 17057207 17057207) (.lf 18241819 18369244)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_145_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12045016 12045016) (.lf 14547125 14547125)) (.spT (.lf 12036244 12036244) (.lf 14538766 14538766))) (.spC (.spT (.lf 17049234 17049234) (.lf 18232886 18360293)) (.spT (.lf 17041289 17041289) (.lf 18223970 18360293)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_145_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23314935 23314935) (.lf 28317920 28317920)) (.spT (.lf 23301047 23301047) (.lf 28305679 28305679))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_145 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12170478 12170478) (.lf 14666958 14666958)) (.spT (.lf 12161349 12161349) (.lf 14658221 14658221))) (.spC (.spT (.lf 17163437 17163437) (.lf 18340940 18481271)) (.spT (.lf 17155093 17155093) (.lf 18340940 18472320)))) (.spT (.spC (.spT (.lf 12152246 12152246) (.lf 14649512 14649512)) (.spT (.lf 12143169 12143169) (.lf 14640830 14640830))) (.spC (.spT (.lf 17146778 17146778) (.lf 18331972 18463330)) (.spT (.lf 17138492 17138492) (.lf 18323029 18454388))))) (.spC (.spT (.lf 23400950 23400950) (.lf 28394301 28394301)) (.spT (.lf 23386290 23386290) (.lf 28381217 28381217)))) (.spT (.spC (.spT (.spC (.spT (.lf 12134118 12134118) (.lf 14632176 14632176)) (.spT (.lf 12125093 12125093) (.lf 14623550 14623550))) (.spC (.spT (.lf 17130235 17130235) (.lf 18309219 18444276)) (.spT (.lf 17122007 17122007) (.lf 18300274 18435332)))) (.spT (.spC (.spT (.lf 12116094 12116094) (.lf 14614950 14614950)) (.spT (.lf 12107120 12107120) (.lf 14606378 14606378))) (.spC (.spT (.lf 17113807 17113807) (.lf 18296184 18427574)) (.spT (.lf 17105636 17105636) (.lf 18287260 18418649))))) (.spC (.spT (.lf 23371761 23371761) (.lf 28368275 28368275)) (.spT (.lf 23357361 23357361) (.lf 28355476 28355476))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12098172 12098172) (.lf 14597833 14597833)) (.spT (.lf 12089250 12089250) (.lf 14589315 14589315))) (.spC (.spT (.lf 17097494 17097494) (.lf 18277505 18413833)) (.spT (.lf 17089380 17089380) (.lf 18268563 18404891)))) (.spT (.spC (.spT (.lf 12080352 12080352) (.lf 14580824 14580824)) (.spT (.lf 12071481 12071481) (.lf 14572359 14572359))) (.spC (.spT (.lf 17081295 17081295) (.lf 18259629 18395931)) (.spT (.lf 17073238 17073238) (.lf 18259629 18386998))))) (.spC (.spT (.lf 23343091 23343091) (.lf 28342818 28342818)) (.spT (.lf 23328950 23328950) (.lf 28330299 28330299)))) (.spT (.spC (.spT (.spC (.spT (.lf 12062634 12062634) (.lf 14563921 14563921)) (.spT (.lf 12053812 12053812) (.lf 14555510 14555510))) (.spC (.spT (.lf 17065209 17065209) (.lf 18250744 18378169)) (.spT (.lf 17057207 17057207) (.lf 18241819 18369244)))) (.spT (.spC (.spT (.lf 12045016 12045016) (.lf 14547125 14547125)) (.spT (.lf 12036244 12036244) (.lf 14538766 14538766))) (.spC (.spT (.lf 17049234 17049234) (.lf 18232886 18360293)) (.spT (.lf 17041289 17041289) (.lf 18223970 18360293))))) (.spC (.spT (.lf 23314935 23314935) (.lf 28317920 28317920)) (.spT (.lf 23301047 23301047) (.lf 28305679 28305679)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩) (by decide +kernel) c4_B0a_sub_145_p0 c4_B0a_sub_145_p1) c4_B0a_sub_145_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩) (by decide +kernel) c4_B0a_sub_145_p3 c4_B0a_sub_145_p4) c4_B0a_sub_145_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩) (by decide +kernel) c4_B0a_sub_145_p6 c4_B0a_sub_145_p7) c4_B0a_sub_145_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩) (by decide +kernel) c4_B0a_sub_145_p9 c4_B0a_sub_145_p10) c4_B0a_sub_145_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12320187 12320187) (.lf 14810597 14810597)) (.spT (.lf 12310625 12310625) (.lf 14801403 14801403))) (.spC (.spT (.lf 17301006 17301006) (.lf 18473489 18613924)) (.spT (.lf 17292180 17292180) (.lf 18464469 18604904)))) (.spT (.spC (.spT (.lf 12301091 12301091) (.lf 14792238 14792238)) (.spT (.lf 12291585 12291585) (.lf 14783102 14783102))) (.spC (.spT (.lf 17283384 17283384) (.lf 18455395 18597042)) (.spT (.lf 17274619 17274619) (.lf 18455395 18588030))))) (.spC (.spT (.lf 23523071 23523071) (.lf 28504258 28504258)) (.spT (.lf 23507327 23507327) (.lf 28489990 28489990)))) (.spT (.spC (.spT (.spC (.spT (.lf 12282106 12282106) (.lf 14773996 14773996)) (.spT (.lf 12272655 12272655) (.lf 14764919 14764919))) (.spC (.spT (.lf 17265885 17265885) (.lf 18446446 18577916)) (.spT (.lf 17257182 17257182) (.lf 18437443 18568913)))) (.spT (.spC (.spT (.lf 12263231 12263231) (.lf 14755871 14755871)) (.spT (.lf 12253835 12253835) (.lf 14746851 14746851))) (.spC (.spT (.lf 17248510 17248510) (.lf 18425953 18566396)) (.spT (.lf 17239867 17239867) (.lf 18416952 18557394))))) (.spC (.spT (.lf 23491721 23491721) (.lf 28475873 28475873)) (.spT (.lf 23476253 23476253) (.lf 28461908 28461908))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12244466 12244466) (.lf 14737861 14737861)) (.spT (.lf 12235124 12235124) (.lf 14728899 14728899))) (.spC (.spT (.lf 17231255 17231255) (.lf 18412811 18544140)) (.spT (.lf 17222674 17222674) (.lf 18403820 18535149)))) (.spT (.spC (.spT (.lf 12225808 12225808) (.lf 14719965 14719965)) (.spT (.lf 12216520 12216520) (.lf 14711060 14711060))) (.spC (.spT (.lf 17214122 17214122) (.lf 18394856 18524939)) (.spT (.lf 17205600 17205600) (.lf 18385878 18515962))))) (.spC (.spT (.lf 23460923 23460923) (.lf 28448092 28448092)) (.spT (.lf 23445728 23445728) (.lf 28434424 28434424)))) (.spT (.spC (.spT (.spC (.spT (.lf 12207259 12207259) (.lf 14702183 14702183)) (.spT (.lf 12198024 12198024) (.lf 14693335 14693335))) (.spC (.spT (.lf 17197108 17197108) (.lf 18376888 18508248)) (.spT (.lf 17188646 17188646) (.lf 18367915 18499274)))) (.spT (.spC (.spT (.lf 12188815 12188815) (.lf 14684515 14684515)) (.spT (.lf 12179634 12179634) (.lf 14675722 14675722))) (.spC (.spT (.lf 17180214 17180214) (.lf 18358955 18490282)) (.spT (.lf 17171811 17171811) (.lf 18349995 18481322))))) (.spC (.spT (.lf 23430668 23430668) (.lf 28420904 28420904)) (.spT (.lf 23415743 23415743) (.lf 28407530 28407530)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12170478 12170478) (.lf 14666958 14666958)) (.spT (.lf 12161349 12161349) (.lf 14658221 14658221))) (.spC (.spT (.lf 17163437 17163437) (.lf 18340940 18481271)) (.spT (.lf 17155093 17155093) (.lf 18340940 18472320)))) (.spT (.spC (.spT (.lf 12152246 12152246) (.lf 14649512 14649512)) (.spT (.lf 12143169 12143169) (.lf 14640830 14640830))) (.spC (.spT (.lf 17146778 17146778) (.lf 18331972 18463330)) (.spT (.lf 17138492 17138492) (.lf 18323029 18454388))))) (.spC (.spT (.lf 23400950 23400950) (.lf 28394301 28394301)) (.spT (.lf 23386290 23386290) (.lf 28381217 28381217)))) (.spT (.spC (.spT (.spC (.spT (.lf 12134118 12134118) (.lf 14632176 14632176)) (.spT (.lf 12125093 12125093) (.lf 14623550 14623550))) (.spC (.spT (.lf 17130235 17130235) (.lf 18309219 18444276)) (.spT (.lf 17122007 17122007) (.lf 18300274 18435332)))) (.spT (.spC (.spT (.lf 12116094 12116094) (.lf 14614950 14614950)) (.spT (.lf 12107120 12107120) (.lf 14606378 14606378))) (.spC (.spT (.lf 17113807 17113807) (.lf 18296184 18427574)) (.spT (.lf 17105636 17105636) (.lf 18287260 18418649))))) (.spC (.spT (.lf 23371761 23371761) (.lf 28368275 28368275)) (.spT (.lf 23357361 23357361) (.lf 28355476 28355476))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12098172 12098172) (.lf 14597833 14597833)) (.spT (.lf 12089250 12089250) (.lf 14589315 14589315))) (.spC (.spT (.lf 17097494 17097494) (.lf 18277505 18413833)) (.spT (.lf 17089380 17089380) (.lf 18268563 18404891)))) (.spT (.spC (.spT (.lf 12080352 12080352) (.lf 14580824 14580824)) (.spT (.lf 12071481 12071481) (.lf 14572359 14572359))) (.spC (.spT (.lf 17081295 17081295) (.lf 18259629 18395931)) (.spT (.lf 17073238 17073238) (.lf 18259629 18386998))))) (.spC (.spT (.lf 23343091 23343091) (.lf 28342818 28342818)) (.spT (.lf 23328950 23328950) (.lf 28330299 28330299)))) (.spT (.spC (.spT (.spC (.spT (.lf 12062634 12062634) (.lf 14563921 14563921)) (.spT (.lf 12053812 12053812) (.lf 14555510 14555510))) (.spC (.spT (.lf 17065209 17065209) (.lf 18250744 18378169)) (.spT (.lf 17057207 17057207) (.lf 18241819 18369244)))) (.spT (.spC (.spT (.lf 12045016 12045016) (.lf 14547125 14547125)) (.spT (.lf 12036244 12036244) (.lf 14538766 14538766))) (.spC (.spT (.lf 17049234 17049234) (.lf 18232886 18360293)) (.spT (.lf 17041289 17041289) (.lf 18223970 18360293))))) (.spC (.spT (.lf 23314935 23314935) (.lf 28317920 28317920)) (.spT (.lf 23301047 23301047) (.lf 28305679 28305679)))))) = true) :=
  ⟨c4_B0a_sub_144, c4_B0a_sub_145⟩
