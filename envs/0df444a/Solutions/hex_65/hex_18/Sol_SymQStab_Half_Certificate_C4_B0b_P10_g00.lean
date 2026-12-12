-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P10_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:21:21.456825+00:00
-- url     : https://prove2.me/submissions/ffc0ca26-a58e-493f-8029-df5db574ed76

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_152_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14899150 14899150) (.lf 16059953 16270003)) (.spT (.lf 14878981 14878981) (.lf 16044300 16254350))) (.lf 21223300 21223300)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_152_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14858919 14858919) (.lf 16020866 16226028)) (.spT (.lf 14838965 14838965) (.lf 16005244 16210406))) (.lf 21188066 21188066)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_152_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26290699 26290699) (.lf 31358098 31358098)) (.spT (.lf 26259377 26259377) (.lf 31330687 31330687))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_152_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14819116 14819116) (.lf 15981810 16180724)) (.spT (.lf 14799373 14799373) (.lf 15966218 16165132))) (.lf 21153308 21153308)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_152_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14779735 14779735) (.lf 15942875 16149641)) (.spT (.lf 14760200 14760200) (.lf 15927314 16126298))) (.lf 21119020 21119020)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_152_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26228570 26228570) (.lf 31303831 31303831)) (.spT (.lf 26198272 26198272) (.lf 31277524 31277524))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_152_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14740769 14740769) (.lf 15911722 16110978)) (.spT (.lf 14721441 14721441) (.lf 15888425 16087681))) (.lf 21085194 21085194)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_152_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14702214 14702214) (.lf 15872924 16072251)) (.spT (.lf 14683089 14683089) (.lf 15849673 16048999))) (.lf 21051826 21051826)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_152_p8 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26168476 26168476) (.lf 31251758 31251758)) (.spT (.lf 26139176 26139176) (.lf 31226526 31226526))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_152_p9 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14664064 14664064) (.lf 15836193 16032983)) (.spT (.lf 14645139 14645139) (.lf 15813041 16009831))) (.lf 21018909 21018909)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_152_p10 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14626313 14626313) (.lf 15797617 15993230)) (.spT (.lf 14607585 14607585) (.lf 15782205 15977818))) (.lf 20986437 20986437)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_152_p11 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26110366 26110366) (.lf 31201822 31201822)) (.spT (.lf 26082038 26082038) (.lf 31177639 31177639))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_152 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14899150 14899150) (.lf 16059953 16270003)) (.spT (.lf 14878981 14878981) (.lf 16044300 16254350))) (.lf 21223300 21223300)) (.spT (.spC (.spT (.lf 14858919 14858919) (.lf 16020866 16226028)) (.spT (.lf 14838965 14838965) (.lf 16005244 16210406))) (.lf 21188066 21188066))) (.spC (.spT (.lf 26290699 26290699) (.lf 31358098 31358098)) (.spT (.lf 26259377 26259377) (.lf 31330687 31330687)))) (.spT (.spC (.spT (.spC (.spT (.lf 14819116 14819116) (.lf 15981810 16180724)) (.spT (.lf 14799373 14799373) (.lf 15966218 16165132))) (.lf 21153308 21153308)) (.spT (.spC (.spT (.lf 14779735 14779735) (.lf 15942875 16149641)) (.spT (.lf 14760200 14760200) (.lf 15927314 16126298))) (.lf 21119020 21119020))) (.spC (.spT (.lf 26228570 26228570) (.lf 31303831 31303831)) (.spT (.lf 26198272 26198272) (.lf 31277524 31277524))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14740769 14740769) (.lf 15911722 16110978)) (.spT (.lf 14721441 14721441) (.lf 15888425 16087681))) (.lf 21085194 21085194)) (.spT (.spC (.spT (.lf 14702214 14702214) (.lf 15872924 16072251)) (.spT (.lf 14683089 14683089) (.lf 15849673 16048999))) (.lf 21051826 21051826))) (.spC (.spT (.lf 26168476 26168476) (.lf 31251758 31251758)) (.spT (.lf 26139176 26139176) (.lf 31226526 31226526)))) (.spT (.spC (.spT (.spC (.spT (.lf 14664064 14664064) (.lf 15836193 16032983)) (.spT (.lf 14645139 14645139) (.lf 15813041 16009831))) (.lf 21018909 21018909)) (.spT (.spC (.spT (.lf 14626313 14626313) (.lf 15797617 15993230)) (.spT (.lf 14607585 14607585) (.lf 15782205 15977818))) (.lf 20986437 20986437))) (.spC (.spT (.lf 26110366 26110366) (.lf 31201822 31201822)) (.spT (.lf 26082038 26082038) (.lf 31177639 31177639)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩) (by decide +kernel) c4_B0b_sub_152_p0 c4_B0b_sub_152_p1) c4_B0b_sub_152_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩) (by decide +kernel) c4_B0b_sub_152_p3 c4_B0b_sub_152_p4) c4_B0b_sub_152_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩) (by decide +kernel) c4_B0b_sub_152_p6 c4_B0b_sub_152_p7) c4_B0b_sub_152_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩) (by decide +kernel) c4_B0b_sub_152_p9 c4_B0b_sub_152_p10) c4_B0b_sub_152_p11)))

private theorem c4_B0b_sub_153_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14588956 14588956) (.lf 15759885 15954640)) (.spT (.lf 14570423 14570423) (.lf 15744502 15939257))) (.lf 20954405 20954405)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_153_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14551987 14551987) (.lf 15729134 15923959)) (.spT (.lf 14533647 14533647) (.lf 15706104 15900929))) (.lf 20922807 20922807)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_153_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26054188 26054188) (.lf 31153970 31153970)) (.spT (.lf 26026809 26026809) (.lf 31130810 31130810))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_153_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14515402 14515402) (.lf 15689901 15883464)) (.spT (.lf 14497252 14497252) (.lf 15674579 15868142))) (.lf 20891637 20891637)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_153_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14479196 14479196) (.lf 15654323 15847938)) (.spT (.lf 14461233 14461233) (.lf 15639058 15832673))) (.lf 20860890 20860890)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_153_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25999895 25999895) (.lf 31108152 31108152)) (.spT (.lf 25973440 25973440) (.lf 31085990 31085990))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_153_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14443364 14443364) (.lf 15623733 15816570)) (.spT (.lf 14425586 14425586) (.lf 15608498 15801335))) (.spC (.lf 20706623 20970373) (.lf 20706623 20970373))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_153_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14407900 14407900) (.lf 15585645 15777281)) (.spT (.lf 14390305 14390305) (.lf 15570432 15762068))) (.spC (.lf 20676306 20931144) (.lf 20676306 20931144))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_153_p8 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25947439 25947439) (.lf 31064317 31064317)) (.spT (.lf 25921886 25921886) (.lf 31043129 31043129))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_153_p9 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14372800 14372800) (.lf 15555268 15748381)) (.spT (.lf 14355385 14355385) (.lf 15540084 15725607))) (.spC (.lf 20636006 20899791) (.lf 20636006 20899791))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_153_p10 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14338059 14338059) (.lf 15519859 15709217)) (.spT (.lf 14320822 14320822) (.lf 15504733 15694091))) (.spC (.lf 20605763 20860658) (.lf 20605763 20860658))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_153_p11 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25896777 25896777) (.lf 31022419 31022419)) (.spT (.lf 25872104 25872104) (.lf 31002182 31002182))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_153 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14588956 14588956) (.lf 15759885 15954640)) (.spT (.lf 14570423 14570423) (.lf 15744502 15939257))) (.lf 20954405 20954405)) (.spT (.spC (.spT (.lf 14551987 14551987) (.lf 15729134 15923959)) (.spT (.lf 14533647 14533647) (.lf 15706104 15900929))) (.lf 20922807 20922807))) (.spC (.spT (.lf 26054188 26054188) (.lf 31153970 31153970)) (.spT (.lf 26026809 26026809) (.lf 31130810 31130810)))) (.spT (.spC (.spT (.spC (.spT (.lf 14515402 14515402) (.lf 15689901 15883464)) (.spT (.lf 14497252 14497252) (.lf 15674579 15868142))) (.lf 20891637 20891637)) (.spT (.spC (.spT (.lf 14479196 14479196) (.lf 15654323 15847938)) (.spT (.lf 14461233 14461233) (.lf 15639058 15832673))) (.lf 20860890 20860890))) (.spC (.spT (.lf 25999895 25999895) (.lf 31108152 31108152)) (.spT (.lf 25973440 25973440) (.lf 31085990 31085990))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14443364 14443364) (.lf 15623733 15816570)) (.spT (.lf 14425586 14425586) (.lf 15608498 15801335))) (.spC (.lf 20706623 20970373) (.lf 20706623 20970373))) (.spT (.spC (.spT (.lf 14407900 14407900) (.lf 15585645 15777281)) (.spT (.lf 14390305 14390305) (.lf 15570432 15762068))) (.spC (.lf 20676306 20931144) (.lf 20676306 20931144)))) (.spC (.spT (.lf 25947439 25947439) (.lf 31064317 31064317)) (.spT (.lf 25921886 25921886) (.lf 31043129 31043129)))) (.spT (.spC (.spT (.spC (.spT (.lf 14372800 14372800) (.lf 15555268 15748381)) (.spT (.lf 14355385 14355385) (.lf 15540084 15725607))) (.spC (.lf 20636006 20899791) (.lf 20636006 20899791))) (.spT (.spC (.spT (.lf 14338059 14338059) (.lf 15519859 15709217)) (.spT (.lf 14320822 14320822) (.lf 15504733 15694091))) (.spC (.lf 20605763 20860658) (.lf 20605763 20860658)))) (.spC (.spT (.lf 25896777 25896777) (.lf 31022419 31022419)) (.spT (.lf 25872104 25872104) (.lf 31002182 31002182)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩) (by decide +kernel) c4_B0b_sub_153_p0 c4_B0b_sub_153_p1) c4_B0b_sub_153_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩) (by decide +kernel) c4_B0b_sub_153_p3 c4_B0b_sub_153_p4) c4_B0b_sub_153_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩) (by decide +kernel) c4_B0b_sub_153_p6 c4_B0b_sub_153_p7) c4_B0b_sub_153_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩) (by decide +kernel) c4_B0b_sub_153_p9 c4_B0b_sub_153_p10) c4_B0b_sub_153_p11)))

private theorem c4_B0b_sub_154_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14303673 14303673) (.lf 15494434 15679114)) (.spT (.lf 14286612 14286612) (.lf 15479303 15663982))) (.spC (.lf 20565340 20820449) (.lf 20565340 20820449))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_154_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14269637 14269637) (.lf 15459153 15643884)) (.spT (.lf 14252749 14252749) (.lf 15444078 15628810))) (.spC (.lf 20570334 20825391) (.lf 20677979 20677979))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_154_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25847864 25847864) (.lf 30982412 30982412)) (.spT (.lf 25824051 25824051) (.lf 30963103 30963103))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_154_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14235947 14235947) (.lf 15427028 15615605)) (.spT (.lf 14219230 14219230) (.lf 15411977 15593028))) (.spC (.lf 20537601 20781340) (.lf 20650145 20650145))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_154_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14202598 14202598) (.lf 15396956 15579310)) (.spT (.lf 14186051 14186051) (.lf 15381934 15564288))) (.spC (.lf 20532605 20749997) (.lf 20492502 20739972))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_154_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25800659 25800659) (.lf 30944251 30944251)) (.spT (.lf 25777685 25777685) (.lf 30925850 30925850))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_154_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14169587 14169587) (.lf 15361868 15540768)) (.spT (.lf 14153206 14153206) (.lf 16730171 16730171))) (.spC (.lf 20477569 20721418) (.spT (.lf 19307135 19307135) (.lf 20467570 20721418)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_154_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14136908 14136908) (.lf 16715033 16715033)) (.spT (.lf 14120692 14120692) (.lf 16699981 16699981))) (.spC (.spT (.lf 19293157 19293157) (.lf 20452595 20700163)) (.spT (.lf 19279270 19279270) (.lf 20442598 20690167)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_154_p8 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25755123 25755123) (.lf 30907895 30907895)) (.spT (.lf 25732968 25732968) (.lf 30890381 30890381))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_154_p9 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14104558 14104558) (.lf 16685015 16685015)) (.spT (.lf 14088505 14088505) (.lf 16670135 16670135))) (.spC (.spT (.lf 19265473 19265473) (.lf 20422664 20671542)) (.spT (.lf 19251765 19251765) (.lf 20422664 20661560)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_154_p10 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14072533 14072533) (.lf 16655340 16655340)) (.spT (.lf 14056641 14056641) (.lf 16640628 16640628))) (.spC (.spT (.lf 19238146 19238146) (.lf 20402700 20650260)) (.spT (.lf 19224616 19224616) (.lf 20392738 20640297)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_154_p11 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25711216 25711216) (.lf 30873302 30873302)) (.spT (.lf 25689862 25689862) (.lf 30856655 30856655))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_154 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14303673 14303673) (.lf 15494434 15679114)) (.spT (.lf 14286612 14286612) (.lf 15479303 15663982))) (.spC (.lf 20565340 20820449) (.lf 20565340 20820449))) (.spT (.spC (.spT (.lf 14269637 14269637) (.lf 15459153 15643884)) (.spT (.lf 14252749 14252749) (.lf 15444078 15628810))) (.spC (.lf 20570334 20825391) (.lf 20677979 20677979)))) (.spC (.spT (.lf 25847864 25847864) (.lf 30982412 30982412)) (.spT (.lf 25824051 25824051) (.lf 30963103 30963103)))) (.spT (.spC (.spT (.spC (.spT (.lf 14235947 14235947) (.lf 15427028 15615605)) (.spT (.lf 14219230 14219230) (.lf 15411977 15593028))) (.spC (.lf 20537601 20781340) (.lf 20650145 20650145))) (.spT (.spC (.spT (.lf 14202598 14202598) (.lf 15396956 15579310)) (.spT (.lf 14186051 14186051) (.lf 15381934 15564288))) (.spC (.lf 20532605 20749997) (.lf 20492502 20739972)))) (.spC (.spT (.lf 25800659 25800659) (.lf 30944251 30944251)) (.spT (.lf 25777685 25777685) (.lf 30925850 30925850))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14169587 14169587) (.lf 15361868 15540768)) (.spT (.lf 14153206 14153206) (.lf 16730171 16730171))) (.spC (.lf 20477569 20721418) (.spT (.lf 19307135 19307135) (.lf 20467570 20721418)))) (.spT (.spC (.spT (.lf 14136908 14136908) (.lf 16715033 16715033)) (.spT (.lf 14120692 14120692) (.lf 16699981 16699981))) (.spC (.spT (.lf 19293157 19293157) (.lf 20452595 20700163)) (.spT (.lf 19279270 19279270) (.lf 20442598 20690167))))) (.spC (.spT (.lf 25755123 25755123) (.lf 30907895 30907895)) (.spT (.lf 25732968 25732968) (.lf 30890381 30890381)))) (.spT (.spC (.spT (.spC (.spT (.lf 14104558 14104558) (.lf 16685015 16685015)) (.spT (.lf 14088505 14088505) (.lf 16670135 16670135))) (.spC (.spT (.lf 19265473 19265473) (.lf 20422664 20671542)) (.spT (.lf 19251765 19251765) (.lf 20422664 20661560)))) (.spT (.spC (.spT (.lf 14072533 14072533) (.lf 16655340 16655340)) (.spT (.lf 14056641 14056641) (.lf 16640628 16640628))) (.spC (.spT (.lf 19238146 19238146) (.lf 20402700 20650260)) (.spT (.lf 19224616 19224616) (.lf 20392738 20640297))))) (.spC (.spT (.lf 25711216 25711216) (.lf 30873302 30873302)) (.spT (.lf 25689862 25689862) (.lf 30856655 30856655)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩) (by decide +kernel) c4_B0b_sub_154_p0 c4_B0b_sub_154_p1) c4_B0b_sub_154_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩) (by decide +kernel) c4_B0b_sub_154_p3 c4_B0b_sub_154_p4) c4_B0b_sub_154_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩) (by decide +kernel) c4_B0b_sub_154_p6 c4_B0b_sub_154_p7) c4_B0b_sub_154_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩) (by decide +kernel) c4_B0b_sub_154_p9 c4_B0b_sub_154_p10) c4_B0b_sub_154_p11)))

private theorem c4_B0b_sub_155_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14040828 14040828) (.lf 16626001 16626001)) (.spT (.lf 14025095 14025095) (.lf 16611456 16611456))) (.spC (.spT (.lf 19211173 19211173) (.lf 20374462 20623878)) (.spT (.lf 19197818 19197818) (.lf 20354565 20603981)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_155_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14009440 14009440) (.lf 16596995 16596995)) (.spT (.lf 13993864 13993864) (.lf 16582616 16582616))) (.spC (.spT (.lf 19184550 19184550) (.lf 20354546 20593984)) (.spT (.lf 19171368 19171368) (.lf 20334668 20584045)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_155_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25668901 25668901) (.lf 30840435 30840435)) (.spT (.lf 25648330 25648330) (.lf 30824635 30824635))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_155_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13978365 13978365) (.lf 16568318 16568318)) (.spT (.lf 13962944 13962944) (.lf 16554102 16554102))) (.spC (.spT (.lf 19158271 19158271) (.lf 20334668 20574087)) (.spT (.lf 19145261 19145261) (.lf 20314830 20554249)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_155_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13947600 13947600) (.lf 16539967 16539967)) (.spT (.lf 13932332 13932332) (.lf 16525912 16525912))) (.spC (.spT (.lf 19132335 19132335) (.lf 20304774 20544135)) (.spT (.lf 19119493 19119493) (.lf 20294874 20534235)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_155_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25628143 25628143) (.lf 30809253 30809253)) (.spT (.lf 25608337 25608337) (.lf 30794284 30794284))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_155_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13917140 13917140) (.lf 16511937 16511937)) (.spT (.lf 13902023 13902023) (.lf 16498042 16498042))) (.spC (.spT (.lf 19106735 19106735) (.lf 20281957 20520051)) (.spT (.lf 19094061 19094061) (.lf 20272063 20510157)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_155_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13886981 13886981) (.lf 16484225 16484225)) (.spT (.lf 13872014 13872014) (.lf 16470487 16470487))) (.spC (.spT (.lf 19081469 19081469) (.lf 20262170 20498940)) (.spT (.lf 19068960 19068960) (.lf 20242421 20479191)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_155_p8 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25588907 25588907) (.lf 30779723 30779723)) (.spT (.lf 25569849 25569849) (.lf 30765565 30765565))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_155_p9 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13857121 13857121) (.lf 16456827 16456827)) (.spT (.lf 13842302 13842302) (.lf 16443244 16443244))) (.spC (.spT (.lf 19056533 19056533) (.lf 20232306 20473599)) (.spT (.lf 19044187 19044187) (.lf 20222413 20453812)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_155_p10 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13827555 13827555) (.lf 16429739 16429739)) (.spT (.lf 13812882 13812882) (.lf 16416310 16416310))) (.spC (.spT (.lf 19031922 19031922) (.lf 20212563 20443918)) (.spT (.lf 19019738 19019738) (.lf 20202684 20434039)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_155_p11 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25551159 25551159) (.lf 30751807 30751807)) (.spT (.lf 25532833 25532833) (.lf 30738444 30738444))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_155 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14040828 14040828) (.lf 16626001 16626001)) (.spT (.lf 14025095 14025095) (.lf 16611456 16611456))) (.spC (.spT (.lf 19211173 19211173) (.lf 20374462 20623878)) (.spT (.lf 19197818 19197818) (.lf 20354565 20603981)))) (.spT (.spC (.spT (.lf 14009440 14009440) (.lf 16596995 16596995)) (.spT (.lf 13993864 13993864) (.lf 16582616 16582616))) (.spC (.spT (.lf 19184550 19184550) (.lf 20354546 20593984)) (.spT (.lf 19171368 19171368) (.lf 20334668 20584045))))) (.spC (.spT (.lf 25668901 25668901) (.lf 30840435 30840435)) (.spT (.lf 25648330 25648330) (.lf 30824635 30824635)))) (.spT (.spC (.spT (.spC (.spT (.lf 13978365 13978365) (.lf 16568318 16568318)) (.spT (.lf 13962944 13962944) (.lf 16554102 16554102))) (.spC (.spT (.lf 19158271 19158271) (.lf 20334668 20574087)) (.spT (.lf 19145261 19145261) (.lf 20314830 20554249)))) (.spT (.spC (.spT (.lf 13947600 13947600) (.lf 16539967 16539967)) (.spT (.lf 13932332 13932332) (.lf 16525912 16525912))) (.spC (.spT (.lf 19132335 19132335) (.lf 20304774 20544135)) (.spT (.lf 19119493 19119493) (.lf 20294874 20534235))))) (.spC (.spT (.lf 25628143 25628143) (.lf 30809253 30809253)) (.spT (.lf 25608337 25608337) (.lf 30794284 30794284))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13917140 13917140) (.lf 16511937 16511937)) (.spT (.lf 13902023 13902023) (.lf 16498042 16498042))) (.spC (.spT (.lf 19106735 19106735) (.lf 20281957 20520051)) (.spT (.lf 19094061 19094061) (.lf 20272063 20510157)))) (.spT (.spC (.spT (.lf 13886981 13886981) (.lf 16484225 16484225)) (.spT (.lf 13872014 13872014) (.lf 16470487 16470487))) (.spC (.spT (.lf 19081469 19081469) (.lf 20262170 20498940)) (.spT (.lf 19068960 19068960) (.lf 20242421 20479191))))) (.spC (.spT (.lf 25588907 25588907) (.lf 30779723 30779723)) (.spT (.lf 25569849 25569849) (.lf 30765565 30765565)))) (.spT (.spC (.spT (.spC (.spT (.lf 13857121 13857121) (.lf 16456827 16456827)) (.spT (.lf 13842302 13842302) (.lf 16443244 16443244))) (.spC (.spT (.lf 19056533 19056533) (.lf 20232306 20473599)) (.spT (.lf 19044187 19044187) (.lf 20222413 20453812)))) (.spT (.spC (.spT (.lf 13827555 13827555) (.lf 16429739 16429739)) (.spT (.lf 13812882 13812882) (.lf 16416310 16416310))) (.spC (.spT (.lf 19031922 19031922) (.lf 20212563 20443918)) (.spT (.lf 19019738 19019738) (.lf 20202684 20434039))))) (.spC (.spT (.lf 25551159 25551159) (.lf 30751807 30751807)) (.spT (.lf 25532833 25532833) (.lf 30738444 30738444)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩) (by decide +kernel) c4_B0b_sub_155_p0 c4_B0b_sub_155_p1) c4_B0b_sub_155_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩) (by decide +kernel) c4_B0b_sub_155_p3 c4_B0b_sub_155_p4) c4_B0b_sub_155_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩) (by decide +kernel) c4_B0b_sub_155_p6 c4_B0b_sub_155_p7) c4_B0b_sub_155_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩) (by decide +kernel) c4_B0b_sub_155_p9 c4_B0b_sub_155_p10) c4_B0b_sub_155_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14899150 14899150) (.lf 16059953 16270003)) (.spT (.lf 14878981 14878981) (.lf 16044300 16254350))) (.lf 21223300 21223300)) (.spT (.spC (.spT (.lf 14858919 14858919) (.lf 16020866 16226028)) (.spT (.lf 14838965 14838965) (.lf 16005244 16210406))) (.lf 21188066 21188066))) (.spC (.spT (.lf 26290699 26290699) (.lf 31358098 31358098)) (.spT (.lf 26259377 26259377) (.lf 31330687 31330687)))) (.spT (.spC (.spT (.spC (.spT (.lf 14819116 14819116) (.lf 15981810 16180724)) (.spT (.lf 14799373 14799373) (.lf 15966218 16165132))) (.lf 21153308 21153308)) (.spT (.spC (.spT (.lf 14779735 14779735) (.lf 15942875 16149641)) (.spT (.lf 14760200 14760200) (.lf 15927314 16126298))) (.lf 21119020 21119020))) (.spC (.spT (.lf 26228570 26228570) (.lf 31303831 31303831)) (.spT (.lf 26198272 26198272) (.lf 31277524 31277524))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14740769 14740769) (.lf 15911722 16110978)) (.spT (.lf 14721441 14721441) (.lf 15888425 16087681))) (.lf 21085194 21085194)) (.spT (.spC (.spT (.lf 14702214 14702214) (.lf 15872924 16072251)) (.spT (.lf 14683089 14683089) (.lf 15849673 16048999))) (.lf 21051826 21051826))) (.spC (.spT (.lf 26168476 26168476) (.lf 31251758 31251758)) (.spT (.lf 26139176 26139176) (.lf 31226526 31226526)))) (.spT (.spC (.spT (.spC (.spT (.lf 14664064 14664064) (.lf 15836193 16032983)) (.spT (.lf 14645139 14645139) (.lf 15813041 16009831))) (.lf 21018909 21018909)) (.spT (.spC (.spT (.lf 14626313 14626313) (.lf 15797617 15993230)) (.spT (.lf 14607585 14607585) (.lf 15782205 15977818))) (.lf 20986437 20986437))) (.spC (.spT (.lf 26110366 26110366) (.lf 31201822 31201822)) (.spT (.lf 26082038 26082038) (.lf 31177639 31177639)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14588956 14588956) (.lf 15759885 15954640)) (.spT (.lf 14570423 14570423) (.lf 15744502 15939257))) (.lf 20954405 20954405)) (.spT (.spC (.spT (.lf 14551987 14551987) (.lf 15729134 15923959)) (.spT (.lf 14533647 14533647) (.lf 15706104 15900929))) (.lf 20922807 20922807))) (.spC (.spT (.lf 26054188 26054188) (.lf 31153970 31153970)) (.spT (.lf 26026809 26026809) (.lf 31130810 31130810)))) (.spT (.spC (.spT (.spC (.spT (.lf 14515402 14515402) (.lf 15689901 15883464)) (.spT (.lf 14497252 14497252) (.lf 15674579 15868142))) (.lf 20891637 20891637)) (.spT (.spC (.spT (.lf 14479196 14479196) (.lf 15654323 15847938)) (.spT (.lf 14461233 14461233) (.lf 15639058 15832673))) (.lf 20860890 20860890))) (.spC (.spT (.lf 25999895 25999895) (.lf 31108152 31108152)) (.spT (.lf 25973440 25973440) (.lf 31085990 31085990))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14443364 14443364) (.lf 15623733 15816570)) (.spT (.lf 14425586 14425586) (.lf 15608498 15801335))) (.spC (.lf 20706623 20970373) (.lf 20706623 20970373))) (.spT (.spC (.spT (.lf 14407900 14407900) (.lf 15585645 15777281)) (.spT (.lf 14390305 14390305) (.lf 15570432 15762068))) (.spC (.lf 20676306 20931144) (.lf 20676306 20931144)))) (.spC (.spT (.lf 25947439 25947439) (.lf 31064317 31064317)) (.spT (.lf 25921886 25921886) (.lf 31043129 31043129)))) (.spT (.spC (.spT (.spC (.spT (.lf 14372800 14372800) (.lf 15555268 15748381)) (.spT (.lf 14355385 14355385) (.lf 15540084 15725607))) (.spC (.lf 20636006 20899791) (.lf 20636006 20899791))) (.spT (.spC (.spT (.lf 14338059 14338059) (.lf 15519859 15709217)) (.spT (.lf 14320822 14320822) (.lf 15504733 15694091))) (.spC (.lf 20605763 20860658) (.lf 20605763 20860658)))) (.spC (.spT (.lf 25896777 25896777) (.lf 31022419 31022419)) (.spT (.lf 25872104 25872104) (.lf 31002182 31002182)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14303673 14303673) (.lf 15494434 15679114)) (.spT (.lf 14286612 14286612) (.lf 15479303 15663982))) (.spC (.lf 20565340 20820449) (.lf 20565340 20820449))) (.spT (.spC (.spT (.lf 14269637 14269637) (.lf 15459153 15643884)) (.spT (.lf 14252749 14252749) (.lf 15444078 15628810))) (.spC (.lf 20570334 20825391) (.lf 20677979 20677979)))) (.spC (.spT (.lf 25847864 25847864) (.lf 30982412 30982412)) (.spT (.lf 25824051 25824051) (.lf 30963103 30963103)))) (.spT (.spC (.spT (.spC (.spT (.lf 14235947 14235947) (.lf 15427028 15615605)) (.spT (.lf 14219230 14219230) (.lf 15411977 15593028))) (.spC (.lf 20537601 20781340) (.lf 20650145 20650145))) (.spT (.spC (.spT (.lf 14202598 14202598) (.lf 15396956 15579310)) (.spT (.lf 14186051 14186051) (.lf 15381934 15564288))) (.spC (.lf 20532605 20749997) (.lf 20492502 20739972)))) (.spC (.spT (.lf 25800659 25800659) (.lf 30944251 30944251)) (.spT (.lf 25777685 25777685) (.lf 30925850 30925850))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14169587 14169587) (.lf 15361868 15540768)) (.spT (.lf 14153206 14153206) (.lf 16730171 16730171))) (.spC (.lf 20477569 20721418) (.spT (.lf 19307135 19307135) (.lf 20467570 20721418)))) (.spT (.spC (.spT (.lf 14136908 14136908) (.lf 16715033 16715033)) (.spT (.lf 14120692 14120692) (.lf 16699981 16699981))) (.spC (.spT (.lf 19293157 19293157) (.lf 20452595 20700163)) (.spT (.lf 19279270 19279270) (.lf 20442598 20690167))))) (.spC (.spT (.lf 25755123 25755123) (.lf 30907895 30907895)) (.spT (.lf 25732968 25732968) (.lf 30890381 30890381)))) (.spT (.spC (.spT (.spC (.spT (.lf 14104558 14104558) (.lf 16685015 16685015)) (.spT (.lf 14088505 14088505) (.lf 16670135 16670135))) (.spC (.spT (.lf 19265473 19265473) (.lf 20422664 20671542)) (.spT (.lf 19251765 19251765) (.lf 20422664 20661560)))) (.spT (.spC (.spT (.lf 14072533 14072533) (.lf 16655340 16655340)) (.spT (.lf 14056641 14056641) (.lf 16640628 16640628))) (.spC (.spT (.lf 19238146 19238146) (.lf 20402700 20650260)) (.spT (.lf 19224616 19224616) (.lf 20392738 20640297))))) (.spC (.spT (.lf 25711216 25711216) (.lf 30873302 30873302)) (.spT (.lf 25689862 25689862) (.lf 30856655 30856655)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14040828 14040828) (.lf 16626001 16626001)) (.spT (.lf 14025095 14025095) (.lf 16611456 16611456))) (.spC (.spT (.lf 19211173 19211173) (.lf 20374462 20623878)) (.spT (.lf 19197818 19197818) (.lf 20354565 20603981)))) (.spT (.spC (.spT (.lf 14009440 14009440) (.lf 16596995 16596995)) (.spT (.lf 13993864 13993864) (.lf 16582616 16582616))) (.spC (.spT (.lf 19184550 19184550) (.lf 20354546 20593984)) (.spT (.lf 19171368 19171368) (.lf 20334668 20584045))))) (.spC (.spT (.lf 25668901 25668901) (.lf 30840435 30840435)) (.spT (.lf 25648330 25648330) (.lf 30824635 30824635)))) (.spT (.spC (.spT (.spC (.spT (.lf 13978365 13978365) (.lf 16568318 16568318)) (.spT (.lf 13962944 13962944) (.lf 16554102 16554102))) (.spC (.spT (.lf 19158271 19158271) (.lf 20334668 20574087)) (.spT (.lf 19145261 19145261) (.lf 20314830 20554249)))) (.spT (.spC (.spT (.lf 13947600 13947600) (.lf 16539967 16539967)) (.spT (.lf 13932332 13932332) (.lf 16525912 16525912))) (.spC (.spT (.lf 19132335 19132335) (.lf 20304774 20544135)) (.spT (.lf 19119493 19119493) (.lf 20294874 20534235))))) (.spC (.spT (.lf 25628143 25628143) (.lf 30809253 30809253)) (.spT (.lf 25608337 25608337) (.lf 30794284 30794284))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13917140 13917140) (.lf 16511937 16511937)) (.spT (.lf 13902023 13902023) (.lf 16498042 16498042))) (.spC (.spT (.lf 19106735 19106735) (.lf 20281957 20520051)) (.spT (.lf 19094061 19094061) (.lf 20272063 20510157)))) (.spT (.spC (.spT (.lf 13886981 13886981) (.lf 16484225 16484225)) (.spT (.lf 13872014 13872014) (.lf 16470487 16470487))) (.spC (.spT (.lf 19081469 19081469) (.lf 20262170 20498940)) (.spT (.lf 19068960 19068960) (.lf 20242421 20479191))))) (.spC (.spT (.lf 25588907 25588907) (.lf 30779723 30779723)) (.spT (.lf 25569849 25569849) (.lf 30765565 30765565)))) (.spT (.spC (.spT (.spC (.spT (.lf 13857121 13857121) (.lf 16456827 16456827)) (.spT (.lf 13842302 13842302) (.lf 16443244 16443244))) (.spC (.spT (.lf 19056533 19056533) (.lf 20232306 20473599)) (.spT (.lf 19044187 19044187) (.lf 20222413 20453812)))) (.spT (.spC (.spT (.lf 13827555 13827555) (.lf 16429739 16429739)) (.spT (.lf 13812882 13812882) (.lf 16416310 16416310))) (.spC (.spT (.lf 19031922 19031922) (.lf 20212563 20443918)) (.spT (.lf 19019738 19019738) (.lf 20202684 20434039))))) (.spC (.spT (.lf 25551159 25551159) (.lf 30751807 30751807)) (.spT (.lf 25532833 25532833) (.lf 30738444 30738444)))))) = true) :=
  ⟨c4_B0b_sub_152, c4_B0b_sub_153, c4_B0b_sub_154, c4_B0b_sub_155⟩
