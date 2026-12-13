-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:42.764766+00:00
-- url     : https://prove2.me/submissions/0263cfa1-1e28-4707-ab6d-ad2520f943f4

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_31_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9828809 9828809) (.lf 10144397 11961078)) (.spT (.lf 9814206 9814206) (.lf 10129566 11946247))) (.lf 12461074 14705952)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_31_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9799664 9799664) (.lf 10114764 11933417)) (.spT (.lf 9785180 9785180) (.lf 10104886 11918601))) (.lf 12448941 14675619)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_31_p2 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21776578 25667107) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_31_p3 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9770756 9770756) (.lf 10095038 11904405)) (.spT (.lf 9756389 9756389) (.lf 10080264 11884707))) (.lf 12412540 14648437)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_31_p4 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9742081 9742081) (.lf 10070425 11868515)) (.spT (.lf 9727830 9727830) (.lf 10055681 11853770))) (.lf 12388321 14612107)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_31_p5 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 21734088 25606369) (.lf 21734088 25606369)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_31_p6 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9713637 9713637) (.lf 10045889 11842388)) (.spT (.lf 9699501 9699501) (.lf 10036069 11822748))) (.lf 12376258 14588219)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_31_p7 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9685422 9685422) (.lf 10021383 11810447)) (.spT (.lf 9671398 9671398) (.lf 10011591 11795760))) (.lf 12340035 14558033)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_31_p8 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 21670558 25665181) (.lf 21670558 25601693)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_31_p9 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9657431 9657431) (.lf 9996943 11780786)) (.spT (.lf 9643520 9643520) (.lf 9987161 11761223))) (.lf 12328007 14535476)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_31_p10 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9629664 9629664) (.lf 9978008 11750582)) (.spT (.lf 9615862 9615862) (.lf 9958577 11731151))) (.lf 12303906 14499323)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_31_p11 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 21628274 25621081) (.lf 21649395 25557717)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_31 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9828809 9828809) (.lf 10144397 11961078)) (.spT (.lf 9814206 9814206) (.lf 10129566 11946247))) (.lf 12461074 14705952)) (.spT (.spC (.spT (.lf 9799664 9799664) (.lf 10114764 11933417)) (.spT (.lf 9785180 9785180) (.lf 10104886 11918601))) (.lf 12448941 14675619))) (.lf 21776578 25667107)) (.spT (.spC (.spT (.spC (.spT (.lf 9770756 9770756) (.lf 10095038 11904405)) (.spT (.lf 9756389 9756389) (.lf 10080264 11884707))) (.lf 12412540 14648437)) (.spT (.spC (.spT (.lf 9742081 9742081) (.lf 10070425 11868515)) (.spT (.lf 9727830 9727830) (.lf 10055681 11853770))) (.lf 12388321 14612107))) (.spC (.lf 21734088 25606369) (.lf 21734088 25606369)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9713637 9713637) (.lf 10045889 11842388)) (.spT (.lf 9699501 9699501) (.lf 10036069 11822748))) (.lf 12376258 14588219)) (.spT (.spC (.spT (.lf 9685422 9685422) (.lf 10021383 11810447)) (.spT (.lf 9671398 9671398) (.lf 10011591 11795760))) (.lf 12340035 14558033))) (.spC (.lf 21670558 25665181) (.lf 21670558 25601693))) (.spT (.spC (.spT (.spC (.spT (.lf 9657431 9657431) (.lf 9996943 11780786)) (.spT (.lf 9643520 9643520) (.lf 9987161 11761223))) (.lf 12328007 14535476)) (.spT (.spC (.spT (.lf 9629664 9629664) (.lf 9978008 11750582)) (.spT (.lf 9615862 9615862) (.lf 9958577 11731151))) (.lf 12303906 14499323))) (.spC (.lf 21628274 25621081) (.lf 21649395 25557717))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩) (by decide +kernel) c4_B2b_sub_31_p0 c4_B2b_sub_31_p1) c4_B2b_sub_31_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩) (by decide +kernel) c4_B2b_sub_31_p3 c4_B2b_sub_31_p4) c4_B2b_sub_31_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩) (by decide +kernel) c4_B2b_sub_31_p6 c4_B2b_sub_31_p7) c4_B2b_sub_31_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩) (by decide +kernel) c4_B2b_sub_31_p9 c4_B2b_sub_31_p10) c4_B2b_sub_31_p11)))

private theorem c4_B2b_sub_32_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9602116 9602116) (.lf 9949114 11710671)) (.spT (.lf 9588424 9588424) (.lf 9949114 11710671))) (.lf 12291925 14476242)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_32_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9574786 9574786) (.lf 9929645 11692029)) (.spT (.lf 9561201 9561201) (.lf 9915184 11677568))) (.lf 15976010 15976010)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_32_p2 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 21586072 25552243) (.spT (.lf 21102429 21102429) (.lf 21607152 25510083))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_32_p3 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9547670 9547670) (.lf 9905307 11659858)) (.spT (.lf 9534192 9534192) (.lf 9895690 11650241))) (.lf 15953062 15953062)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_32_p4 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9520767 9520767) (.lf 9881209 11630406)) (.spT (.lf 9507395 9507395) (.lf 9866805 11616002))) (.lf 15930318 15930318)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_32_p5 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21082772 21082772) (.lf 21607070 25491778)) (.spT (.lf 21063313 21063313) (.lf 21586031 25470739))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_32_p6 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9494074 9494074) (.lf 9857113 11603709)) (.spT (.lf 9480805 9480805) (.lf 9842737 11589333))) (.lf 15907777 15907777)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_32_p7 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9467588 9467588) (.lf 9833111 11573202)) (.spT (.lf 9454422 9454422) (.lf 9828326 11563632))) (.lf 15885435 15885435)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_32_p8 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21044051 21044051) (.lf 21567811 25447067)) (.spT (.lf 21024983 21024983) (.lf 21557290 25436546))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_32_p9 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9441307 9441307) (.lf 9813943 11546563)) (.spT (.lf 9428243 9428243) (.lf 9804387 11532229))) (.lf 15863290 15863290)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_32_p10 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9415229 9415229) (.lf 9785219 11518656)) (.spT (.lf 9402265 9402265) (.lf 9775682 11499582))) (.lf 15841340 15841340)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_32_p11 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21006107 21006107) (.lf 21536248 25418805)) (.spT (.lf 20987419 20987419) (.lf 21525742 25387288))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_32 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9602116 9602116) (.lf 9949114 11710671)) (.spT (.lf 9588424 9588424) (.lf 9949114 11710671))) (.lf 12291925 14476242)) (.spT (.spC (.spT (.lf 9574786 9574786) (.lf 9929645 11692029)) (.spT (.lf 9561201 9561201) (.lf 9915184 11677568))) (.lf 15976010 15976010))) (.spC (.lf 21586072 25552243) (.spT (.lf 21102429 21102429) (.lf 21607152 25510083)))) (.spT (.spC (.spT (.spC (.spT (.lf 9547670 9547670) (.lf 9905307 11659858)) (.spT (.lf 9534192 9534192) (.lf 9895690 11650241))) (.lf 15953062 15953062)) (.spT (.spC (.spT (.lf 9520767 9520767) (.lf 9881209 11630406)) (.spT (.lf 9507395 9507395) (.lf 9866805 11616002))) (.lf 15930318 15930318))) (.spC (.spT (.lf 21082772 21082772) (.lf 21607070 25491778)) (.spT (.lf 21063313 21063313) (.lf 21586031 25470739))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9494074 9494074) (.lf 9857113 11603709)) (.spT (.lf 9480805 9480805) (.lf 9842737 11589333))) (.lf 15907777 15907777)) (.spT (.spC (.spT (.lf 9467588 9467588) (.lf 9833111 11573202)) (.spT (.lf 9454422 9454422) (.lf 9828326 11563632))) (.lf 15885435 15885435))) (.spC (.spT (.lf 21044051 21044051) (.lf 21567811 25447067)) (.spT (.lf 21024983 21024983) (.lf 21557290 25436546)))) (.spT (.spC (.spT (.spC (.spT (.lf 9441307 9441307) (.lf 9813943 11546563)) (.spT (.lf 9428243 9428243) (.lf 9804387 11532229))) (.lf 15863290 15863290)) (.spT (.spC (.spT (.lf 9415229 9415229) (.lf 9785219 11518656)) (.spT (.lf 9402265 9402265) (.lf 9775682 11499582))) (.lf 15841340 15841340))) (.spC (.spT (.lf 21006107 21006107) (.lf 21536248 25418805)) (.spT (.lf 20987419 20987419) (.lf 21525742 25387288)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩) (by decide +kernel) c4_B2b_sub_32_p0 c4_B2b_sub_32_p1) c4_B2b_sub_32_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩) (by decide +kernel) c4_B2b_sub_32_p3 c4_B2b_sub_32_p4) c4_B2b_sub_32_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩) (by decide +kernel) c4_B2b_sub_32_p6 c4_B2b_sub_32_p7) c4_B2b_sub_32_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩) (by decide +kernel) c4_B2b_sub_32_p9 c4_B2b_sub_32_p10) c4_B2b_sub_32_p11)))

private theorem c4_B2b_sub_33_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38377074 46608745) (.lf 38377074 46608745)) (.spC (.lf 38152865 46309800) (.lf 38152865 46309800))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_33_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 37929528 45974831) (.lf 37929528 45974831)) (.spC (.lf 37744866 45679372) (.spT (.lf 37043635 37043635) (.lf 37689576 45605651)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_33_p2 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36923547 36923547) (.lf 37598692 45496288)) (.spT (.lf 36807508 36807508) (.lf 37525328 45349561))) (.spC (.spT (.lf 36695349 36695349) (.lf 37415462 45203156)) (.spT (.lf 36586913 36586913) (.lf 37342456 45093648)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_33_p3 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36482049 36482049) (.lf 37269946 44985024)) (.spT (.lf 36380615 36380615) (.lf 37197224 44875941))) (.spC (.spT (.lf 36282475 36282475) (.lf 37124786 44767212)) (.spT (.lf 36187502 36187502) (.lf 37052347 44658554)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_33_p4 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36095574 36095574) (.lf 36982174 44553570)) (.spT (.lf 36006575 36006575) (.lf 36928053 44463369))) (.spC (.spT (.lf 35920396 35920396) (.lf 36855946 44355181)) (.spT (.lf 35836932 35836932) (.lf 36801984 44265245)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_33_p5 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35756084 35756084) (.lf 36730349 44157741)) (.spT (.lf 35677756 35677756) (.lf 36676598 44086072))) (.spC (.spT (.lf 35601859 35601859) (.lf 36622916 43996591)) (.spT (.lf 35528307 35528307) (.lf 36587151 43942944)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_33_p6 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35457016 35457016) (.lf 36533535 43853935)) (.spT (.lf 35387910 35387910) (.lf 36480072 43764829))) (.spC (.spT (.lf 35320913 35320913) (.lf 36426678 43693614)) (.spT (.lf 35255953 35255953) (.lf 36391105 43622468)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_33_p7 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35192962 35192962) (.lf 36338022 43551703)) (.spT (.lf 35131875 35131875) (.lf 36302553 43480765))) (.spC (.spT (.lf 35072629 35072629) (.lf 36249419 43409896)) (.spT (.lf 35015164 35015164) (.lf 36231719 43356796)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_33 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38377074 46608745) (.lf 38377074 46608745)) (.spC (.lf 38152865 46309800) (.lf 38152865 46309800))) (.spC (.spC (.lf 37929528 45974831) (.lf 37929528 45974831)) (.spC (.lf 37744866 45679372) (.spT (.lf 37043635 37043635) (.lf 37689576 45605651))))) (.spC (.spC (.spC (.spT (.lf 36923547 36923547) (.lf 37598692 45496288)) (.spT (.lf 36807508 36807508) (.lf 37525328 45349561))) (.spC (.spT (.lf 36695349 36695349) (.lf 37415462 45203156)) (.spT (.lf 36586913 36586913) (.lf 37342456 45093648)))) (.spC (.spC (.spT (.lf 36482049 36482049) (.lf 37269946 44985024)) (.spT (.lf 36380615 36380615) (.lf 37197224 44875941))) (.spC (.spT (.lf 36282475 36282475) (.lf 37124786 44767212)) (.spT (.lf 36187502 36187502) (.lf 37052347 44658554)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36095574 36095574) (.lf 36982174 44553570)) (.spT (.lf 36006575 36006575) (.lf 36928053 44463369))) (.spC (.spT (.lf 35920396 35920396) (.lf 36855946 44355181)) (.spT (.lf 35836932 35836932) (.lf 36801984 44265245)))) (.spC (.spC (.spT (.lf 35756084 35756084) (.lf 36730349 44157741)) (.spT (.lf 35677756 35677756) (.lf 36676598 44086072))) (.spC (.spT (.lf 35601859 35601859) (.lf 36622916 43996591)) (.spT (.lf 35528307 35528307) (.lf 36587151 43942944))))) (.spC (.spC (.spC (.spT (.lf 35457016 35457016) (.lf 36533535 43853935)) (.spT (.lf 35387910 35387910) (.lf 36480072 43764829))) (.spC (.spT (.lf 35320913 35320913) (.lf 36426678 43693614)) (.spT (.lf 35255953 35255953) (.lf 36391105 43622468)))) (.spC (.spC (.spT (.lf 35192962 35192962) (.lf 36338022 43551703)) (.spT (.lf 35131875 35131875) (.lf 36302553 43480765))) (.spC (.spT (.lf 35072629 35072629) (.lf 36249419 43409896)) (.spT (.lf 35015164 35015164) (.lf 36231719 43356796))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B2b_sub_33_p0 c4_B2b_sub_33_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B2b_sub_33_p2 c4_B2b_sub_33_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B2b_sub_33_p4 c4_B2b_sub_33_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B2b_sub_33_p6 c4_B2b_sub_33_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9828809 9828809) (.lf 10144397 11961078)) (.spT (.lf 9814206 9814206) (.lf 10129566 11946247))) (.lf 12461074 14705952)) (.spT (.spC (.spT (.lf 9799664 9799664) (.lf 10114764 11933417)) (.spT (.lf 9785180 9785180) (.lf 10104886 11918601))) (.lf 12448941 14675619))) (.lf 21776578 25667107)) (.spT (.spC (.spT (.spC (.spT (.lf 9770756 9770756) (.lf 10095038 11904405)) (.spT (.lf 9756389 9756389) (.lf 10080264 11884707))) (.lf 12412540 14648437)) (.spT (.spC (.spT (.lf 9742081 9742081) (.lf 10070425 11868515)) (.spT (.lf 9727830 9727830) (.lf 10055681 11853770))) (.lf 12388321 14612107))) (.spC (.lf 21734088 25606369) (.lf 21734088 25606369)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9713637 9713637) (.lf 10045889 11842388)) (.spT (.lf 9699501 9699501) (.lf 10036069 11822748))) (.lf 12376258 14588219)) (.spT (.spC (.spT (.lf 9685422 9685422) (.lf 10021383 11810447)) (.spT (.lf 9671398 9671398) (.lf 10011591 11795760))) (.lf 12340035 14558033))) (.spC (.lf 21670558 25665181) (.lf 21670558 25601693))) (.spT (.spC (.spT (.spC (.spT (.lf 9657431 9657431) (.lf 9996943 11780786)) (.spT (.lf 9643520 9643520) (.lf 9987161 11761223))) (.lf 12328007 14535476)) (.spT (.spC (.spT (.lf 9629664 9629664) (.lf 9978008 11750582)) (.spT (.lf 9615862 9615862) (.lf 9958577 11731151))) (.lf 12303906 14499323))) (.spC (.lf 21628274 25621081) (.lf 21649395 25557717))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9602116 9602116) (.lf 9949114 11710671)) (.spT (.lf 9588424 9588424) (.lf 9949114 11710671))) (.lf 12291925 14476242)) (.spT (.spC (.spT (.lf 9574786 9574786) (.lf 9929645 11692029)) (.spT (.lf 9561201 9561201) (.lf 9915184 11677568))) (.lf 15976010 15976010))) (.spC (.lf 21586072 25552243) (.spT (.lf 21102429 21102429) (.lf 21607152 25510083)))) (.spT (.spC (.spT (.spC (.spT (.lf 9547670 9547670) (.lf 9905307 11659858)) (.spT (.lf 9534192 9534192) (.lf 9895690 11650241))) (.lf 15953062 15953062)) (.spT (.spC (.spT (.lf 9520767 9520767) (.lf 9881209 11630406)) (.spT (.lf 9507395 9507395) (.lf 9866805 11616002))) (.lf 15930318 15930318))) (.spC (.spT (.lf 21082772 21082772) (.lf 21607070 25491778)) (.spT (.lf 21063313 21063313) (.lf 21586031 25470739))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9494074 9494074) (.lf 9857113 11603709)) (.spT (.lf 9480805 9480805) (.lf 9842737 11589333))) (.lf 15907777 15907777)) (.spT (.spC (.spT (.lf 9467588 9467588) (.lf 9833111 11573202)) (.spT (.lf 9454422 9454422) (.lf 9828326 11563632))) (.lf 15885435 15885435))) (.spC (.spT (.lf 21044051 21044051) (.lf 21567811 25447067)) (.spT (.lf 21024983 21024983) (.lf 21557290 25436546)))) (.spT (.spC (.spT (.spC (.spT (.lf 9441307 9441307) (.lf 9813943 11546563)) (.spT (.lf 9428243 9428243) (.lf 9804387 11532229))) (.lf 15863290 15863290)) (.spT (.spC (.spT (.lf 9415229 9415229) (.lf 9785219 11518656)) (.spT (.lf 9402265 9402265) (.lf 9775682 11499582))) (.lf 15841340 15841340))) (.spC (.spT (.lf 21006107 21006107) (.lf 21536248 25418805)) (.spT (.lf 20987419 20987419) (.lf 21525742 25387288)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38377074 46608745) (.lf 38377074 46608745)) (.spC (.lf 38152865 46309800) (.lf 38152865 46309800))) (.spC (.spC (.lf 37929528 45974831) (.lf 37929528 45974831)) (.spC (.lf 37744866 45679372) (.spT (.lf 37043635 37043635) (.lf 37689576 45605651))))) (.spC (.spC (.spC (.spT (.lf 36923547 36923547) (.lf 37598692 45496288)) (.spT (.lf 36807508 36807508) (.lf 37525328 45349561))) (.spC (.spT (.lf 36695349 36695349) (.lf 37415462 45203156)) (.spT (.lf 36586913 36586913) (.lf 37342456 45093648)))) (.spC (.spC (.spT (.lf 36482049 36482049) (.lf 37269946 44985024)) (.spT (.lf 36380615 36380615) (.lf 37197224 44875941))) (.spC (.spT (.lf 36282475 36282475) (.lf 37124786 44767212)) (.spT (.lf 36187502 36187502) (.lf 37052347 44658554)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36095574 36095574) (.lf 36982174 44553570)) (.spT (.lf 36006575 36006575) (.lf 36928053 44463369))) (.spC (.spT (.lf 35920396 35920396) (.lf 36855946 44355181)) (.spT (.lf 35836932 35836932) (.lf 36801984 44265245)))) (.spC (.spC (.spT (.lf 35756084 35756084) (.lf 36730349 44157741)) (.spT (.lf 35677756 35677756) (.lf 36676598 44086072))) (.spC (.spT (.lf 35601859 35601859) (.lf 36622916 43996591)) (.spT (.lf 35528307 35528307) (.lf 36587151 43942944))))) (.spC (.spC (.spC (.spT (.lf 35457016 35457016) (.lf 36533535 43853935)) (.spT (.lf 35387910 35387910) (.lf 36480072 43764829))) (.spC (.spT (.lf 35320913 35320913) (.lf 36426678 43693614)) (.spT (.lf 35255953 35255953) (.lf 36391105 43622468)))) (.spC (.spC (.spT (.lf 35192962 35192962) (.lf 36338022 43551703)) (.spT (.lf 35131875 35131875) (.lf 36302553 43480765))) (.spC (.spT (.lf 35072629 35072629) (.lf 36249419 43409896)) (.spT (.lf 35015164 35015164) (.lf 36231719 43356796))))))) = true) :=
  ⟨c4_B2b_sub_31, c4_B2b_sub_32, c4_B2b_sub_33⟩
