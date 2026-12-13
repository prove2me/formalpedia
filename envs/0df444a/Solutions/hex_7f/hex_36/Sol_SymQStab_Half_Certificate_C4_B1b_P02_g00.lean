-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:09.479032+00:00
-- url     : https://prove2.me/submissions/cf1caf78-10a2-49da-9e8c-9081834f0609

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_38_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9559766 9559766) (.lf 10311522 11260152)) (.spT (.lf 9545563 9545563) (.lf 10296439 11245070))) (.lf 15748938 15748938)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_38_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9531419 9531419) (.lf 10286023 11230614)) (.spT (.lf 9517332 9517332) (.lf 10275968 11215532))) (.lf 15724715 15724715)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_38_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20705962 20705962) (.lf 22113737 24214109)) (.spT (.lf 20684993 20684993) (.lf 22092120 24192492))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_38_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9503302 9503302) (.lf 10261351 11204667)) (.spT (.lf 9489329 9489329) (.lf 10246327 11189644))) (.lf 15700715 15700715)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_38_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9475412 9475412) (.lf 10236350 11175476)) (.spT (.lf 9461552 9461552) (.lf 10226354 11160481))) (.lf 15676933 15676933)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_38_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20664240 20664240) (.lf 22081391 24169830)) (.spT (.lf 20643700 20643700) (.lf 22059827 24148266))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_38_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9447747 9447747) (.lf 10210420 11149728)) (.spT (.lf 9433998 9433998) (.lf 10200439 11129766))) (.lf 15653369 15653369)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_38_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9420304 9420304) (.lf 10180942 11119938)) (.spT (.lf 9406664 9406664) (.lf 10171029 11100111))) (.lf 15630018 15630018)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_38_p8 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20623371 20623371) (.lf 22038311 24119449)) (.spT (.lf 20603250 20603250) (.lf 22027555 24108693))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_38_p9 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9393079 9393079) (.lf 10161621 11086105)) (.spT (.lf 9379549 9379549) (.lf 10146721 11076171))) (.lf 15606878 15606878)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_38_p10 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9366072 9366072) (.lf 10132499 11056582)) (.spT (.lf 9352649 9352649) (.lf 10122623 11046707))) (.lf 15583947 15583947)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_38_p11 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20583334 20583334) (.lf 22006023 24083860)) (.spT (.lf 20563621 20563621) (.lf 21995288 24062391))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_38 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9559766 9559766) (.lf 10311522 11260152)) (.spT (.lf 9545563 9545563) (.lf 10296439 11245070))) (.lf 15748938 15748938)) (.spT (.spC (.spT (.lf 9531419 9531419) (.lf 10286023 11230614)) (.spT (.lf 9517332 9517332) (.lf 10275968 11215532))) (.lf 15724715 15724715))) (.spC (.spT (.lf 20705962 20705962) (.lf 22113737 24214109)) (.spT (.lf 20684993 20684993) (.lf 22092120 24192492)))) (.spT (.spC (.spT (.spC (.spT (.lf 9503302 9503302) (.lf 10261351 11204667)) (.spT (.lf 9489329 9489329) (.lf 10246327 11189644))) (.lf 15700715 15700715)) (.spT (.spC (.spT (.lf 9475412 9475412) (.lf 10236350 11175476)) (.spT (.lf 9461552 9461552) (.lf 10226354 11160481))) (.lf 15676933 15676933))) (.spC (.spT (.lf 20664240 20664240) (.lf 22081391 24169830)) (.spT (.lf 20643700 20643700) (.lf 22059827 24148266))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9447747 9447747) (.lf 10210420 11149728)) (.spT (.lf 9433998 9433998) (.lf 10200439 11129766))) (.lf 15653369 15653369)) (.spT (.spC (.spT (.lf 9420304 9420304) (.lf 10180942 11119938)) (.spT (.lf 9406664 9406664) (.lf 10171029 11100111))) (.lf 15630018 15630018))) (.spC (.spT (.lf 20623371 20623371) (.lf 22038311 24119449)) (.spT (.lf 20603250 20603250) (.lf 22027555 24108693)))) (.spT (.spC (.spT (.spC (.spT (.lf 9393079 9393079) (.lf 10161621 11086105)) (.spT (.lf 9379549 9379549) (.lf 10146721 11076171))) (.lf 15606878 15606878)) (.spT (.spC (.spT (.lf 9366072 9366072) (.lf 10132499 11056582)) (.spT (.lf 9352649 9352649) (.lf 10122623 11046707))) (.lf 15583947 15583947))) (.spC (.spT (.lf 20583334 20583334) (.lf 22006023 24083860)) (.spT (.lf 20563621 20563621) (.lf 21995288 24062391)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩) (by decide +kernel) c4_B1b_sub_38_p0 c4_B1b_sub_38_p1) c4_B1b_sub_38_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩) (by decide +kernel) c4_B1b_sub_38_p3 c4_B1b_sub_38_p4) c4_B1b_sub_38_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩) (by decide +kernel) c4_B1b_sub_38_p6 c4_B1b_sub_38_p7) c4_B1b_sub_38_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩) (by decide +kernel) c4_B1b_sub_38_p9 c4_B1b_sub_38_p10) c4_B1b_sub_38_p11)))

private theorem c4_B1b_sub_39_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9339278 9339278) (.lf 10112742 11035903)) (.spT (.lf 9325961 9325961) (.lf 10097950 11021111))) (.lf 15561222 15561222)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_39_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9312696 9312696) (.lf 10088269 11002151)) (.spT (.lf 9299484 9299484) (.lf 10078474 10992357))) (.lf 15538701 15538701)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_39_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20544109 20544109) (.lf 21973739 24050548)) (.spT (.lf 20524794 20524794) (.lf 21973739 24029131))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_39_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9286323 9286323) (.lf 10068584 10979205)) (.spT (.lf 9273214 9273214) (.lf 10053921 10964542))) (.lf 15516381 15516381)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_39_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9260156 9260156) (.lf 10039086 10950145)) (.spT (.lf 9247150 9247150) (.lf 10029330 10940389))) (.lf 15494259 15494259)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_39_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20505675 20505675) (.lf 21952238 24011321)) (.spT (.lf 20486750 20486750) (.lf 21930863 23989946))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_39_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9234194 9234194) (.lf 10013980 10927136)) (.spT (.lf 9221288 9221288) (.lf 10004239 10912524))) (.lf 15472335 15472335)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_39_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9208433 9208433) (.lf 9994535 10896089)) (.spT (.lf 9195627 9195627) (.lf 9984813 10886367))) (.lf 15450604 15450604)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_39_p8 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20468015 20468015) (.lf 21912451 23967373)) (.spT (.lf 20449469 20449469) (.lf 21901757 23945984))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_39_p9 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9182871 9182871) (.lf 9970191 10871880)) (.spT (.lf 9170165 9170165) (.lf 9955636 10862177))) (.lf 15429066 15429066)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_39_p10 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9157507 9157507) (.lf 9945952 10848082)) (.spT (.lf 9144898 9144898) (.lf 9936267 10833555))) (.lf 15407717 15407717)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_39_p11 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20431109 20431109) (.lf 21880390 23926037)) (.spT (.lf 20412933 20412933) (.lf 21869716 23915363))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_39 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9339278 9339278) (.lf 10112742 11035903)) (.spT (.lf 9325961 9325961) (.lf 10097950 11021111))) (.lf 15561222 15561222)) (.spT (.spC (.spT (.lf 9312696 9312696) (.lf 10088269 11002151)) (.spT (.lf 9299484 9299484) (.lf 10078474 10992357))) (.lf 15538701 15538701))) (.spC (.spT (.lf 20544109 20544109) (.lf 21973739 24050548)) (.spT (.lf 20524794 20524794) (.lf 21973739 24029131)))) (.spT (.spC (.spT (.spC (.spT (.lf 9286323 9286323) (.lf 10068584 10979205)) (.spT (.lf 9273214 9273214) (.lf 10053921 10964542))) (.lf 15516381 15516381)) (.spT (.spC (.spT (.lf 9260156 9260156) (.lf 10039086 10950145)) (.spT (.lf 9247150 9247150) (.lf 10029330 10940389))) (.lf 15494259 15494259))) (.spC (.spT (.lf 20505675 20505675) (.lf 21952238 24011321)) (.spT (.lf 20486750 20486750) (.lf 21930863 23989946))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9234194 9234194) (.lf 10013980 10927136)) (.spT (.lf 9221288 9221288) (.lf 10004239 10912524))) (.lf 15472335 15472335)) (.spT (.spC (.spT (.lf 9208433 9208433) (.lf 9994535 10896089)) (.spT (.lf 9195627 9195627) (.lf 9984813 10886367))) (.lf 15450604 15450604))) (.spC (.spT (.lf 20468015 20468015) (.lf 21912451 23967373)) (.spT (.lf 20449469 20449469) (.lf 21901757 23945984)))) (.spT (.spC (.spT (.spC (.spT (.lf 9182871 9182871) (.lf 9970191 10871880)) (.spT (.lf 9170165 9170165) (.lf 9955636 10862177))) (.lf 15429066 15429066)) (.spT (.spC (.spT (.lf 9157507 9157507) (.lf 9945952 10848082)) (.spT (.lf 9144898 9144898) (.lf 9936267 10833555))) (.lf 15407717 15407717))) (.spC (.spT (.lf 20431109 20431109) (.lf 21880390 23926037)) (.spT (.lf 20412933 20412933) (.lf 21869716 23915363)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩) (by decide +kernel) c4_B1b_sub_39_p0 c4_B1b_sub_39_p1) c4_B1b_sub_39_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩) (by decide +kernel) c4_B1b_sub_39_p3 c4_B1b_sub_39_p4) c4_B1b_sub_39_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩) (by decide +kernel) c4_B1b_sub_39_p6 c4_B1b_sub_39_p7) c4_B1b_sub_39_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩) (by decide +kernel) c4_B1b_sub_39_p9 c4_B1b_sub_39_p10) c4_B1b_sub_39_p11)))

private theorem c4_B1b_sub_40_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36973379 36973379) (.lf 39264571 43718649)) (.spT (.lf 36823559 36823559) (.lf 39149706 43565496))) (.spC (.spT (.lf 36679126 36679126) (.lf 39016061 43412754)) (.spT (.lf 36539834 36539834) (.lf 38920946 43260570)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_40_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36405451 36405451) (.lf 38788198 43108826)) (.spT (.lf 36275760 36275760) (.lf 38674672 42995300))) (.spC (.spT (.lf 36150555 36150555) (.lf 38561588 42844484)) (.spT (.lf 36029644 36029644) (.lf 38486346 42731621)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_40_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35912843 35912843) (.lf 38373017 42618321)) (.spT (.lf 35799980 35799980) (.lf 38298143 42506009))) (.spC (.spT (.lf 35690892 35690892) (.lf 38186014 42393771)) (.spT (.lf 35585424 35585424) (.lf 38111505 42282007)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_40_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35483430 35483430) (.lf 38018946 42170857)) (.spT (.lf 35384772 35384772) (.lf 37944727 42078082))) (.spC (.spT (.lf 35289319 35289319) (.lf 37870778 41967133)) (.spT (.lf 35196946 35196946) (.lf 37796920 41874810)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_40_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35107534 35107534) (.lf 37710073 41770542)) (.spT (.lf 35020971 35020971) (.lf 37654887 41696962))) (.spC (.spT (.lf 34937151 34937151) (.lf 37563019 41605040)) (.spT (.lf 34855972 34855972) (.lf 37526336 41531675)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_40_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34777336 34777336) (.lf 37453211 41458523)) (.spT (.lf 34701153 34701153) (.lf 37398402 41367173))) (.spC (.spT (.lf 34627333 34627333) (.lf 37325456 41294219)) (.spT (.lf 34555794 34555794) (.lf 37289005 41221317)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_40_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34486455 34486455) (.lf 37234582 41166893)) (.spT (.lf 34419241 34419241) (.lf 37180092 41094240))) (.spC (.spT (.lf 34354077 34354077) (.lf 37125647 41021640)) (.spT (.lf 34290895 34290895) (.lf 37071290 40949165)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_40_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34229629 34229629) (.lf 37035405 40895328)) (.spT (.lf 34170214 34170214) (.lf 36981207 40841130))) (.spC (.spT (.lf 34112589 34112589) (.lf 36945075 40786914)) (.spT (.lf 34056697 34056697) (.lf 36890982 40714791)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_40 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36973379 36973379) (.lf 39264571 43718649)) (.spT (.lf 36823559 36823559) (.lf 39149706 43565496))) (.spC (.spT (.lf 36679126 36679126) (.lf 39016061 43412754)) (.spT (.lf 36539834 36539834) (.lf 38920946 43260570)))) (.spC (.spC (.spT (.lf 36405451 36405451) (.lf 38788198 43108826)) (.spT (.lf 36275760 36275760) (.lf 38674672 42995300))) (.spC (.spT (.lf 36150555 36150555) (.lf 38561588 42844484)) (.spT (.lf 36029644 36029644) (.lf 38486346 42731621))))) (.spC (.spC (.spC (.spT (.lf 35912843 35912843) (.lf 38373017 42618321)) (.spT (.lf 35799980 35799980) (.lf 38298143 42506009))) (.spC (.spT (.lf 35690892 35690892) (.lf 38186014 42393771)) (.spT (.lf 35585424 35585424) (.lf 38111505 42282007)))) (.spC (.spC (.spT (.lf 35483430 35483430) (.lf 38018946 42170857)) (.spT (.lf 35384772 35384772) (.lf 37944727 42078082))) (.spC (.spT (.lf 35289319 35289319) (.lf 37870778 41967133)) (.spT (.lf 35196946 35196946) (.lf 37796920 41874810)))))) (.spC (.spC (.spC (.spC (.spT (.lf 35107534 35107534) (.lf 37710073 41770542)) (.spT (.lf 35020971 35020971) (.lf 37654887 41696962))) (.spC (.spT (.lf 34937151 34937151) (.lf 37563019 41605040)) (.spT (.lf 34855972 34855972) (.lf 37526336 41531675)))) (.spC (.spC (.spT (.lf 34777336 34777336) (.lf 37453211 41458523)) (.spT (.lf 34701153 34701153) (.lf 37398402 41367173))) (.spC (.spT (.lf 34627333 34627333) (.lf 37325456 41294219)) (.spT (.lf 34555794 34555794) (.lf 37289005 41221317))))) (.spC (.spC (.spC (.spT (.lf 34486455 34486455) (.lf 37234582 41166893)) (.spT (.lf 34419241 34419241) (.lf 37180092 41094240))) (.spC (.spT (.lf 34354077 34354077) (.lf 37125647 41021640)) (.spT (.lf 34290895 34290895) (.lf 37071290 40949165)))) (.spC (.spC (.spT (.lf 34229629 34229629) (.lf 37035405 40895328)) (.spT (.lf 34170214 34170214) (.lf 36981207 40841130))) (.spC (.spT (.lf 34112589 34112589) (.lf 36945075 40786914)) (.spT (.lf 34056697 34056697) (.lf 36890982 40714791))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B1b_sub_40_p0 c4_B1b_sub_40_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B1b_sub_40_p2 c4_B1b_sub_40_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B1b_sub_40_p4 c4_B1b_sub_40_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B1b_sub_40_p6 c4_B1b_sub_40_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9559766 9559766) (.lf 10311522 11260152)) (.spT (.lf 9545563 9545563) (.lf 10296439 11245070))) (.lf 15748938 15748938)) (.spT (.spC (.spT (.lf 9531419 9531419) (.lf 10286023 11230614)) (.spT (.lf 9517332 9517332) (.lf 10275968 11215532))) (.lf 15724715 15724715))) (.spC (.spT (.lf 20705962 20705962) (.lf 22113737 24214109)) (.spT (.lf 20684993 20684993) (.lf 22092120 24192492)))) (.spT (.spC (.spT (.spC (.spT (.lf 9503302 9503302) (.lf 10261351 11204667)) (.spT (.lf 9489329 9489329) (.lf 10246327 11189644))) (.lf 15700715 15700715)) (.spT (.spC (.spT (.lf 9475412 9475412) (.lf 10236350 11175476)) (.spT (.lf 9461552 9461552) (.lf 10226354 11160481))) (.lf 15676933 15676933))) (.spC (.spT (.lf 20664240 20664240) (.lf 22081391 24169830)) (.spT (.lf 20643700 20643700) (.lf 22059827 24148266))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9447747 9447747) (.lf 10210420 11149728)) (.spT (.lf 9433998 9433998) (.lf 10200439 11129766))) (.lf 15653369 15653369)) (.spT (.spC (.spT (.lf 9420304 9420304) (.lf 10180942 11119938)) (.spT (.lf 9406664 9406664) (.lf 10171029 11100111))) (.lf 15630018 15630018))) (.spC (.spT (.lf 20623371 20623371) (.lf 22038311 24119449)) (.spT (.lf 20603250 20603250) (.lf 22027555 24108693)))) (.spT (.spC (.spT (.spC (.spT (.lf 9393079 9393079) (.lf 10161621 11086105)) (.spT (.lf 9379549 9379549) (.lf 10146721 11076171))) (.lf 15606878 15606878)) (.spT (.spC (.spT (.lf 9366072 9366072) (.lf 10132499 11056582)) (.spT (.lf 9352649 9352649) (.lf 10122623 11046707))) (.lf 15583947 15583947))) (.spC (.spT (.lf 20583334 20583334) (.lf 22006023 24083860)) (.spT (.lf 20563621 20563621) (.lf 21995288 24062391)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9339278 9339278) (.lf 10112742 11035903)) (.spT (.lf 9325961 9325961) (.lf 10097950 11021111))) (.lf 15561222 15561222)) (.spT (.spC (.spT (.lf 9312696 9312696) (.lf 10088269 11002151)) (.spT (.lf 9299484 9299484) (.lf 10078474 10992357))) (.lf 15538701 15538701))) (.spC (.spT (.lf 20544109 20544109) (.lf 21973739 24050548)) (.spT (.lf 20524794 20524794) (.lf 21973739 24029131)))) (.spT (.spC (.spT (.spC (.spT (.lf 9286323 9286323) (.lf 10068584 10979205)) (.spT (.lf 9273214 9273214) (.lf 10053921 10964542))) (.lf 15516381 15516381)) (.spT (.spC (.spT (.lf 9260156 9260156) (.lf 10039086 10950145)) (.spT (.lf 9247150 9247150) (.lf 10029330 10940389))) (.lf 15494259 15494259))) (.spC (.spT (.lf 20505675 20505675) (.lf 21952238 24011321)) (.spT (.lf 20486750 20486750) (.lf 21930863 23989946))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9234194 9234194) (.lf 10013980 10927136)) (.spT (.lf 9221288 9221288) (.lf 10004239 10912524))) (.lf 15472335 15472335)) (.spT (.spC (.spT (.lf 9208433 9208433) (.lf 9994535 10896089)) (.spT (.lf 9195627 9195627) (.lf 9984813 10886367))) (.lf 15450604 15450604))) (.spC (.spT (.lf 20468015 20468015) (.lf 21912451 23967373)) (.spT (.lf 20449469 20449469) (.lf 21901757 23945984)))) (.spT (.spC (.spT (.spC (.spT (.lf 9182871 9182871) (.lf 9970191 10871880)) (.spT (.lf 9170165 9170165) (.lf 9955636 10862177))) (.lf 15429066 15429066)) (.spT (.spC (.spT (.lf 9157507 9157507) (.lf 9945952 10848082)) (.spT (.lf 9144898 9144898) (.lf 9936267 10833555))) (.lf 15407717 15407717))) (.spC (.spT (.lf 20431109 20431109) (.lf 21880390 23926037)) (.spT (.lf 20412933 20412933) (.lf 21869716 23915363)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36973379 36973379) (.lf 39264571 43718649)) (.spT (.lf 36823559 36823559) (.lf 39149706 43565496))) (.spC (.spT (.lf 36679126 36679126) (.lf 39016061 43412754)) (.spT (.lf 36539834 36539834) (.lf 38920946 43260570)))) (.spC (.spC (.spT (.lf 36405451 36405451) (.lf 38788198 43108826)) (.spT (.lf 36275760 36275760) (.lf 38674672 42995300))) (.spC (.spT (.lf 36150555 36150555) (.lf 38561588 42844484)) (.spT (.lf 36029644 36029644) (.lf 38486346 42731621))))) (.spC (.spC (.spC (.spT (.lf 35912843 35912843) (.lf 38373017 42618321)) (.spT (.lf 35799980 35799980) (.lf 38298143 42506009))) (.spC (.spT (.lf 35690892 35690892) (.lf 38186014 42393771)) (.spT (.lf 35585424 35585424) (.lf 38111505 42282007)))) (.spC (.spC (.spT (.lf 35483430 35483430) (.lf 38018946 42170857)) (.spT (.lf 35384772 35384772) (.lf 37944727 42078082))) (.spC (.spT (.lf 35289319 35289319) (.lf 37870778 41967133)) (.spT (.lf 35196946 35196946) (.lf 37796920 41874810)))))) (.spC (.spC (.spC (.spC (.spT (.lf 35107534 35107534) (.lf 37710073 41770542)) (.spT (.lf 35020971 35020971) (.lf 37654887 41696962))) (.spC (.spT (.lf 34937151 34937151) (.lf 37563019 41605040)) (.spT (.lf 34855972 34855972) (.lf 37526336 41531675)))) (.spC (.spC (.spT (.lf 34777336 34777336) (.lf 37453211 41458523)) (.spT (.lf 34701153 34701153) (.lf 37398402 41367173))) (.spC (.spT (.lf 34627333 34627333) (.lf 37325456 41294219)) (.spT (.lf 34555794 34555794) (.lf 37289005 41221317))))) (.spC (.spC (.spC (.spT (.lf 34486455 34486455) (.lf 37234582 41166893)) (.spT (.lf 34419241 34419241) (.lf 37180092 41094240))) (.spC (.spT (.lf 34354077 34354077) (.lf 37125647 41021640)) (.spT (.lf 34290895 34290895) (.lf 37071290 40949165)))) (.spC (.spC (.spT (.lf 34229629 34229629) (.lf 37035405 40895328)) (.spT (.lf 34170214 34170214) (.lf 36981207 40841130))) (.spC (.spT (.lf 34112589 34112589) (.lf 36945075 40786914)) (.spT (.lf 34056697 34056697) (.lf 36890982 40714791))))))) = true) :=
  ⟨c4_B1b_sub_38, c4_B1b_sub_39, c4_B1b_sub_40⟩
