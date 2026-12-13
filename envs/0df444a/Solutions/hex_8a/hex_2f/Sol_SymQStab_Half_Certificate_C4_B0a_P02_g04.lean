-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:50:02.992892+00:00
-- url     : https://prove2.me/submissions/5c9be5ff-ba06-47e4-a5b5-0f1be8a56a56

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

private theorem c4_B0a_sub_50_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9277557 9277557) (.lf 11682507 11682507)) (.spT (.lf 9263774 9263774) (.lf 11669514 11669514))) (.spC (.spT (.lf 14087457 14087457) (.lf 15251681 15327000)) (.spT (.lf 14075254 14075254) (.lf 15244241 15312120)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_50_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9250047 9250047) (.lf 11656576 11656576)) (.spT (.lf 9236375 9236375) (.lf 11643694 11643694))) (.spC (.spT (.lf 14063106 14063106) (.lf 15232182 15300014)) (.spT (.lf 14051012 14051012) (.lf 15217307 15285139)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_50_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20094712 20094712) (.lf 24905403 24905403)) (.spT (.lf 20074362 20074362) (.lf 24888210 24888210))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_50_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9222760 9222760) (.lf 11630866 11630866)) (.spT (.lf 9209199 9209199) (.lf 11618092 11618092))) (.spC (.spT (.lf 14038972 14038972) (.lf 15209865 15277724)) (.spT (.lf 14026986 14026986) (.lf 15195019 15262878)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_50_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9195693 9195693) (.lf 11605373 11605373)) (.spT (.lf 9182242 9182242) (.lf 11592708 11592708))) (.spC (.spT (.lf 14015053 14015053) (.lf 15187611 15255435)) (.spT (.lf 14003173 14003173) (.lf 15172794 15240618)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_50_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20054222 20054222) (.lf 24871221 24871221)) (.spT (.lf 20034288 20034288) (.lf 24854434 24854434))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_50_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9168845 9168845) (.lf 11580095 11580095)) (.spT (.lf 9155501 9155501) (.lf 11567536 11567536))) (.spC (.spT (.lf 13991346 13991346) (.lf 15161500 15229447)) (.spT (.lf 13979571 13979571) (.lf 15154104 15222051)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_50_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9142212 9142212) (.lf 11555030 11555030)) (.spT (.lf 9128975 9128975) (.lf 11542576 11542576))) (.spC (.spT (.lf 13967849 13967849) (.lf 15142075 15209976)) (.spT (.lf 13956178 13956178) (.lf 15127288 15195189)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_50_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20014559 20014559) (.lf 24837845 24837845)) (.spT (.lf 19995032 19995032) (.lf 24821452 24821452))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_50_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9115791 9115791) (.lf 11530175 11530175)) (.spT (.lf 9102660 9102660) (.lf 11517825 11517825))) (.spC (.spT (.lf 13944558 13944558) (.lf 15115922 15183908)) (.spT (.lf 13932990 13932990) (.lf 15108541 15176527)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_50_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9089581 9089581) (.lf 11505527 11505527)) (.spT (.lf 9076554 9076554) (.lf 11493280 11493280))) (.spC (.spT (.lf 13921473 13921473) (.lf 15093880 15161832)) (.spT (.lf 13910006 13910006) (.lf 15086513 15154466)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_50_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19975704 19975704) (.lf 24805253 24805253)) (.spT (.lf 19956573 19956573) (.lf 24789245 24789245))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_50 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9277557 9277557) (.lf 11682507 11682507)) (.spT (.lf 9263774 9263774) (.lf 11669514 11669514))) (.spC (.spT (.lf 14087457 14087457) (.lf 15251681 15327000)) (.spT (.lf 14075254 14075254) (.lf 15244241 15312120)))) (.spT (.spC (.spT (.lf 9250047 9250047) (.lf 11656576 11656576)) (.spT (.lf 9236375 9236375) (.lf 11643694 11643694))) (.spC (.spT (.lf 14063106 14063106) (.lf 15232182 15300014)) (.spT (.lf 14051012 14051012) (.lf 15217307 15285139))))) (.spC (.spT (.lf 20094712 20094712) (.lf 24905403 24905403)) (.spT (.lf 20074362 20074362) (.lf 24888210 24888210)))) (.spT (.spC (.spT (.spC (.spT (.lf 9222760 9222760) (.lf 11630866 11630866)) (.spT (.lf 9209199 9209199) (.lf 11618092 11618092))) (.spC (.spT (.lf 14038972 14038972) (.lf 15209865 15277724)) (.spT (.lf 14026986 14026986) (.lf 15195019 15262878)))) (.spT (.spC (.spT (.lf 9195693 9195693) (.lf 11605373 11605373)) (.spT (.lf 9182242 9182242) (.lf 11592708 11592708))) (.spC (.spT (.lf 14015053 14015053) (.lf 15187611 15255435)) (.spT (.lf 14003173 14003173) (.lf 15172794 15240618))))) (.spC (.spT (.lf 20054222 20054222) (.lf 24871221 24871221)) (.spT (.lf 20034288 20034288) (.lf 24854434 24854434))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9168845 9168845) (.lf 11580095 11580095)) (.spT (.lf 9155501 9155501) (.lf 11567536 11567536))) (.spC (.spT (.lf 13991346 13991346) (.lf 15161500 15229447)) (.spT (.lf 13979571 13979571) (.lf 15154104 15222051)))) (.spT (.spC (.spT (.lf 9142212 9142212) (.lf 11555030 11555030)) (.spT (.lf 9128975 9128975) (.lf 11542576 11542576))) (.spC (.spT (.lf 13967849 13967849) (.lf 15142075 15209976)) (.spT (.lf 13956178 13956178) (.lf 15127288 15195189))))) (.spC (.spT (.lf 20014559 20014559) (.lf 24837845 24837845)) (.spT (.lf 19995032 19995032) (.lf 24821452 24821452)))) (.spT (.spC (.spT (.spC (.spT (.lf 9115791 9115791) (.lf 11530175 11530175)) (.spT (.lf 9102660 9102660) (.lf 11517825 11517825))) (.spC (.spT (.lf 13944558 13944558) (.lf 15115922 15183908)) (.spT (.lf 13932990 13932990) (.lf 15108541 15176527)))) (.spT (.spC (.spT (.lf 9089581 9089581) (.lf 11505527 11505527)) (.spT (.lf 9076554 9076554) (.lf 11493280 11493280))) (.spC (.spT (.lf 13921473 13921473) (.lf 15093880 15161832)) (.spT (.lf 13910006 13910006) (.lf 15086513 15154466))))) (.spC (.spT (.lf 19975704 19975704) (.lf 24805253 24805253)) (.spT (.lf 19956573 19956573) (.lf 24789245 24789245)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩) (by decide +kernel) c4_B0a_sub_50_p0 c4_B0a_sub_50_p1) c4_B0a_sub_50_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩) (by decide +kernel) c4_B0a_sub_50_p3 c4_B0a_sub_50_p4) c4_B0a_sub_50_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩) (by decide +kernel) c4_B0a_sub_50_p6 c4_B0a_sub_50_p7) c4_B0a_sub_50_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩) (by decide +kernel) c4_B0a_sub_50_p9 c4_B0a_sub_50_p10) c4_B0a_sub_50_p11)))

private theorem c4_B0a_sub_51_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9063578 9063578) (.lf 11481084 11481084)) (.spT (.lf 9050654 9050654) (.lf 11468938 11468938))) (.spC (.spT (.lf 13898589 13898589) (.lf 15071769 15139806)) (.spT (.lf 13887222 13887222) (.lf 15064417 15132454)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_51_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9037781 9037781) (.lf 11456843 11456843)) (.spT (.lf 9024958 9024958) (.lf 11444798 11444798))) (.spC (.spT (.lf 13875905 13875905) (.lf 15052404 15120395)) (.spT (.lf 13864637 13864637) (.lf 15037704 15105695)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_51_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19937637 19937637) (.lf 24773426 24773426)) (.spT (.lf 19918892 19918892) (.lf 24757794 24757794))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_51_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9012186 9012186) (.lf 11432802 11432802)) (.spT (.lf 8999464 8999464) (.lf 11420856 11420856))) (.spC (.spT (.lf 13853419 13853419) (.lf 15030372 15093676)) (.spT (.lf 13842248 13842248) (.lf 15023037 15086340)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_51_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8986792 8986792) (.lf 11408959 11408959)) (.spT (.lf 8974169 8974169) (.lf 11397111 11397111))) (.spC (.spT (.lf 13831127 13831127) (.lf 15008377 15071662)) (.spT (.lf 13820053 13820053) (.lf 15001052 15064337)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_51_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19900338 19900338) (.lf 24742346 24742346)) (.spT (.lf 19881971 19881971) (.lf 24727080 24727080))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_51_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8961596 8961596) (.lf 11385312 11385312)) (.spT (.lf 8949071 8949071) (.lf 11373561 11373561))) (.spC (.spT (.lf 13809028 13809028) (.lf 14986420 15049981)) (.spT (.lf 13798050 13798050) (.lf 14979110 15042670)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_51_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8936596 8936596) (.lf 11361857 11361857)) (.spT (.lf 8924168 8924168) (.lf 11350202 11350202))) (.spC (.spT (.lf 13787119 13787119) (.lf 14964446 15030595)) (.spT (.lf 13776235 13776235) (.lf 14957150 15023298)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_51_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19863789 19863789) (.lf 24711994 24711994)) (.spT (.lf 19845790 19845790) (.lf 24697086 24697086))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_51_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8911789 8911789) (.lf 11338593 11338593)) (.spT (.lf 8899457 8899457) (.lf 11327032 11327032))) (.spC (.spT (.lf 13765398 13765398) (.lf 14945888 15009276)) (.spT (.lf 13754608 13754608) (.lf 14938604 15001993)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_51_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8887173 8887173) (.lf 11315518 11315518)) (.spT (.lf 8874936 8874936) (.lf 11304051 11304051))) (.spC (.spT (.lf 13743863 13743863) (.lf 14923995 14987359)) (.spT (.lf 13733165 13733165) (.lf 14916725 14980089)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_51_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19827972 19827972) (.lf 24682353 24682353)) (.spT (.lf 19810333 19810333) (.lf 24667793 24667793))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_51 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9063578 9063578) (.lf 11481084 11481084)) (.spT (.lf 9050654 9050654) (.lf 11468938 11468938))) (.spC (.spT (.lf 13898589 13898589) (.lf 15071769 15139806)) (.spT (.lf 13887222 13887222) (.lf 15064417 15132454)))) (.spT (.spC (.spT (.lf 9037781 9037781) (.lf 11456843 11456843)) (.spT (.lf 9024958 9024958) (.lf 11444798 11444798))) (.spC (.spT (.lf 13875905 13875905) (.lf 15052404 15120395)) (.spT (.lf 13864637 13864637) (.lf 15037704 15105695))))) (.spC (.spT (.lf 19937637 19937637) (.lf 24773426 24773426)) (.spT (.lf 19918892 19918892) (.lf 24757794 24757794)))) (.spT (.spC (.spT (.spC (.spT (.lf 9012186 9012186) (.lf 11432802 11432802)) (.spT (.lf 8999464 8999464) (.lf 11420856 11420856))) (.spC (.spT (.lf 13853419 13853419) (.lf 15030372 15093676)) (.spT (.lf 13842248 13842248) (.lf 15023037 15086340)))) (.spT (.spC (.spT (.lf 8986792 8986792) (.lf 11408959 11408959)) (.spT (.lf 8974169 8974169) (.lf 11397111 11397111))) (.spC (.spT (.lf 13831127 13831127) (.lf 15008377 15071662)) (.spT (.lf 13820053 13820053) (.lf 15001052 15064337))))) (.spC (.spT (.lf 19900338 19900338) (.lf 24742346 24742346)) (.spT (.lf 19881971 19881971) (.lf 24727080 24727080))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8961596 8961596) (.lf 11385312 11385312)) (.spT (.lf 8949071 8949071) (.lf 11373561 11373561))) (.spC (.spT (.lf 13809028 13809028) (.lf 14986420 15049981)) (.spT (.lf 13798050 13798050) (.lf 14979110 15042670)))) (.spT (.spC (.spT (.lf 8936596 8936596) (.lf 11361857 11361857)) (.spT (.lf 8924168 8924168) (.lf 11350202 11350202))) (.spC (.spT (.lf 13787119 13787119) (.lf 14964446 15030595)) (.spT (.lf 13776235 13776235) (.lf 14957150 15023298))))) (.spC (.spT (.lf 19863789 19863789) (.lf 24711994 24711994)) (.spT (.lf 19845790 19845790) (.lf 24697086 24697086)))) (.spT (.spC (.spT (.spC (.spT (.lf 8911789 8911789) (.lf 11338593 11338593)) (.spT (.lf 8899457 8899457) (.lf 11327032 11327032))) (.spC (.spT (.lf 13765398 13765398) (.lf 14945888 15009276)) (.spT (.lf 13754608 13754608) (.lf 14938604 15001993)))) (.spT (.spC (.spT (.lf 8887173 8887173) (.lf 11315518 11315518)) (.spT (.lf 8874936 8874936) (.lf 11304051 11304051))) (.spC (.spT (.lf 13743863 13743863) (.lf 14923995 14987359)) (.spT (.lf 13733165 13733165) (.lf 14916725 14980089))))) (.spC (.spT (.lf 19827972 19827972) (.lf 24682353 24682353)) (.spT (.lf 19810333 19810333) (.lf 24667793 24667793)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩) (by decide +kernel) c4_B0a_sub_51_p0 c4_B0a_sub_51_p1) c4_B0a_sub_51_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩) (by decide +kernel) c4_B0a_sub_51_p3 c4_B0a_sub_51_p4) c4_B0a_sub_51_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩) (by decide +kernel) c4_B0a_sub_51_p6 c4_B0a_sub_51_p7) c4_B0a_sub_51_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩) (by decide +kernel) c4_B0a_sub_51_p9 c4_B0a_sub_51_p10) c4_B0a_sub_51_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9277557 9277557) (.lf 11682507 11682507)) (.spT (.lf 9263774 9263774) (.lf 11669514 11669514))) (.spC (.spT (.lf 14087457 14087457) (.lf 15251681 15327000)) (.spT (.lf 14075254 14075254) (.lf 15244241 15312120)))) (.spT (.spC (.spT (.lf 9250047 9250047) (.lf 11656576 11656576)) (.spT (.lf 9236375 9236375) (.lf 11643694 11643694))) (.spC (.spT (.lf 14063106 14063106) (.lf 15232182 15300014)) (.spT (.lf 14051012 14051012) (.lf 15217307 15285139))))) (.spC (.spT (.lf 20094712 20094712) (.lf 24905403 24905403)) (.spT (.lf 20074362 20074362) (.lf 24888210 24888210)))) (.spT (.spC (.spT (.spC (.spT (.lf 9222760 9222760) (.lf 11630866 11630866)) (.spT (.lf 9209199 9209199) (.lf 11618092 11618092))) (.spC (.spT (.lf 14038972 14038972) (.lf 15209865 15277724)) (.spT (.lf 14026986 14026986) (.lf 15195019 15262878)))) (.spT (.spC (.spT (.lf 9195693 9195693) (.lf 11605373 11605373)) (.spT (.lf 9182242 9182242) (.lf 11592708 11592708))) (.spC (.spT (.lf 14015053 14015053) (.lf 15187611 15255435)) (.spT (.lf 14003173 14003173) (.lf 15172794 15240618))))) (.spC (.spT (.lf 20054222 20054222) (.lf 24871221 24871221)) (.spT (.lf 20034288 20034288) (.lf 24854434 24854434))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9168845 9168845) (.lf 11580095 11580095)) (.spT (.lf 9155501 9155501) (.lf 11567536 11567536))) (.spC (.spT (.lf 13991346 13991346) (.lf 15161500 15229447)) (.spT (.lf 13979571 13979571) (.lf 15154104 15222051)))) (.spT (.spC (.spT (.lf 9142212 9142212) (.lf 11555030 11555030)) (.spT (.lf 9128975 9128975) (.lf 11542576 11542576))) (.spC (.spT (.lf 13967849 13967849) (.lf 15142075 15209976)) (.spT (.lf 13956178 13956178) (.lf 15127288 15195189))))) (.spC (.spT (.lf 20014559 20014559) (.lf 24837845 24837845)) (.spT (.lf 19995032 19995032) (.lf 24821452 24821452)))) (.spT (.spC (.spT (.spC (.spT (.lf 9115791 9115791) (.lf 11530175 11530175)) (.spT (.lf 9102660 9102660) (.lf 11517825 11517825))) (.spC (.spT (.lf 13944558 13944558) (.lf 15115922 15183908)) (.spT (.lf 13932990 13932990) (.lf 15108541 15176527)))) (.spT (.spC (.spT (.lf 9089581 9089581) (.lf 11505527 11505527)) (.spT (.lf 9076554 9076554) (.lf 11493280 11493280))) (.spC (.spT (.lf 13921473 13921473) (.lf 15093880 15161832)) (.spT (.lf 13910006 13910006) (.lf 15086513 15154466))))) (.spC (.spT (.lf 19975704 19975704) (.lf 24805253 24805253)) (.spT (.lf 19956573 19956573) (.lf 24789245 24789245)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9063578 9063578) (.lf 11481084 11481084)) (.spT (.lf 9050654 9050654) (.lf 11468938 11468938))) (.spC (.spT (.lf 13898589 13898589) (.lf 15071769 15139806)) (.spT (.lf 13887222 13887222) (.lf 15064417 15132454)))) (.spT (.spC (.spT (.lf 9037781 9037781) (.lf 11456843 11456843)) (.spT (.lf 9024958 9024958) (.lf 11444798 11444798))) (.spC (.spT (.lf 13875905 13875905) (.lf 15052404 15120395)) (.spT (.lf 13864637 13864637) (.lf 15037704 15105695))))) (.spC (.spT (.lf 19937637 19937637) (.lf 24773426 24773426)) (.spT (.lf 19918892 19918892) (.lf 24757794 24757794)))) (.spT (.spC (.spT (.spC (.spT (.lf 9012186 9012186) (.lf 11432802 11432802)) (.spT (.lf 8999464 8999464) (.lf 11420856 11420856))) (.spC (.spT (.lf 13853419 13853419) (.lf 15030372 15093676)) (.spT (.lf 13842248 13842248) (.lf 15023037 15086340)))) (.spT (.spC (.spT (.lf 8986792 8986792) (.lf 11408959 11408959)) (.spT (.lf 8974169 8974169) (.lf 11397111 11397111))) (.spC (.spT (.lf 13831127 13831127) (.lf 15008377 15071662)) (.spT (.lf 13820053 13820053) (.lf 15001052 15064337))))) (.spC (.spT (.lf 19900338 19900338) (.lf 24742346 24742346)) (.spT (.lf 19881971 19881971) (.lf 24727080 24727080))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8961596 8961596) (.lf 11385312 11385312)) (.spT (.lf 8949071 8949071) (.lf 11373561 11373561))) (.spC (.spT (.lf 13809028 13809028) (.lf 14986420 15049981)) (.spT (.lf 13798050 13798050) (.lf 14979110 15042670)))) (.spT (.spC (.spT (.lf 8936596 8936596) (.lf 11361857 11361857)) (.spT (.lf 8924168 8924168) (.lf 11350202 11350202))) (.spC (.spT (.lf 13787119 13787119) (.lf 14964446 15030595)) (.spT (.lf 13776235 13776235) (.lf 14957150 15023298))))) (.spC (.spT (.lf 19863789 19863789) (.lf 24711994 24711994)) (.spT (.lf 19845790 19845790) (.lf 24697086 24697086)))) (.spT (.spC (.spT (.spC (.spT (.lf 8911789 8911789) (.lf 11338593 11338593)) (.spT (.lf 8899457 8899457) (.lf 11327032 11327032))) (.spC (.spT (.lf 13765398 13765398) (.lf 14945888 15009276)) (.spT (.lf 13754608 13754608) (.lf 14938604 15001993)))) (.spT (.spC (.spT (.lf 8887173 8887173) (.lf 11315518 11315518)) (.spT (.lf 8874936 8874936) (.lf 11304051 11304051))) (.spC (.spT (.lf 13743863 13743863) (.lf 14923995 14987359)) (.spT (.lf 13733165 13733165) (.lf 14916725 14980089))))) (.spC (.spT (.lf 19827972 19827972) (.lf 24682353 24682353)) (.spT (.lf 19810333 19810333) (.lf 24667793 24667793)))))) = true) :=
  ⟨c4_B0a_sub_50, c4_B0a_sub_51⟩
