-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:42:40.014436+00:00
-- url     : https://prove2.me/submissions/9d63acf8-88a2-43af-95ad-52d477c7b7f1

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

private theorem c4_B0d_sub_56_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spC (.spT (.lf 16575658 16575658) (.lf 21498029 21498029)) (.spT (.lf 16531132 16531132) (.lf 21456659 21456659))) (.spT (.lf 16464980 16464980) (.lf 21395230 21395230))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_56_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 26420399 26420399) (.lf 28181347 29578711)) (.spT (.lf 26382186 26382186) (.lf 28140106 29537470))) (.spT (.lf 26325481 26325481) (.lf 28071371 29482482))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_56_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16377943 16377943) (.lf 21314473 21314473)) (.spT (.lf 16292213 16292213) (.lf 21235000 21235000))) (.spC (.spT (.lf 26251003 26251003) (.lf 28025108 29403595)) (.spT (.lf 26177788 26177788) (.lf 27942842 29321329)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_56_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16207760 16207760) (.lf 21156783 21156783)) (.spT (.lf 16124557 16124557) (.lf 21079794 21079794))) (.spC (.spT (.lf 26105806 26105806) (.lf 27888821 29265384)) (.spT (.lf 26035030 26035030) (.lf 27820734 29183678)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_56_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16042575 16042575) (.lf 21004005 21004005)) (.spT (.lf 15961788 15961788) (.lf 20929390 20929390))) (.spC (.spT (.lf 25965434 25965434) (.lf 27780040 29105572)) (.spT (.lf 25896991 25896991) (.lf 27698812 29051420)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_56_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15523929 16227097) (.lf 20855924 20855924)) (.spT (.lf 15428618 16123605) (.lf 20783581 20783581))) (.spC (.spT (.lf 25829676 25829676) (.lf 27625792 28977270)) (.spT (.lf 25763464 25763464) (.lf 27571783 28923261)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_56_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15368438 16051989) (.lf 20712338 20712338)) (.spT (.spC (.lf 15308522 15992615) (.lf 15308522 15992615)) (.lf 20642172 20642172))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_56_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25698332 25698332) (.lf 27523268 28853660)) (.spT (.lf 25634256 25634256) (.lf 27456367 28800139))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_56_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15248868 15926323) (.lf 15248868 15926323)) (.lf 20573059 20573059)) (.spT (.spC (.lf 15189302 15858671) (.lf 15189302 15858671)) (.lf 20504977 20504977))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_56_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25571214 25571214) (.lf 27410698 28718117)) (.spT (.lf 25509184 25509184) (.lf 27343973 28664736))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_56_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15060095 15765782) (.lf 15060095 15765782)) (.lf 20437905 20437905)) (.spT (.spC (.lf 15001439 15698994) (.lf 14994114 15677019)) (.lf 20371822 20371822))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_56_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25448144 25448144) (.lf 27284941 28604200)) (.spT (.lf 25388074 25388074) (.lf 27231703 28537651))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_56 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16575658 16575658) (.lf 21498029 21498029)) (.spT (.lf 16531132 16531132) (.lf 21456659 21456659))) (.spT (.lf 16464980 16464980) (.lf 21395230 21395230))) (.spC (.spC (.spT (.lf 26420399 26420399) (.lf 28181347 29578711)) (.spT (.lf 26382186 26382186) (.lf 28140106 29537470))) (.spT (.lf 26325481 26325481) (.lf 28071371 29482482)))) (.spT (.spC (.spT (.lf 16377943 16377943) (.lf 21314473 21314473)) (.spT (.lf 16292213 16292213) (.lf 21235000 21235000))) (.spC (.spT (.lf 26251003 26251003) (.lf 28025108 29403595)) (.spT (.lf 26177788 26177788) (.lf 27942842 29321329))))) (.spC (.spT (.spC (.spT (.lf 16207760 16207760) (.lf 21156783 21156783)) (.spT (.lf 16124557 16124557) (.lf 21079794 21079794))) (.spC (.spT (.lf 26105806 26105806) (.lf 27888821 29265384)) (.spT (.lf 26035030 26035030) (.lf 27820734 29183678)))) (.spT (.spC (.spT (.lf 16042575 16042575) (.lf 21004005 21004005)) (.spT (.lf 15961788 15961788) (.lf 20929390 20929390))) (.spC (.spT (.lf 25965434 25965434) (.lf 27780040 29105572)) (.spT (.lf 25896991 25896991) (.lf 27698812 29051420)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15523929 16227097) (.lf 20855924 20855924)) (.spT (.lf 15428618 16123605) (.lf 20783581 20783581))) (.spC (.spT (.lf 25829676 25829676) (.lf 27625792 28977270)) (.spT (.lf 25763464 25763464) (.lf 27571783 28923261)))) (.spT (.spC (.spT (.lf 15368438 16051989) (.lf 20712338 20712338)) (.spT (.spC (.lf 15308522 15992615) (.lf 15308522 15992615)) (.lf 20642172 20642172))) (.spC (.spT (.lf 25698332 25698332) (.lf 27523268 28853660)) (.spT (.lf 25634256 25634256) (.lf 27456367 28800139))))) (.spC (.spT (.spC (.spT (.spC (.lf 15248868 15926323) (.lf 15248868 15926323)) (.lf 20573059 20573059)) (.spT (.spC (.lf 15189302 15858671) (.lf 15189302 15858671)) (.lf 20504977 20504977))) (.spC (.spT (.lf 25571214 25571214) (.lf 27410698 28718117)) (.spT (.lf 25509184 25509184) (.lf 27343973 28664736)))) (.spT (.spC (.spT (.spC (.lf 15060095 15765782) (.lf 15060095 15765782)) (.lf 20437905 20437905)) (.spT (.spC (.lf 15001439 15698994) (.lf 14994114 15677019)) (.lf 20371822 20371822))) (.spC (.spT (.lf 25448144 25448144) (.lf 27284941 28604200)) (.spT (.lf 25388074 25388074) (.lf 27231703 28537651))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_56_p0 c4_B0d_sub_56_p1) c4_B0d_sub_56_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩) (by decide +kernel) c4_B0d_sub_56_p3 c4_B0d_sub_56_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩) (by decide +kernel) c4_B0d_sub_56_p5 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_56_p6 c4_B0d_sub_56_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_56_p8 c4_B0d_sub_56_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_56_p10 c4_B0d_sub_56_p11))))

private theorem c4_B0d_sub_57_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14944310 15605111) (.spT (.lf 14010901 14010901) (.lf 14922419 15597814))) (.lf 20306708 20306708)) (.spT (.spC (.lf 14859382 15546005) (.spT (.lf 13939506 13939506) (.lf 14859382 15531494))) (.lf 20242543 20242543))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_57_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25328954 25328954) (.lf 27180982 28477596)) (.spT (.lf 25270764 25270764) (.lf 27127998 28424612))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_57_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423210509809630089052282943438848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13904165 13904165) (.lf 14825983 15490121)) (.spT (.lf 13869059 13869059) (.lf 14796997 15461136))) (.lf 20179307 20179307)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_57_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210509809630089052282943438848, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13834185 13834185) (.lf 14758592 15423133)) (.spT (.lf 13799540 13799540) (.lf 14729851 15387207))) (.lf 20116982 20116982)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_57_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25213486 25213486) (.lf 27082320 28369214)) (.spT (.lf 25157100 25157100) (.lf 27029425 28316319))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_57_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210548495256316720416534036480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13765124 13765124) (.lf 14686401 15352837)) (.spT (.lf 13730933 13730933) (.lf 14657772 15317051))) (.lf 20055549 20055549)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_57_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210548495256316720416534036480, 0, true⟩ ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13696964 13696964) (.lf 14629144 15286349)) (.spT (.lf 13663217 13663217) (.lf 14593463 15250669))) (.lf 19994992 19994992)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_57_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25101589 25101589) (.lf 26976063 28261435)) (.spT (.lf 25046935 25046935) (.lf 26923478 28208850))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_57_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423210587180882544388550124634112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13629689 13629689) (.lf 14562765 15216556)) (.spT (.lf 13596377 13596377) (.lf 14527229 15181020))) (.lf 19935292 19935292)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_57_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210587180882544388550124634112, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13563280 13563280) (.lf 14496220 15153076)) (.spT (.lf 13530396 13530396) (.lf 14468018 15117823))) (.lf 19876433 19876433)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_57_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24993121 24993121) (.lf 26878024 28160362)) (.spT (.lf 24940131 24940131) (.lf 26838614 28094677))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_57 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 14944310 15605111) (.spT (.lf 14010901 14010901) (.lf 14922419 15597814))) (.lf 20306708 20306708)) (.spT (.spC (.lf 14859382 15546005) (.spT (.lf 13939506 13939506) (.lf 14859382 15531494))) (.lf 20242543 20242543))) (.spC (.spT (.lf 25328954 25328954) (.lf 27180982 28477596)) (.spT (.lf 25270764 25270764) (.lf 27127998 28424612)))) (.spT (.spC (.spT (.spC (.spT (.lf 13904165 13904165) (.lf 14825983 15490121)) (.spT (.lf 13869059 13869059) (.lf 14796997 15461136))) (.lf 20179307 20179307)) (.spT (.spC (.spT (.lf 13834185 13834185) (.lf 14758592 15423133)) (.spT (.lf 13799540 13799540) (.lf 14729851 15387207))) (.lf 20116982 20116982))) (.spC (.spT (.lf 25213486 25213486) (.lf 27082320 28369214)) (.spT (.lf 25157100 25157100) (.lf 27029425 28316319))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13765124 13765124) (.lf 14686401 15352837)) (.spT (.lf 13730933 13730933) (.lf 14657772 15317051))) (.lf 20055549 20055549)) (.spT (.spC (.spT (.lf 13696964 13696964) (.lf 14629144 15286349)) (.spT (.lf 13663217 13663217) (.lf 14593463 15250669))) (.lf 19994992 19994992))) (.spC (.spT (.lf 25101589 25101589) (.lf 26976063 28261435)) (.spT (.lf 25046935 25046935) (.lf 26923478 28208850)))) (.spT (.spC (.spT (.spC (.spT (.lf 13629689 13629689) (.lf 14562765 15216556)) (.spT (.lf 13596377 13596377) (.lf 14527229 15181020))) (.lf 19935292 19935292)) (.spT (.spC (.spT (.lf 13563280 13563280) (.lf 14496220 15153076)) (.spT (.lf 13530396 13530396) (.lf 14468018 15117823))) (.lf 19876433 19876433))) (.spC (.spT (.lf 24993121 24993121) (.lf 26878024 28160362)) (.spT (.lf 24940131 24940131) (.lf 26838614 28094677)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_57_p0 c4_B0d_sub_57_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210509809630089052282943438848, 0, true⟩) (by decide +kernel) c4_B0d_sub_57_p2 c4_B0d_sub_57_p3) c4_B0d_sub_57_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210548495256316720416534036480, 0, true⟩) (by decide +kernel) c4_B0d_sub_57_p5 c4_B0d_sub_57_p6) c4_B0d_sub_57_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210587180882544388550124634112, 0, true⟩) (by decide +kernel) c4_B0d_sub_57_p8 c4_B0d_sub_57_p9) c4_B0d_sub_57_p10)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16575658 16575658) (.lf 21498029 21498029)) (.spT (.lf 16531132 16531132) (.lf 21456659 21456659))) (.spT (.lf 16464980 16464980) (.lf 21395230 21395230))) (.spC (.spC (.spT (.lf 26420399 26420399) (.lf 28181347 29578711)) (.spT (.lf 26382186 26382186) (.lf 28140106 29537470))) (.spT (.lf 26325481 26325481) (.lf 28071371 29482482)))) (.spT (.spC (.spT (.lf 16377943 16377943) (.lf 21314473 21314473)) (.spT (.lf 16292213 16292213) (.lf 21235000 21235000))) (.spC (.spT (.lf 26251003 26251003) (.lf 28025108 29403595)) (.spT (.lf 26177788 26177788) (.lf 27942842 29321329))))) (.spC (.spT (.spC (.spT (.lf 16207760 16207760) (.lf 21156783 21156783)) (.spT (.lf 16124557 16124557) (.lf 21079794 21079794))) (.spC (.spT (.lf 26105806 26105806) (.lf 27888821 29265384)) (.spT (.lf 26035030 26035030) (.lf 27820734 29183678)))) (.spT (.spC (.spT (.lf 16042575 16042575) (.lf 21004005 21004005)) (.spT (.lf 15961788 15961788) (.lf 20929390 20929390))) (.spC (.spT (.lf 25965434 25965434) (.lf 27780040 29105572)) (.spT (.lf 25896991 25896991) (.lf 27698812 29051420)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15523929 16227097) (.lf 20855924 20855924)) (.spT (.lf 15428618 16123605) (.lf 20783581 20783581))) (.spC (.spT (.lf 25829676 25829676) (.lf 27625792 28977270)) (.spT (.lf 25763464 25763464) (.lf 27571783 28923261)))) (.spT (.spC (.spT (.lf 15368438 16051989) (.lf 20712338 20712338)) (.spT (.spC (.lf 15308522 15992615) (.lf 15308522 15992615)) (.lf 20642172 20642172))) (.spC (.spT (.lf 25698332 25698332) (.lf 27523268 28853660)) (.spT (.lf 25634256 25634256) (.lf 27456367 28800139))))) (.spC (.spT (.spC (.spT (.spC (.lf 15248868 15926323) (.lf 15248868 15926323)) (.lf 20573059 20573059)) (.spT (.spC (.lf 15189302 15858671) (.lf 15189302 15858671)) (.lf 20504977 20504977))) (.spC (.spT (.lf 25571214 25571214) (.lf 27410698 28718117)) (.spT (.lf 25509184 25509184) (.lf 27343973 28664736)))) (.spT (.spC (.spT (.spC (.lf 15060095 15765782) (.lf 15060095 15765782)) (.lf 20437905 20437905)) (.spT (.spC (.lf 15001439 15698994) (.lf 14994114 15677019)) (.lf 20371822 20371822))) (.spC (.spT (.lf 25448144 25448144) (.lf 27284941 28604200)) (.spT (.lf 25388074 25388074) (.lf 27231703 28537651))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 14944310 15605111) (.spT (.lf 14010901 14010901) (.lf 14922419 15597814))) (.lf 20306708 20306708)) (.spT (.spC (.lf 14859382 15546005) (.spT (.lf 13939506 13939506) (.lf 14859382 15531494))) (.lf 20242543 20242543))) (.spC (.spT (.lf 25328954 25328954) (.lf 27180982 28477596)) (.spT (.lf 25270764 25270764) (.lf 27127998 28424612)))) (.spT (.spC (.spT (.spC (.spT (.lf 13904165 13904165) (.lf 14825983 15490121)) (.spT (.lf 13869059 13869059) (.lf 14796997 15461136))) (.lf 20179307 20179307)) (.spT (.spC (.spT (.lf 13834185 13834185) (.lf 14758592 15423133)) (.spT (.lf 13799540 13799540) (.lf 14729851 15387207))) (.lf 20116982 20116982))) (.spC (.spT (.lf 25213486 25213486) (.lf 27082320 28369214)) (.spT (.lf 25157100 25157100) (.lf 27029425 28316319))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13765124 13765124) (.lf 14686401 15352837)) (.spT (.lf 13730933 13730933) (.lf 14657772 15317051))) (.lf 20055549 20055549)) (.spT (.spC (.spT (.lf 13696964 13696964) (.lf 14629144 15286349)) (.spT (.lf 13663217 13663217) (.lf 14593463 15250669))) (.lf 19994992 19994992))) (.spC (.spT (.lf 25101589 25101589) (.lf 26976063 28261435)) (.spT (.lf 25046935 25046935) (.lf 26923478 28208850)))) (.spT (.spC (.spT (.spC (.spT (.lf 13629689 13629689) (.lf 14562765 15216556)) (.spT (.lf 13596377 13596377) (.lf 14527229 15181020))) (.lf 19935292 19935292)) (.spT (.spC (.spT (.lf 13563280 13563280) (.lf 14496220 15153076)) (.spT (.lf 13530396 13530396) (.lf 14468018 15117823))) (.lf 19876433 19876433))) (.spC (.spT (.lf 24993121 24993121) (.lf 26878024 28160362)) (.spT (.lf 24940131 24940131) (.lf 26838614 28094677)))))) = true) :=
  ⟨c4_B0d_sub_56, c4_B0d_sub_57⟩
