-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P05_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:08:44.624943+00:00
-- url     : https://prove2.me/submissions/be9e0215-0885-43c7-a6b6-70e97bd597c6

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_100_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12562555 12562555) (.lf 13231345 14314078)) (.spT (.lf 12553445 12553445) (.lf 13218449 14301182))) (.lf 19094247 19094247)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_100_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12544360 12544360) (.lf 13212020 14293843)) (.spT (.lf 12535302 12535302) (.lf 13205581 14287404))) (.lf 19078259 19078259)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_100_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24323248 24323248) (.lf 25680539 27815046)) (.spT (.lf 24309003 24309003) (.lf 25668030 27790029))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_100_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12526269 12526269) (.lf 13199124 14272681)) (.spT (.lf 12517261 12517261) (.lf 13186259 14266248))) (.lf 19062387 19062387)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_100_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12508278 12508278) (.lf 13179827 14253588)) (.spT (.lf 12499321 12499321) (.lf 13173401 14247162))) (.lf 19046633 19046633)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_100_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24294888 24294888) (.lf 25648653 27779471)) (.spT (.lf 24280901 24280901) (.lf 25648653 27766935))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_100_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12490389 12490389) (.lf 13160545 14232669)) (.spT (.lf 12481482 12481482) (.lf 13160545 14232669))) (.lf 19030993 19030993)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_100_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12472601 12472601) (.lf 13147706 14218810)) (.spT (.lf 12463744 12463744) (.lf 13141292 14205983))) (.lf 19015469 19015469)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_100_p8 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24267042 24267042) (.lf 25636159 27756259)) (.spT (.lf 24253309 24253309) (.lf 25623642 27731223))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_100_p9 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12454911 12454911) (.lf 13141286 14196415)) (.spT (.lf 12446104 12446104) (.lf 13128465 14190005))) (.lf 19000058 19000058)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_100_p10 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12437321 12437321) (.lf 13125182 14183732)) (.spT (.lf 12428563 12428563) (.lf 13112315 14170864))) (.lf 18984761 18984761)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_100_p11 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24239702 24239702) (.lf 25611136 27720745)) (.spT (.lf 24226219 24226219) (.lf 25598631 27695735))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_100 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12562555 12562555) (.lf 13231345 14314078)) (.spT (.lf 12553445 12553445) (.lf 13218449 14301182))) (.lf 19094247 19094247)) (.spT (.spC (.spT (.lf 12544360 12544360) (.lf 13212020 14293843)) (.spT (.lf 12535302 12535302) (.lf 13205581 14287404))) (.lf 19078259 19078259))) (.spC (.spT (.lf 24323248 24323248) (.lf 25680539 27815046)) (.spT (.lf 24309003 24309003) (.lf 25668030 27790029)))) (.spT (.spC (.spT (.spC (.spT (.lf 12526269 12526269) (.lf 13199124 14272681)) (.spT (.lf 12517261 12517261) (.lf 13186259 14266248))) (.lf 19062387 19062387)) (.spT (.spC (.spT (.lf 12508278 12508278) (.lf 13179827 14253588)) (.spT (.lf 12499321 12499321) (.lf 13173401 14247162))) (.lf 19046633 19046633))) (.spC (.spT (.lf 24294888 24294888) (.lf 25648653 27779471)) (.spT (.lf 24280901 24280901) (.lf 25648653 27766935))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12490389 12490389) (.lf 13160545 14232669)) (.spT (.lf 12481482 12481482) (.lf 13160545 14232669))) (.lf 19030993 19030993)) (.spT (.spC (.spT (.lf 12472601 12472601) (.lf 13147706 14218810)) (.spT (.lf 12463744 12463744) (.lf 13141292 14205983))) (.lf 19015469 19015469))) (.spC (.spT (.lf 24267042 24267042) (.lf 25636159 27756259)) (.spT (.lf 24253309 24253309) (.lf 25623642 27731223)))) (.spT (.spC (.spT (.spC (.spT (.lf 12454911 12454911) (.lf 13141286 14196415)) (.spT (.lf 12446104 12446104) (.lf 13128465 14190005))) (.lf 19000058 19000058)) (.spT (.spC (.spT (.lf 12437321 12437321) (.lf 13125182 14183732)) (.spT (.lf 12428563 12428563) (.lf 13112315 14170864))) (.lf 18984761 18984761))) (.spC (.spT (.lf 24239702 24239702) (.lf 25611136 27720745)) (.spT (.lf 24226219 24226219) (.lf 25598631 27695735)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩) (by decide +kernel) c4_B2a_sub_100_p0 c4_B2a_sub_100_p1) c4_B2a_sub_100_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩) (by decide +kernel) c4_B2a_sub_100_p3 c4_B2a_sub_100_p4) c4_B2a_sub_100_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩) (by decide +kernel) c4_B2a_sub_100_p6 c4_B2a_sub_100_p7) c4_B2a_sub_100_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩) (by decide +kernel) c4_B2a_sub_100_p9 c4_B2a_sub_100_p10) c4_B2a_sub_100_p11)))

private theorem c4_B2a_sub_101_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40193759 40193759) (.lf 42684190 47378511)) (.spT (.lf 40109585 40109585) (.lf 42621695 47295185))) (.spC (.spT (.lf 40027207 40027207) (.lf 42538581 47170458)) (.spT (.lf 39946586 39946586) (.lf 42476300 47087416)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_101_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39867685 39867685) (.lf 42413946 46983581)) (.spT (.lf 39790466 39790466) (.lf 42351877 46900822))) (.spC (.spT (.lf 39714895 39714895) (.lf 42269299 46797615)) (.spT (.lf 39640937 39640937) (.lf 42228041 46715099)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_101_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39568559 39568559) (.lf 42166832 46633459)) (.spT (.lf 39497727 39497727) (.lf 42105124 46551182))) (.spC (.spT (.lf 39428410 39428410) (.lf 42043467 46468965)) (.spT (.lf 39360578 39360578) (.lf 41981910 46386889)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_101_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39294200 39294200) (.lf 41940931 46304933)) (.spT (.lf 39229247 39229247) (.lf 41879554 46223097))) (.spC (.spT (.lf 39165692 39165692) (.lf 41838686 46161829)) (.spT (.lf 39103507 39103507) (.lf 41777459 46080193)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_101_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39042665 39042665) (.lf 41737659 46000182)) (.spT (.lf 38983140 38983140) (.lf 41696920 45939073))) (.spC (.spT (.lf 38924907 38924907) (.lf 41635860 45857683)) (.spT (.lf 38867942 38867942) (.lf 41595220 45796723)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_101_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38812219 38812219) (.lf 41554530 45735613)) (.spT (.lf 38757717 38757717) (.lf 41513989 45674802))) (.spC (.spT (.lf 38704413 38704413) (.lf 41473477 45614050)) (.spT (.lf 38652284 38652284) (.lf 41432996 45553327)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_101_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38601309 38601309) (.lf 41392651 45492701)) (.spT (.lf 38551466 38551466) (.lf 41352248 45432097))) (.spC (.spT (.lf 38502737 38502737) (.lf 41311875 45371493)) (.spT (.lf 38455100 38455100) (.lf 41271531 45310978)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_101_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38408536 38408536) (.lf 41251399 45250580)) (.spT (.lf 38363027 38363027) (.lf 41211134 45190183))) (.spC (.spT (.lf 38318554 38318554) (.lf 41170908 45149937)) (.spT (.lf 38275099 38275099) (.lf 41150815 45089658)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_101 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40193759 40193759) (.lf 42684190 47378511)) (.spT (.lf 40109585 40109585) (.lf 42621695 47295185))) (.spC (.spT (.lf 40027207 40027207) (.lf 42538581 47170458)) (.spT (.lf 39946586 39946586) (.lf 42476300 47087416)))) (.spC (.spC (.spT (.lf 39867685 39867685) (.lf 42413946 46983581)) (.spT (.lf 39790466 39790466) (.lf 42351877 46900822))) (.spC (.spT (.lf 39714895 39714895) (.lf 42269299 46797615)) (.spT (.lf 39640937 39640937) (.lf 42228041 46715099))))) (.spC (.spC (.spC (.spT (.lf 39568559 39568559) (.lf 42166832 46633459)) (.spT (.lf 39497727 39497727) (.lf 42105124 46551182))) (.spC (.spT (.lf 39428410 39428410) (.lf 42043467 46468965)) (.spT (.lf 39360578 39360578) (.lf 41981910 46386889)))) (.spC (.spC (.spT (.lf 39294200 39294200) (.lf 41940931 46304933)) (.spT (.lf 39229247 39229247) (.lf 41879554 46223097))) (.spC (.spT (.lf 39165692 39165692) (.lf 41838686 46161829)) (.spT (.lf 39103507 39103507) (.lf 41777459 46080193)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39042665 39042665) (.lf 41737659 46000182)) (.spT (.lf 38983140 38983140) (.lf 41696920 45939073))) (.spC (.spT (.lf 38924907 38924907) (.lf 41635860 45857683)) (.spT (.lf 38867942 38867942) (.lf 41595220 45796723)))) (.spC (.spC (.spT (.lf 38812219 38812219) (.lf 41554530 45735613)) (.spT (.lf 38757717 38757717) (.lf 41513989 45674802))) (.spC (.spT (.lf 38704413 38704413) (.lf 41473477 45614050)) (.spT (.lf 38652284 38652284) (.lf 41432996 45553327))))) (.spC (.spC (.spC (.spT (.lf 38601309 38601309) (.lf 41392651 45492701)) (.spT (.lf 38551466 38551466) (.lf 41352248 45432097))) (.spC (.spT (.lf 38502737 38502737) (.lf 41311875 45371493)) (.spT (.lf 38455100 38455100) (.lf 41271531 45310978)))) (.spC (.spC (.spT (.lf 38408536 38408536) (.lf 41251399 45250580)) (.spT (.lf 38363027 38363027) (.lf 41211134 45190183))) (.spC (.spT (.lf 38318554 38318554) (.lf 41170908 45149937)) (.spT (.lf 38275099 38275099) (.lf 41150815 45089658))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B2a_sub_101_p0 c4_B2a_sub_101_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B2a_sub_101_p2 c4_B2a_sub_101_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B2a_sub_101_p4 c4_B2a_sub_101_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B2a_sub_101_p6 c4_B2a_sub_101_p7)))

private theorem c4_B2a_sub_102_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38232644 38232644) (.lf 41115213 45035362)) (.spT (.lf 38191173 38191173) (.lf 41075081 44995230))) (.spC (.spT (.lf 38150669 38150669) (.lf 41055015 44955108)) (.spT (.lf 38111116 38111116) (.lf 41034978 44894998)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_102_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38072497 38072497) (.lf 40994983 44855042)) (.spT (.lf 38034798 38034798) (.lf 40974966 44815008))) (.spC (.spT (.lf 37998002 37998002) (.lf 40954978 44755006)) (.spT (.lf 37962097 37962097) (.lf 40915003 44715030)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_102_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37927066 37927066) (.lf 40895034 44675074)) (.spT (.lf 37892896 37892896) (.lf 40875066 44635137))) (.spC (.spT (.lf 37859574 37859574) (.lf 40855098 44595210)) (.spT (.lf 37827086 37827086) (.lf 40835159 44555332)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_102_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37795419 37795419) (.lf 40815239 44515435)) (.spT (.lf 37764559 37764559) (.lf 40795319 44475596))) (.spC (.spT (.lf 37734496 37734496) (.lf 40775400 44455666)) (.spT (.lf 37705215 37705215) (.lf 40755490 44415846)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_102_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37676706 37676706) (.lf 40735793 44376316)) (.spT (.lf 37648958 37648958) (.lf 40715902 44336535))) (.spC (.spT (.lf 37621957 37621957) (.lf 40715902 44316655)) (.spT (.lf 37595694 37595694) (.lf 40696031 44276912)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_102_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37570157 37570157) (.lf 40676179 44237219)) (.spT (.lf 37545336 37545336) (.lf 40656318 44217357))) (.spC (.spT (.lf 37521221 37521221) (.lf 40656328 44197515)) (.spT (.lf 37497801 37497801) (.lf 40636476 44157812)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_102_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37475066 37475066) (.lf 40636476 44137989)) (.spT (.lf 37453006 37453006) (.lf 40616644 44098324))) (.spC (.spT (.lf 37431613 37431613) (.lf 40596811 44078482)) (.spT (.lf 37410876 37410876) (.lf 40596811 44058660)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_102_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37390787 37390787) (.lf 40596811 44038837)) (.spT (.lf 37371337 37371337) (.lf 40576998 43999211))) (.spC (.spT (.lf 37352516 37352516) (.lf 40576998 43979398)) (.spT (.lf 37334317 37334317) (.lf 40557185 43959585)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_102 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38232644 38232644) (.lf 41115213 45035362)) (.spT (.lf 38191173 38191173) (.lf 41075081 44995230))) (.spC (.spT (.lf 38150669 38150669) (.lf 41055015 44955108)) (.spT (.lf 38111116 38111116) (.lf 41034978 44894998)))) (.spC (.spC (.spT (.lf 38072497 38072497) (.lf 40994983 44855042)) (.spT (.lf 38034798 38034798) (.lf 40974966 44815008))) (.spC (.spT (.lf 37998002 37998002) (.lf 40954978 44755006)) (.spT (.lf 37962097 37962097) (.lf 40915003 44715030))))) (.spC (.spC (.spC (.spT (.lf 37927066 37927066) (.lf 40895034 44675074)) (.spT (.lf 37892896 37892896) (.lf 40875066 44635137))) (.spC (.spT (.lf 37859574 37859574) (.lf 40855098 44595210)) (.spT (.lf 37827086 37827086) (.lf 40835159 44555332)))) (.spC (.spC (.spT (.lf 37795419 37795419) (.lf 40815239 44515435)) (.spT (.lf 37764559 37764559) (.lf 40795319 44475596))) (.spC (.spT (.lf 37734496 37734496) (.lf 40775400 44455666)) (.spT (.lf 37705215 37705215) (.lf 40755490 44415846)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37676706 37676706) (.lf 40735793 44376316)) (.spT (.lf 37648958 37648958) (.lf 40715902 44336535))) (.spC (.spT (.lf 37621957 37621957) (.lf 40715902 44316655)) (.spT (.lf 37595694 37595694) (.lf 40696031 44276912)))) (.spC (.spC (.spT (.lf 37570157 37570157) (.lf 40676179 44237219)) (.spT (.lf 37545336 37545336) (.lf 40656318 44217357))) (.spC (.spT (.lf 37521221 37521221) (.lf 40656328 44197515)) (.spT (.lf 37497801 37497801) (.lf 40636476 44157812))))) (.spC (.spC (.spC (.spT (.lf 37475066 37475066) (.lf 40636476 44137989)) (.spT (.lf 37453006 37453006) (.lf 40616644 44098324))) (.spC (.spT (.lf 37431613 37431613) (.lf 40596811 44078482)) (.spT (.lf 37410876 37410876) (.lf 40596811 44058660)))) (.spC (.spC (.spT (.lf 37390787 37390787) (.lf 40596811 44038837)) (.spT (.lf 37371337 37371337) (.lf 40576998 43999211))) (.spC (.spT (.lf 37352516 37352516) (.lf 40576998 43979398)) (.spT (.lf 37334317 37334317) (.lf 40557185 43959585))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B2a_sub_102_p0 c4_B2a_sub_102_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B2a_sub_102_p2 c4_B2a_sub_102_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B2a_sub_102_p4 c4_B2a_sub_102_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B2a_sub_102_p6 c4_B2a_sub_102_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12562555 12562555) (.lf 13231345 14314078)) (.spT (.lf 12553445 12553445) (.lf 13218449 14301182))) (.lf 19094247 19094247)) (.spT (.spC (.spT (.lf 12544360 12544360) (.lf 13212020 14293843)) (.spT (.lf 12535302 12535302) (.lf 13205581 14287404))) (.lf 19078259 19078259))) (.spC (.spT (.lf 24323248 24323248) (.lf 25680539 27815046)) (.spT (.lf 24309003 24309003) (.lf 25668030 27790029)))) (.spT (.spC (.spT (.spC (.spT (.lf 12526269 12526269) (.lf 13199124 14272681)) (.spT (.lf 12517261 12517261) (.lf 13186259 14266248))) (.lf 19062387 19062387)) (.spT (.spC (.spT (.lf 12508278 12508278) (.lf 13179827 14253588)) (.spT (.lf 12499321 12499321) (.lf 13173401 14247162))) (.lf 19046633 19046633))) (.spC (.spT (.lf 24294888 24294888) (.lf 25648653 27779471)) (.spT (.lf 24280901 24280901) (.lf 25648653 27766935))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12490389 12490389) (.lf 13160545 14232669)) (.spT (.lf 12481482 12481482) (.lf 13160545 14232669))) (.lf 19030993 19030993)) (.spT (.spC (.spT (.lf 12472601 12472601) (.lf 13147706 14218810)) (.spT (.lf 12463744 12463744) (.lf 13141292 14205983))) (.lf 19015469 19015469))) (.spC (.spT (.lf 24267042 24267042) (.lf 25636159 27756259)) (.spT (.lf 24253309 24253309) (.lf 25623642 27731223)))) (.spT (.spC (.spT (.spC (.spT (.lf 12454911 12454911) (.lf 13141286 14196415)) (.spT (.lf 12446104 12446104) (.lf 13128465 14190005))) (.lf 19000058 19000058)) (.spT (.spC (.spT (.lf 12437321 12437321) (.lf 13125182 14183732)) (.spT (.lf 12428563 12428563) (.lf 13112315 14170864))) (.lf 18984761 18984761))) (.spC (.spT (.lf 24239702 24239702) (.lf 25611136 27720745)) (.spT (.lf 24226219 24226219) (.lf 25598631 27695735)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40193759 40193759) (.lf 42684190 47378511)) (.spT (.lf 40109585 40109585) (.lf 42621695 47295185))) (.spC (.spT (.lf 40027207 40027207) (.lf 42538581 47170458)) (.spT (.lf 39946586 39946586) (.lf 42476300 47087416)))) (.spC (.spC (.spT (.lf 39867685 39867685) (.lf 42413946 46983581)) (.spT (.lf 39790466 39790466) (.lf 42351877 46900822))) (.spC (.spT (.lf 39714895 39714895) (.lf 42269299 46797615)) (.spT (.lf 39640937 39640937) (.lf 42228041 46715099))))) (.spC (.spC (.spC (.spT (.lf 39568559 39568559) (.lf 42166832 46633459)) (.spT (.lf 39497727 39497727) (.lf 42105124 46551182))) (.spC (.spT (.lf 39428410 39428410) (.lf 42043467 46468965)) (.spT (.lf 39360578 39360578) (.lf 41981910 46386889)))) (.spC (.spC (.spT (.lf 39294200 39294200) (.lf 41940931 46304933)) (.spT (.lf 39229247 39229247) (.lf 41879554 46223097))) (.spC (.spT (.lf 39165692 39165692) (.lf 41838686 46161829)) (.spT (.lf 39103507 39103507) (.lf 41777459 46080193)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39042665 39042665) (.lf 41737659 46000182)) (.spT (.lf 38983140 38983140) (.lf 41696920 45939073))) (.spC (.spT (.lf 38924907 38924907) (.lf 41635860 45857683)) (.spT (.lf 38867942 38867942) (.lf 41595220 45796723)))) (.spC (.spC (.spT (.lf 38812219 38812219) (.lf 41554530 45735613)) (.spT (.lf 38757717 38757717) (.lf 41513989 45674802))) (.spC (.spT (.lf 38704413 38704413) (.lf 41473477 45614050)) (.spT (.lf 38652284 38652284) (.lf 41432996 45553327))))) (.spC (.spC (.spC (.spT (.lf 38601309 38601309) (.lf 41392651 45492701)) (.spT (.lf 38551466 38551466) (.lf 41352248 45432097))) (.spC (.spT (.lf 38502737 38502737) (.lf 41311875 45371493)) (.spT (.lf 38455100 38455100) (.lf 41271531 45310978)))) (.spC (.spC (.spT (.lf 38408536 38408536) (.lf 41251399 45250580)) (.spT (.lf 38363027 38363027) (.lf 41211134 45190183))) (.spC (.spT (.lf 38318554 38318554) (.lf 41170908 45149937)) (.spT (.lf 38275099 38275099) (.lf 41150815 45089658))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38232644 38232644) (.lf 41115213 45035362)) (.spT (.lf 38191173 38191173) (.lf 41075081 44995230))) (.spC (.spT (.lf 38150669 38150669) (.lf 41055015 44955108)) (.spT (.lf 38111116 38111116) (.lf 41034978 44894998)))) (.spC (.spC (.spT (.lf 38072497 38072497) (.lf 40994983 44855042)) (.spT (.lf 38034798 38034798) (.lf 40974966 44815008))) (.spC (.spT (.lf 37998002 37998002) (.lf 40954978 44755006)) (.spT (.lf 37962097 37962097) (.lf 40915003 44715030))))) (.spC (.spC (.spC (.spT (.lf 37927066 37927066) (.lf 40895034 44675074)) (.spT (.lf 37892896 37892896) (.lf 40875066 44635137))) (.spC (.spT (.lf 37859574 37859574) (.lf 40855098 44595210)) (.spT (.lf 37827086 37827086) (.lf 40835159 44555332)))) (.spC (.spC (.spT (.lf 37795419 37795419) (.lf 40815239 44515435)) (.spT (.lf 37764559 37764559) (.lf 40795319 44475596))) (.spC (.spT (.lf 37734496 37734496) (.lf 40775400 44455666)) (.spT (.lf 37705215 37705215) (.lf 40755490 44415846)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37676706 37676706) (.lf 40735793 44376316)) (.spT (.lf 37648958 37648958) (.lf 40715902 44336535))) (.spC (.spT (.lf 37621957 37621957) (.lf 40715902 44316655)) (.spT (.lf 37595694 37595694) (.lf 40696031 44276912)))) (.spC (.spC (.spT (.lf 37570157 37570157) (.lf 40676179 44237219)) (.spT (.lf 37545336 37545336) (.lf 40656318 44217357))) (.spC (.spT (.lf 37521221 37521221) (.lf 40656328 44197515)) (.spT (.lf 37497801 37497801) (.lf 40636476 44157812))))) (.spC (.spC (.spC (.spT (.lf 37475066 37475066) (.lf 40636476 44137989)) (.spT (.lf 37453006 37453006) (.lf 40616644 44098324))) (.spC (.spT (.lf 37431613 37431613) (.lf 40596811 44078482)) (.spT (.lf 37410876 37410876) (.lf 40596811 44058660)))) (.spC (.spC (.spT (.lf 37390787 37390787) (.lf 40596811 44038837)) (.spT (.lf 37371337 37371337) (.lf 40576998 43999211))) (.spC (.spT (.lf 37352516 37352516) (.lf 40576998 43979398)) (.spT (.lf 37334317 37334317) (.lf 40557185 43959585))))))) = true) :=
  ⟨c4_B2a_sub_100, c4_B2a_sub_101, c4_B2a_sub_102⟩
