-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:38:58.401624+00:00
-- url     : https://prove2.me/submissions/55037753-38f0-4288-9479-e97e4972088e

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_83_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12043409 12043409) (.lf 12923900 13736977)) (.spT (.lf 12021112 12021112) (.lf 12898731 13699224))) (.lf 18521465 18521465)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_83_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11998932 11998932) (.lf 12873563 13674878)) (.spT (.lf 11976868 11976868) (.lf 12848468 13649783))) (.lf 18471705 18471705)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_83_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23712840 23712840) (.lf 25454183 27078027)) (.spT (.lf 23658761 23658761) (.lf 25392099 27015944))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_83_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11954920 11954920) (.lf 12829611 13630609)) (.spT (.lf 11933086 11933086) (.lf 12804602 13605600))) (.lf 18422511 18422511)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_83_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11911366 11911366) (.lf 12779574 13581054)) (.spT (.lf 11889759 11889759) (.lf 12767106 13568586))) (.lf 18373874 18373874)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_83_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23605329 23605329) (.lf 25342493 26967135)) (.spT (.lf 23552535 23552535) (.lf 25280712 26905354))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_83_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11868265 11868265) (.lf 12736042 13541875)) (.spT (.lf 11846881 11846881) (.lf 12723605 13529437))) (.lf 18325786 18325786)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_83_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11825607 11825607) (.lf 12698730 13497602)) (.spT (.lf 11804443 11804443) (.lf 12673927 13479000))) (.lf 18278237 18278237)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_83_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23500367 23500367) (.lf 25234008 26854556)) (.spT (.lf 23448818 23448818) (.lf 25184747 26805295))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_83_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11783388 11783388) (.lf 12655410 13454004)) (.spT (.lf 11762440 11762440) (.lf 12630693 13429287))) (.lf 18231221 18231221)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_83_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11741600 11741600) (.lf 12612140 13416056)) (.spT (.lf 11720865 11720865) (.lf 12587482 13379070))) (.lf 18184727 18184727)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_83_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23397876 23397876) (.lf 25123291 26744647)) (.spT (.lf 23347534 23347534) (.lf 25074270 26695626))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_83 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12043409 12043409) (.lf 12923900 13736977)) (.spT (.lf 12021112 12021112) (.lf 12898731 13699224))) (.lf 18521465 18521465)) (.spT (.spC (.spT (.lf 11998932 11998932) (.lf 12873563 13674878)) (.spT (.lf 11976868 11976868) (.lf 12848468 13649783))) (.lf 18471705 18471705))) (.spC (.spT (.lf 23712840 23712840) (.lf 25454183 27078027)) (.spT (.lf 23658761 23658761) (.lf 25392099 27015944)))) (.spT (.spC (.spT (.spC (.spT (.lf 11954920 11954920) (.lf 12829611 13630609)) (.spT (.lf 11933086 11933086) (.lf 12804602 13605600))) (.lf 18422511 18422511)) (.spT (.spC (.spT (.lf 11911366 11911366) (.lf 12779574 13581054)) (.spT (.lf 11889759 11889759) (.lf 12767106 13568586))) (.lf 18373874 18373874))) (.spC (.spT (.lf 23605329 23605329) (.lf 25342493 26967135)) (.spT (.lf 23552535 23552535) (.lf 25280712 26905354))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11868265 11868265) (.lf 12736042 13541875)) (.spT (.lf 11846881 11846881) (.lf 12723605 13529437))) (.lf 18325786 18325786)) (.spT (.spC (.spT (.lf 11825607 11825607) (.lf 12698730 13497602)) (.spT (.lf 11804443 11804443) (.lf 12673927 13479000))) (.lf 18278237 18278237))) (.spC (.spT (.lf 23500367 23500367) (.lf 25234008 26854556)) (.spT (.lf 23448818 23448818) (.lf 25184747 26805295)))) (.spT (.spC (.spT (.spC (.spT (.lf 11783388 11783388) (.lf 12655410 13454004)) (.spT (.lf 11762440 11762440) (.lf 12630693 13429287))) (.lf 18231221 18231221)) (.spT (.spC (.spT (.lf 11741600 11741600) (.lf 12612140 13416056)) (.spT (.lf 11720865 11720865) (.lf 12587482 13379070))) (.lf 18184727 18184727))) (.spC (.spT (.lf 23397876 23397876) (.lf 25123291 26744647)) (.spT (.lf 23347534 23347534) (.lf 25074270 26695626)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩) (by decide +kernel) c4_B1a_sub_83_p0 c4_B1a_sub_83_p1) c4_B1a_sub_83_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩) (by decide +kernel) c4_B1a_sub_83_p3 c4_B1a_sub_83_p4) c4_B1a_sub_83_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩) (by decide +kernel) c4_B1a_sub_83_p6 c4_B1a_sub_83_p7) c4_B1a_sub_83_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩) (by decide +kernel) c4_B1a_sub_83_p9 c4_B1a_sub_83_p10) c4_B1a_sub_83_p11)))

private theorem c4_B1a_sub_84_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11700236 11700236) (.lf 12569632 13365299)) (.spT (.lf 11679712 11679712) (.lf 12545058 13340725))) (.lf 18138750 18138750)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_84_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11659291 11659291) (.lf 12532699 13328840)) (.spT (.lf 11638974 11638974) (.lf 12508197 13304338))) (.lf 18093281 18093281)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_84_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23297781 23297781) (.lf 25014094 26640586)) (.spT (.lf 23248610 23248610) (.lf 24965286 26591778))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_84_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11618758 11618758) (.lf 12492341 13275543)) (.spT (.lf 11598644 11598644) (.lf 12467894 13263320))) (.lf 18048312 18048312)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_84_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11578631 11578631) (.lf 12455814 13239486)) (.spT (.lf 11558718 11558718) (.lf 12431438 13215110))) (.lf 18003837 18003837)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_84_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23200011 23200011) (.lf 24919105 26536678)) (.spT (.lf 23151976 23151976) (.lf 24882620 26488031))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_84_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11538904 11538904) (.lf 12413112 13196265)) (.spT (.lf 11519189 11519189) (.lf 12388796 13171949))) (.lf 17959847 17959847)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_84_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11499572 11499572) (.lf 12376781 13153137)) (.spT (.lf 11480051 11480051) (.lf 12364659 13128892))) (.lf 17916336 17916336)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_84_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23104497 23104497) (.lf 24821603 26437722)) (.spT (.lf 23057565 23057565) (.lf 24785279 26389290))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_84_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11460628 11460628) (.lf 12334577 13107817)) (.spT (.lf 11441299 11441299) (.lf 12322485 13095724))) (.lf 17873297 17873297)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_84_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11422066 11422066) (.lf 12304449 13070840)) (.spT (.lf 11402927 11402927) (.lf 12280323 13046713))) (.lf 17830722 17830722)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_84_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23011173 23011173) (.lf 24736988 26332480)) (.spT (.lf 22965312 22965312) (.lf 24688744 26284236))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_84 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11700236 11700236) (.lf 12569632 13365299)) (.spT (.lf 11679712 11679712) (.lf 12545058 13340725))) (.lf 18138750 18138750)) (.spT (.spC (.spT (.lf 11659291 11659291) (.lf 12532699 13328840)) (.spT (.lf 11638974 11638974) (.lf 12508197 13304338))) (.lf 18093281 18093281))) (.spC (.spT (.lf 23297781 23297781) (.lf 25014094 26640586)) (.spT (.lf 23248610 23248610) (.lf 24965286 26591778)))) (.spT (.spC (.spT (.spC (.spT (.lf 11618758 11618758) (.lf 12492341 13275543)) (.spT (.lf 11598644 11598644) (.lf 12467894 13263320))) (.lf 18048312 18048312)) (.spT (.spC (.spT (.lf 11578631 11578631) (.lf 12455814 13239486)) (.spT (.lf 11558718 11558718) (.lf 12431438 13215110))) (.lf 18003837 18003837))) (.spC (.spT (.lf 23200011 23200011) (.lf 24919105 26536678)) (.spT (.lf 23151976 23151976) (.lf 24882620 26488031))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11538904 11538904) (.lf 12413112 13196265)) (.spT (.lf 11519189 11519189) (.lf 12388796 13171949))) (.lf 17959847 17959847)) (.spT (.spC (.spT (.lf 11499572 11499572) (.lf 12376781 13153137)) (.spT (.lf 11480051 11480051) (.lf 12364659 13128892))) (.lf 17916336 17916336))) (.spC (.spT (.lf 23104497 23104497) (.lf 24821603 26437722)) (.spT (.lf 23057565 23057565) (.lf 24785279 26389290)))) (.spT (.spC (.spT (.spC (.spT (.lf 11460628 11460628) (.lf 12334577 13107817)) (.spT (.lf 11441299 11441299) (.lf 12322485 13095724))) (.lf 17873297 17873297)) (.spT (.spC (.spT (.lf 11422066 11422066) (.lf 12304449 13070840)) (.spT (.lf 11402927 11402927) (.lf 12280323 13046713))) (.lf 17830722 17830722))) (.spC (.spT (.lf 23011173 23011173) (.lf 24736988 26332480)) (.spT (.lf 22965312 22965312) (.lf 24688744 26284236)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩) (by decide +kernel) c4_B1a_sub_84_p0 c4_B1a_sub_84_p1) c4_B1a_sub_84_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩) (by decide +kernel) c4_B1a_sub_84_p3 c4_B1a_sub_84_p4) c4_B1a_sub_84_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩) (by decide +kernel) c4_B1a_sub_84_p6 c4_B1a_sub_84_p7) c4_B1a_sub_84_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩) (by decide +kernel) c4_B1a_sub_84_p9 c4_B1a_sub_84_p10) c4_B1a_sub_84_p11)))

private theorem c4_B1a_sub_85_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11383882 11383882) (.lf 12264558 13023444)) (.spT (.lf 11364930 11364930) (.lf 12240510 13011420))) (.lf 17788606 17788606)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_85_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11346070 11346070) (.lf 12234732 12986867)) (.spT (.lf 11327301 11327301) (.lf 12210743 12962878))) (.lf 17746941 17746941)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_85_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22919975 22919975) (.lf 24643552 26227703)) (.spT (.lf 22875155 22875155) (.lf 24607489 26179618))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_85_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11308624 11308624) (.lf 12185625 12946548)) (.spT (.lf 11290037 11290037) (.lf 12173771 12928767))) (.lf 17705721 17705721)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_85_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11271539 11271539) (.lf 12155962 12905425)) (.spT (.lf 11253131 11253131) (.lf 12132312 12887688))) (.lf 17664941 17664941)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_85_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22830843 22830843) (.lf 24561786 26135164)) (.spT (.lf 22787034 22787034) (.lf 24513813 26087192))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_85_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11234811 11234811) (.lf 12120432 12870336)) (.spT (.lf 11216579 11216579) (.lf 12102738 12846744))) (.lf 17624592 17624592)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_85_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11198434 11198434) (.lf 12079146 12828131)) (.spT (.lf 11180376 11180376) (.lf 12067373 12804585))) (.lf 17584670 17584670)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_85_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22743719 22743719) (.lf 24489984 26038147)) (.spT (.lf 22700891 22700891) (.lf 24442199 25990361))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_85_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11162403 11162403) (.lf 12050901 12794667)) (.spT (.lf 11144516 11144516) (.lf 12039167 12771199))) (.lf 17545169 17545169)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_85_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11126714 11126714) (.lf 12015790 12757492)) (.spT (.lf 11108996 11108996) (.lf 11998223 12734069))) (.lf 17506082 17506082)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_85_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22658545 22658545) (.lf 24394460 25943773)) (.spT (.lf 22616673 22616673) (.lf 24358761 25896174))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_85 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11383882 11383882) (.lf 12264558 13023444)) (.spT (.lf 11364930 11364930) (.lf 12240510 13011420))) (.lf 17788606 17788606)) (.spT (.spC (.spT (.lf 11346070 11346070) (.lf 12234732 12986867)) (.spT (.lf 11327301 11327301) (.lf 12210743 12962878))) (.lf 17746941 17746941))) (.spC (.spT (.lf 22919975 22919975) (.lf 24643552 26227703)) (.spT (.lf 22875155 22875155) (.lf 24607489 26179618)))) (.spT (.spC (.spT (.spC (.spT (.lf 11308624 11308624) (.lf 12185625 12946548)) (.spT (.lf 11290037 11290037) (.lf 12173771 12928767))) (.lf 17705721 17705721)) (.spT (.spC (.spT (.lf 11271539 11271539) (.lf 12155962 12905425)) (.spT (.lf 11253131 11253131) (.lf 12132312 12887688))) (.lf 17664941 17664941))) (.spC (.spT (.lf 22830843 22830843) (.lf 24561786 26135164)) (.spT (.lf 22787034 22787034) (.lf 24513813 26087192))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11234811 11234811) (.lf 12120432 12870336)) (.spT (.lf 11216579 11216579) (.lf 12102738 12846744))) (.lf 17624592 17624592)) (.spT (.spC (.spT (.lf 11198434 11198434) (.lf 12079146 12828131)) (.spT (.lf 11180376 11180376) (.lf 12067373 12804585))) (.lf 17584670 17584670))) (.spC (.spT (.lf 22743719 22743719) (.lf 24489984 26038147)) (.spT (.lf 22700891 22700891) (.lf 24442199 25990361)))) (.spT (.spC (.spT (.spC (.spT (.lf 11162403 11162403) (.lf 12050901 12794667)) (.spT (.lf 11144516 11144516) (.lf 12039167 12771199))) (.lf 17545169 17545169)) (.spT (.spC (.spT (.lf 11126714 11126714) (.lf 12015790 12757492)) (.spT (.lf 11108996 11108996) (.lf 11998223 12734069))) (.lf 17506082 17506082))) (.spC (.spT (.lf 22658545 22658545) (.lf 24394460 25943773)) (.spT (.lf 22616673 22616673) (.lf 24358761 25896174)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩) (by decide +kernel) c4_B1a_sub_85_p0 c4_B1a_sub_85_p1) c4_B1a_sub_85_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩) (by decide +kernel) c4_B1a_sub_85_p3 c4_B1a_sub_85_p4) c4_B1a_sub_85_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩) (by decide +kernel) c4_B1a_sub_85_p6 c4_B1a_sub_85_p7) c4_B1a_sub_85_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩) (by decide +kernel) c4_B1a_sub_85_p9 c4_B1a_sub_85_p10) c4_B1a_sub_85_p11)))

private theorem c4_B1a_sub_86_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11091361 11091361) (.lf 11974929 12713055)) (.spT (.lf 11073810 11073810) (.lf 11963246 12695531))) (.lf 17467405 17467405)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_86_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11056341 11056341) (.lf 11945841 12678574)) (.spT (.lf 11038954 11038954) (.lf 11928367 12655276))) (.lf 17429130 17429130)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_86_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22575268 22575268) (.lf 24311572 25840671)) (.spT (.lf 22534324 22534324) (.lf 24275994 25805093))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_86_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11021648 11021648) (.lf 11916673 12635693)) (.spT (.lf 11004423 11004423) (.lf 11893421 12624067))) (.lf 17391253 17391253)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_86_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10987278 10987278) (.lf 11881894 12601300)) (.spT (.lf 10970213 10970213) (.lf 11864498 12583903))) (.lf 17353768 17353768)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_86_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22493835 22493835) (.lf 24240463 25763344)) (.spT (.lf 22453795 22453795) (.lf 24205023 25716092))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_86_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10953227 10953227) (.lf 11847058 12564450)) (.spT (.lf 10936319 10936319) (.lf 11823920 12535527))) (.lf 17316671 17316671)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_86_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10919490 10919490) (.lf 11812449 12530211)) (.spT (.lf 10902738 10902738) (.lf 11795137 12507129))) (.lf 17279955 17279955)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_86_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22414197 22414197) (.lf 24162079 25669859)) (.spT (.lf 22375035 22375035) (.lf 24126668 25634449))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_86_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10886063 10886063) (.lf 11783610 12495327)) (.spT (.lf 10869464 10869464) (.lf 11772091 12478049))) (.lf 17243615 17243615)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_86_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10852942 10852942) (.lf 11749152 12455489)) (.spT (.lf 10836495 10836495) (.lf 11731916 12438253))) (.lf 17207647 17207647)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_86_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22336304 22336304) (.lf 24091378 25588682)) (.spT (.lf 22297998 22297998) (.lf 24044325 25541629))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_86 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11091361 11091361) (.lf 11974929 12713055)) (.spT (.lf 11073810 11073810) (.lf 11963246 12695531))) (.lf 17467405 17467405)) (.spT (.spC (.spT (.lf 11056341 11056341) (.lf 11945841 12678574)) (.spT (.lf 11038954 11038954) (.lf 11928367 12655276))) (.lf 17429130 17429130))) (.spC (.spT (.lf 22575268 22575268) (.lf 24311572 25840671)) (.spT (.lf 22534324 22534324) (.lf 24275994 25805093)))) (.spT (.spC (.spT (.spC (.spT (.lf 11021648 11021648) (.lf 11916673 12635693)) (.spT (.lf 11004423 11004423) (.lf 11893421 12624067))) (.lf 17391253 17391253)) (.spT (.spC (.spT (.lf 10987278 10987278) (.lf 11881894 12601300)) (.spT (.lf 10970213 10970213) (.lf 11864498 12583903))) (.lf 17353768 17353768))) (.spC (.spT (.lf 22493835 22493835) (.lf 24240463 25763344)) (.spT (.lf 22453795 22453795) (.lf 24205023 25716092))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10953227 10953227) (.lf 11847058 12564450)) (.spT (.lf 10936319 10936319) (.lf 11823920 12535527))) (.lf 17316671 17316671)) (.spT (.spC (.spT (.lf 10919490 10919490) (.lf 11812449 12530211)) (.spT (.lf 10902738 10902738) (.lf 11795137 12507129))) (.lf 17279955 17279955))) (.spC (.spT (.lf 22414197 22414197) (.lf 24162079 25669859)) (.spT (.lf 22375035 22375035) (.lf 24126668 25634449)))) (.spT (.spC (.spT (.spC (.spT (.lf 10886063 10886063) (.lf 11783610 12495327)) (.spT (.lf 10869464 10869464) (.lf 11772091 12478049))) (.lf 17243615 17243615)) (.spT (.spC (.spT (.lf 10852942 10852942) (.lf 11749152 12455489)) (.spT (.lf 10836495 10836495) (.lf 11731916 12438253))) (.lf 17207647 17207647))) (.spC (.spT (.lf 22336304 22336304) (.lf 24091378 25588682)) (.spT (.lf 22297998 22297998) (.lf 24044325 25541629)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩) (by decide +kernel) c4_B1a_sub_86_p0 c4_B1a_sub_86_p1) c4_B1a_sub_86_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩) (by decide +kernel) c4_B1a_sub_86_p3 c4_B1a_sub_86_p4) c4_B1a_sub_86_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩) (by decide +kernel) c4_B1a_sub_86_p6 c4_B1a_sub_86_p7) c4_B1a_sub_86_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩) (by decide +kernel) c4_B1a_sub_86_p9 c4_B1a_sub_86_p10) c4_B1a_sub_86_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12043409 12043409) (.lf 12923900 13736977)) (.spT (.lf 12021112 12021112) (.lf 12898731 13699224))) (.lf 18521465 18521465)) (.spT (.spC (.spT (.lf 11998932 11998932) (.lf 12873563 13674878)) (.spT (.lf 11976868 11976868) (.lf 12848468 13649783))) (.lf 18471705 18471705))) (.spC (.spT (.lf 23712840 23712840) (.lf 25454183 27078027)) (.spT (.lf 23658761 23658761) (.lf 25392099 27015944)))) (.spT (.spC (.spT (.spC (.spT (.lf 11954920 11954920) (.lf 12829611 13630609)) (.spT (.lf 11933086 11933086) (.lf 12804602 13605600))) (.lf 18422511 18422511)) (.spT (.spC (.spT (.lf 11911366 11911366) (.lf 12779574 13581054)) (.spT (.lf 11889759 11889759) (.lf 12767106 13568586))) (.lf 18373874 18373874))) (.spC (.spT (.lf 23605329 23605329) (.lf 25342493 26967135)) (.spT (.lf 23552535 23552535) (.lf 25280712 26905354))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11868265 11868265) (.lf 12736042 13541875)) (.spT (.lf 11846881 11846881) (.lf 12723605 13529437))) (.lf 18325786 18325786)) (.spT (.spC (.spT (.lf 11825607 11825607) (.lf 12698730 13497602)) (.spT (.lf 11804443 11804443) (.lf 12673927 13479000))) (.lf 18278237 18278237))) (.spC (.spT (.lf 23500367 23500367) (.lf 25234008 26854556)) (.spT (.lf 23448818 23448818) (.lf 25184747 26805295)))) (.spT (.spC (.spT (.spC (.spT (.lf 11783388 11783388) (.lf 12655410 13454004)) (.spT (.lf 11762440 11762440) (.lf 12630693 13429287))) (.lf 18231221 18231221)) (.spT (.spC (.spT (.lf 11741600 11741600) (.lf 12612140 13416056)) (.spT (.lf 11720865 11720865) (.lf 12587482 13379070))) (.lf 18184727 18184727))) (.spC (.spT (.lf 23397876 23397876) (.lf 25123291 26744647)) (.spT (.lf 23347534 23347534) (.lf 25074270 26695626)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11700236 11700236) (.lf 12569632 13365299)) (.spT (.lf 11679712 11679712) (.lf 12545058 13340725))) (.lf 18138750 18138750)) (.spT (.spC (.spT (.lf 11659291 11659291) (.lf 12532699 13328840)) (.spT (.lf 11638974 11638974) (.lf 12508197 13304338))) (.lf 18093281 18093281))) (.spC (.spT (.lf 23297781 23297781) (.lf 25014094 26640586)) (.spT (.lf 23248610 23248610) (.lf 24965286 26591778)))) (.spT (.spC (.spT (.spC (.spT (.lf 11618758 11618758) (.lf 12492341 13275543)) (.spT (.lf 11598644 11598644) (.lf 12467894 13263320))) (.lf 18048312 18048312)) (.spT (.spC (.spT (.lf 11578631 11578631) (.lf 12455814 13239486)) (.spT (.lf 11558718 11558718) (.lf 12431438 13215110))) (.lf 18003837 18003837))) (.spC (.spT (.lf 23200011 23200011) (.lf 24919105 26536678)) (.spT (.lf 23151976 23151976) (.lf 24882620 26488031))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11538904 11538904) (.lf 12413112 13196265)) (.spT (.lf 11519189 11519189) (.lf 12388796 13171949))) (.lf 17959847 17959847)) (.spT (.spC (.spT (.lf 11499572 11499572) (.lf 12376781 13153137)) (.spT (.lf 11480051 11480051) (.lf 12364659 13128892))) (.lf 17916336 17916336))) (.spC (.spT (.lf 23104497 23104497) (.lf 24821603 26437722)) (.spT (.lf 23057565 23057565) (.lf 24785279 26389290)))) (.spT (.spC (.spT (.spC (.spT (.lf 11460628 11460628) (.lf 12334577 13107817)) (.spT (.lf 11441299 11441299) (.lf 12322485 13095724))) (.lf 17873297 17873297)) (.spT (.spC (.spT (.lf 11422066 11422066) (.lf 12304449 13070840)) (.spT (.lf 11402927 11402927) (.lf 12280323 13046713))) (.lf 17830722 17830722))) (.spC (.spT (.lf 23011173 23011173) (.lf 24736988 26332480)) (.spT (.lf 22965312 22965312) (.lf 24688744 26284236)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11383882 11383882) (.lf 12264558 13023444)) (.spT (.lf 11364930 11364930) (.lf 12240510 13011420))) (.lf 17788606 17788606)) (.spT (.spC (.spT (.lf 11346070 11346070) (.lf 12234732 12986867)) (.spT (.lf 11327301 11327301) (.lf 12210743 12962878))) (.lf 17746941 17746941))) (.spC (.spT (.lf 22919975 22919975) (.lf 24643552 26227703)) (.spT (.lf 22875155 22875155) (.lf 24607489 26179618)))) (.spT (.spC (.spT (.spC (.spT (.lf 11308624 11308624) (.lf 12185625 12946548)) (.spT (.lf 11290037 11290037) (.lf 12173771 12928767))) (.lf 17705721 17705721)) (.spT (.spC (.spT (.lf 11271539 11271539) (.lf 12155962 12905425)) (.spT (.lf 11253131 11253131) (.lf 12132312 12887688))) (.lf 17664941 17664941))) (.spC (.spT (.lf 22830843 22830843) (.lf 24561786 26135164)) (.spT (.lf 22787034 22787034) (.lf 24513813 26087192))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11234811 11234811) (.lf 12120432 12870336)) (.spT (.lf 11216579 11216579) (.lf 12102738 12846744))) (.lf 17624592 17624592)) (.spT (.spC (.spT (.lf 11198434 11198434) (.lf 12079146 12828131)) (.spT (.lf 11180376 11180376) (.lf 12067373 12804585))) (.lf 17584670 17584670))) (.spC (.spT (.lf 22743719 22743719) (.lf 24489984 26038147)) (.spT (.lf 22700891 22700891) (.lf 24442199 25990361)))) (.spT (.spC (.spT (.spC (.spT (.lf 11162403 11162403) (.lf 12050901 12794667)) (.spT (.lf 11144516 11144516) (.lf 12039167 12771199))) (.lf 17545169 17545169)) (.spT (.spC (.spT (.lf 11126714 11126714) (.lf 12015790 12757492)) (.spT (.lf 11108996 11108996) (.lf 11998223 12734069))) (.lf 17506082 17506082))) (.spC (.spT (.lf 22658545 22658545) (.lf 24394460 25943773)) (.spT (.lf 22616673 22616673) (.lf 24358761 25896174)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11091361 11091361) (.lf 11974929 12713055)) (.spT (.lf 11073810 11073810) (.lf 11963246 12695531))) (.lf 17467405 17467405)) (.spT (.spC (.spT (.lf 11056341 11056341) (.lf 11945841 12678574)) (.spT (.lf 11038954 11038954) (.lf 11928367 12655276))) (.lf 17429130 17429130))) (.spC (.spT (.lf 22575268 22575268) (.lf 24311572 25840671)) (.spT (.lf 22534324 22534324) (.lf 24275994 25805093)))) (.spT (.spC (.spT (.spC (.spT (.lf 11021648 11021648) (.lf 11916673 12635693)) (.spT (.lf 11004423 11004423) (.lf 11893421 12624067))) (.lf 17391253 17391253)) (.spT (.spC (.spT (.lf 10987278 10987278) (.lf 11881894 12601300)) (.spT (.lf 10970213 10970213) (.lf 11864498 12583903))) (.lf 17353768 17353768))) (.spC (.spT (.lf 22493835 22493835) (.lf 24240463 25763344)) (.spT (.lf 22453795 22453795) (.lf 24205023 25716092))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10953227 10953227) (.lf 11847058 12564450)) (.spT (.lf 10936319 10936319) (.lf 11823920 12535527))) (.lf 17316671 17316671)) (.spT (.spC (.spT (.lf 10919490 10919490) (.lf 11812449 12530211)) (.spT (.lf 10902738 10902738) (.lf 11795137 12507129))) (.lf 17279955 17279955))) (.spC (.spT (.lf 22414197 22414197) (.lf 24162079 25669859)) (.spT (.lf 22375035 22375035) (.lf 24126668 25634449)))) (.spT (.spC (.spT (.spC (.spT (.lf 10886063 10886063) (.lf 11783610 12495327)) (.spT (.lf 10869464 10869464) (.lf 11772091 12478049))) (.lf 17243615 17243615)) (.spT (.spC (.spT (.lf 10852942 10852942) (.lf 11749152 12455489)) (.spT (.lf 10836495 10836495) (.lf 11731916 12438253))) (.lf 17207647 17207647))) (.spC (.spT (.lf 22336304 22336304) (.lf 24091378 25588682)) (.spT (.lf 22297998 22297998) (.lf 24044325 25541629)))))) = true) :=
  ⟨c4_B1a_sub_83, c4_B1a_sub_84, c4_B1a_sub_85, c4_B1a_sub_86⟩
