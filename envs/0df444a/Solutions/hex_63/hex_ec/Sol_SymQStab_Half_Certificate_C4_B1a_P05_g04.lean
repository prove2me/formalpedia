-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P05_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:04.745406+00:00
-- url     : https://prove2.me/submissions/ec92c0c3-b7d0-4bab-9a76-3ba3268c203b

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

private theorem c4_B1a_sub_102_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16219682 17124838) (.lf 21728013 21728013)) (.spT (.lf 16188187 17075508) (.lf 21688471 21688471))) (.spC (.spT (.lf 26749723 26749723) (.lf 28394493 30022985)) (.spT (.lf 26709599 26709599) (.lf 28352920 29981411)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_102_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16148658 17037332) (.lf 21649266 21649266)) (.spT (.lf 16096710 17003723) (.lf 21610394 21610394))) (.spC (.spT (.lf 26669843 26669843) (.lf 28319933 29939077)) (.spT (.lf 26630451 26630451) (.lf 28278368 29883656)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_102_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16077926 16968163) (.lf 21571851 21571851)) (.spT (.lf 16046646 16937164) (.lf 21533633 21533633))) (.spC (.spT (.lf 26591419 26591419) (.lf 28250934 29841392)) (.spT (.lf 26552743 26552743) (.lf 28223318 29813777)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_102_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16002669 16871184) (.lf 21495738 21495738)) (.spT (.lf 15991906 16860841) (.lf 21458160 21458160))) (.spC (.spT (.lf 26514418 26514418) (.lf 28182029 29776606)) (.spT (.lf 26476441 26476441) (.lf 28126933 29721509)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_102_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15932575 16791395) (.lf 21420898 21420898)) (.spT (.lf 15901548 16760648) (.lf 21383947 21383947))) (.spC (.spT (.lf 26438809 26438809) (.lf 28099636 29681902)) (.spT (.lf 26401518 26401518) (.lf 28072182 29640720)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_102_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15870520 16737267) (.lf 21347304 21347304)) (.spT (.lf 15839584 16688772) (.lf 21310967 21310967))) (.spC (.spT (.lf 26364564 26364564) (.lf 28031160 29590488)) (.spT (.lf 26327943 26327943) (.lf 28003786 29563114)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_102_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15788381 16636093) (.lf 21274931 21274931)) (.spT (.spC (.lf 15785463 16633523) (.lf 15754632 16610400)) (.lf 21239193 21239193))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_102_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26291652 26291652) (.lf 27976325 29534839)) (.spT (.lf 26255687 26255687) (.lf 27935384 29493898))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_102_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15719190 16565850) (.lf 21203751 21203751)) (.spT (.spC (.lf 15688489 16526555) (.lf 15688489 16526555)) (.lf 21168601 21168601))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_102_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26220045 26220045) (.lf 27908123 29454704)) (.spT (.lf 26184723 26184723) (.lf 27867282 29413863))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_102 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16219682 17124838) (.lf 21728013 21728013)) (.spT (.lf 16188187 17075508) (.lf 21688471 21688471))) (.spC (.spT (.lf 26749723 26749723) (.lf 28394493 30022985)) (.spT (.lf 26709599 26709599) (.lf 28352920 29981411)))) (.spT (.spC (.spT (.lf 16148658 17037332) (.lf 21649266 21649266)) (.spT (.lf 16096710 17003723) (.lf 21610394 21610394))) (.spC (.spT (.lf 26669843 26669843) (.lf 28319933 29939077)) (.spT (.lf 26630451 26630451) (.lf 28278368 29883656))))) (.spC (.spT (.spC (.spT (.lf 16077926 16968163) (.lf 21571851 21571851)) (.spT (.lf 16046646 16937164) (.lf 21533633 21533633))) (.spC (.spT (.lf 26591419 26591419) (.lf 28250934 29841392)) (.spT (.lf 26552743 26552743) (.lf 28223318 29813777)))) (.spT (.spC (.spT (.lf 16002669 16871184) (.lf 21495738 21495738)) (.spT (.lf 15991906 16860841) (.lf 21458160 21458160))) (.spC (.spT (.lf 26514418 26514418) (.lf 28182029 29776606)) (.spT (.lf 26476441 26476441) (.lf 28126933 29721509)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15932575 16791395) (.lf 21420898 21420898)) (.spT (.lf 15901548 16760648) (.lf 21383947 21383947))) (.spC (.spT (.lf 26438809 26438809) (.lf 28099636 29681902)) (.spT (.lf 26401518 26401518) (.lf 28072182 29640720)))) (.spT (.spC (.spT (.lf 15870520 16737267) (.lf 21347304 21347304)) (.spT (.lf 15839584 16688772) (.lf 21310967 21310967))) (.spC (.spT (.lf 26364564 26364564) (.lf 28031160 29590488)) (.spT (.lf 26327943 26327943) (.lf 28003786 29563114))))) (.spC (.spT (.spC (.spT (.lf 15788381 16636093) (.lf 21274931 21274931)) (.spT (.spC (.lf 15785463 16633523) (.lf 15754632 16610400)) (.lf 21239193 21239193))) (.spC (.spT (.lf 26291652 26291652) (.lf 27976325 29534839)) (.spT (.lf 26255687 26255687) (.lf 27935384 29493898)))) (.spT (.spC (.spT (.lf 15719190 16565850) (.lf 21203751 21203751)) (.spT (.spC (.lf 15688489 16526555) (.lf 15688489 16526555)) (.lf 21168601 21168601))) (.spC (.spT (.lf 26220045 26220045) (.lf 27908123 29454704)) (.spT (.lf 26184723 26184723) (.lf 27867282 29413863))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B1a_sub_102_p0 c4_B1a_sub_102_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B1a_sub_102_p2 c4_B1a_sub_102_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B1a_sub_102_p4 c4_B1a_sub_102_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_102_p6 c4_B1a_sub_102_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_102_p8 c4_B1a_sub_102_p9))))

private theorem c4_B1a_sub_103_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15665564 16502368) (.spT (.lf 14855140 14855140) (.lf 15657915 16502368))) (.lf 21133741 21133741)) (.spT (.lf 15599674 16436755) (.lf 21099166 21099166))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_103_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26149717 26149717) (.lf 27840049 29374387)) (.spT (.lf 26115024 26115024) (.lf 27812915 29347252))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_103_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15576852 16394808) (.lf 15576852 16394808)) (.lf 21064874 21064874)) (.spT (.spC (.lf 15546399 16364630) (.spT (.lf 14752794 14752794) (.lf 15561581 16394994))) (.lf 21030863 21030863))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_103_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26080641 26080641) (.lf 27772147 29294615)) (.spT (.lf 26046564 26046564) (.lf 27745078 29267547))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_103_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 15516102 16341906) (.spT (.lf 14719170 14719170) (.lf 15531254 16357058))) (.lf 20997129 20997129)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_103_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14702449 14702449) (.lf 15515983 16342062)) (.spT (.lf 14685788 14685788) (.lf 15500860 16319378))) (.lf 20963670 20963670)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_103_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26012790 26012790) (.lf 27717891 29228423)) (.spT (.lf 25979317 25979317) (.lf 27677407 29187939))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_103_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14669187 14669187) (.lf 15478232 16302727)) (.spT (.lf 14652646 14652646) (.lf 15470681 16287626))) (.lf 20930482 20930482)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_103_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14636164 14636164) (.lf 15447912 16272652)) (.spT (.lf 14619740 14619740) (.lf 15432841 16250045))) (.lf 20897563 20897563)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_103_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25946141 25946141) (.lf 27650319 29160179)) (.spT (.lf 25913259 25913259) (.lf 27623396 29133256))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_103 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 15665564 16502368) (.spT (.lf 14855140 14855140) (.lf 15657915 16502368))) (.lf 21133741 21133741)) (.spT (.lf 15599674 16436755) (.lf 21099166 21099166))) (.spC (.spT (.lf 26149717 26149717) (.lf 27840049 29374387)) (.spT (.lf 26115024 26115024) (.lf 27812915 29347252)))) (.spT (.spC (.spT (.spC (.lf 15576852 16394808) (.lf 15576852 16394808)) (.lf 21064874 21064874)) (.spT (.spC (.lf 15546399 16364630) (.spT (.lf 14752794 14752794) (.lf 15561581 16394994))) (.lf 21030863 21030863))) (.spC (.spT (.lf 26080641 26080641) (.lf 27772147 29294615)) (.spT (.lf 26046564 26046564) (.lf 27745078 29267547))))) (.spC (.spT (.spC (.spT (.spC (.lf 15516102 16341906) (.spT (.lf 14719170 14719170) (.lf 15531254 16357058))) (.lf 20997129 20997129)) (.spT (.spC (.spT (.lf 14702449 14702449) (.lf 15515983 16342062)) (.spT (.lf 14685788 14685788) (.lf 15500860 16319378))) (.lf 20963670 20963670))) (.spC (.spT (.lf 26012790 26012790) (.lf 27717891 29228423)) (.spT (.lf 25979317 25979317) (.lf 27677407 29187939)))) (.spT (.spC (.spT (.spC (.spT (.lf 14669187 14669187) (.lf 15478232 16302727)) (.spT (.lf 14652646 14652646) (.lf 15470681 16287626))) (.lf 20930482 20930482)) (.spT (.spC (.spT (.lf 14636164 14636164) (.lf 15447912 16272652)) (.spT (.lf 14619740 14619740) (.lf 15432841 16250045))) (.lf 20897563 20897563))) (.spC (.spT (.lf 25946141 25946141) (.lf 27650319 29160179)) (.spT (.lf 25913259 25913259) (.lf 27623396 29133256)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_103_p0 c4_B1a_sub_103_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_103_p2 c4_B1a_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩) (by decide +kernel) c4_B1a_sub_103_p4 c4_B1a_sub_103_p5) c4_B1a_sub_103_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩) (by decide +kernel) c4_B1a_sub_103_p7 c4_B1a_sub_103_p8) c4_B1a_sub_103_p9)))

private theorem c4_B1a_sub_104_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14603375 14603375) (.lf 15417916 16239033)) (.spT (.lf 14587069 14587069) (.lf 15402874 16216470))) (.lf 20864911 20864911)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_104_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14570820 14570820) (.lf 15387773 16201499)) (.spT (.lf 14554629 14554629) (.lf 15372746 16186472))) (.lf 20832522 20832522)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_104_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25880668 25880668) (.lf 27596418 29083285)) (.spT (.lf 25848365 25848365) (.lf 27569573 29056440))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_104_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14538496 14538496) (.lf 15356692 16163864)) (.spT (.lf 14522419 14522419) (.lf 15341696 16148867))) (.lf 20800393 20800393)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_104_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14506400 14506400) (.lf 15326721 16132891)) (.spT (.lf 14490437 14490437) (.lf 15319233 16117916))) (.lf 20768523 20768523)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_104_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25816348 25816348) (.lf 27529110 29015307)) (.spT (.lf 25784613 25784613) (.lf 27502330 28988528))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_104_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14474530 14474530) (.lf 15296822 16102892)) (.spT (.lf 14458679 14458679) (.lf 15281876 16080473))) (.lf 20736909 20736909)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_104_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14442884 14442884) (.lf 15264724 16064592)) (.spT (.lf 14427145 14427145) (.lf 15257296 16057164))) (.lf 20705547 20705547)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_104_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25753157 25753157) (.lf 27456758 28949838)) (.spT (.lf 25721979 25721979) (.lf 27429971 28909657))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_104_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14411460 14411460) (.lf 15242371 16033368)) (.spT (.lf 14395830 14395830) (.lf 15227544 16011127))) (.lf 20674436 20674436)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_104_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14380255 14380255) (.lf 15207393 16003801)) (.spT (.lf 14364734 14364734) (.lf 15192527 15981502))) (.lf 20643573 20643573)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_104_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25691075 25691075) (.lf 27403184 28884544)) (.spT (.lf 25660442 25660442) (.lf 27376462 28844462))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_104 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14603375 14603375) (.lf 15417916 16239033)) (.spT (.lf 14587069 14587069) (.lf 15402874 16216470))) (.lf 20864911 20864911)) (.spT (.spC (.spT (.lf 14570820 14570820) (.lf 15387773 16201499)) (.spT (.lf 14554629 14554629) (.lf 15372746 16186472))) (.lf 20832522 20832522))) (.spC (.spT (.lf 25880668 25880668) (.lf 27596418 29083285)) (.spT (.lf 25848365 25848365) (.lf 27569573 29056440)))) (.spT (.spC (.spT (.spC (.spT (.lf 14538496 14538496) (.lf 15356692 16163864)) (.spT (.lf 14522419 14522419) (.lf 15341696 16148867))) (.lf 20800393 20800393)) (.spT (.spC (.spT (.lf 14506400 14506400) (.lf 15326721 16132891)) (.spT (.lf 14490437 14490437) (.lf 15319233 16117916))) (.lf 20768523 20768523))) (.spC (.spT (.lf 25816348 25816348) (.lf 27529110 29015307)) (.spT (.lf 25784613 25784613) (.lf 27502330 28988528))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14474530 14474530) (.lf 15296822 16102892)) (.spT (.lf 14458679 14458679) (.lf 15281876 16080473))) (.lf 20736909 20736909)) (.spT (.spC (.spT (.lf 14442884 14442884) (.lf 15264724 16064592)) (.spT (.lf 14427145 14427145) (.lf 15257296 16057164))) (.lf 20705547 20705547))) (.spC (.spT (.lf 25753157 25753157) (.lf 27456758 28949838)) (.spT (.lf 25721979 25721979) (.lf 27429971 28909657)))) (.spT (.spC (.spT (.spC (.spT (.lf 14411460 14411460) (.lf 15242371 16033368)) (.spT (.lf 14395830 14395830) (.lf 15227544 16011127))) (.lf 20674436 20674436)) (.spT (.spC (.spT (.lf 14380255 14380255) (.lf 15207393 16003801)) (.spT (.lf 14364734 14364734) (.lf 15192527 15981502))) (.lf 20643573 20643573))) (.spC (.spT (.lf 25691075 25691075) (.lf 27403184 28884544)) (.spT (.lf 25660442 25660442) (.lf 27376462 28844462)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩) (by decide +kernel) c4_B1a_sub_104_p0 c4_B1a_sub_104_p1) c4_B1a_sub_104_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩) (by decide +kernel) c4_B1a_sub_104_p3 c4_B1a_sub_104_p4) c4_B1a_sub_104_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩) (by decide +kernel) c4_B1a_sub_104_p6 c4_B1a_sub_104_p7) c4_B1a_sub_104_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩) (by decide +kernel) c4_B1a_sub_104_p9 c4_B1a_sub_104_p10) c4_B1a_sub_104_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16219682 17124838) (.lf 21728013 21728013)) (.spT (.lf 16188187 17075508) (.lf 21688471 21688471))) (.spC (.spT (.lf 26749723 26749723) (.lf 28394493 30022985)) (.spT (.lf 26709599 26709599) (.lf 28352920 29981411)))) (.spT (.spC (.spT (.lf 16148658 17037332) (.lf 21649266 21649266)) (.spT (.lf 16096710 17003723) (.lf 21610394 21610394))) (.spC (.spT (.lf 26669843 26669843) (.lf 28319933 29939077)) (.spT (.lf 26630451 26630451) (.lf 28278368 29883656))))) (.spC (.spT (.spC (.spT (.lf 16077926 16968163) (.lf 21571851 21571851)) (.spT (.lf 16046646 16937164) (.lf 21533633 21533633))) (.spC (.spT (.lf 26591419 26591419) (.lf 28250934 29841392)) (.spT (.lf 26552743 26552743) (.lf 28223318 29813777)))) (.spT (.spC (.spT (.lf 16002669 16871184) (.lf 21495738 21495738)) (.spT (.lf 15991906 16860841) (.lf 21458160 21458160))) (.spC (.spT (.lf 26514418 26514418) (.lf 28182029 29776606)) (.spT (.lf 26476441 26476441) (.lf 28126933 29721509)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15932575 16791395) (.lf 21420898 21420898)) (.spT (.lf 15901548 16760648) (.lf 21383947 21383947))) (.spC (.spT (.lf 26438809 26438809) (.lf 28099636 29681902)) (.spT (.lf 26401518 26401518) (.lf 28072182 29640720)))) (.spT (.spC (.spT (.lf 15870520 16737267) (.lf 21347304 21347304)) (.spT (.lf 15839584 16688772) (.lf 21310967 21310967))) (.spC (.spT (.lf 26364564 26364564) (.lf 28031160 29590488)) (.spT (.lf 26327943 26327943) (.lf 28003786 29563114))))) (.spC (.spT (.spC (.spT (.lf 15788381 16636093) (.lf 21274931 21274931)) (.spT (.spC (.lf 15785463 16633523) (.lf 15754632 16610400)) (.lf 21239193 21239193))) (.spC (.spT (.lf 26291652 26291652) (.lf 27976325 29534839)) (.spT (.lf 26255687 26255687) (.lf 27935384 29493898)))) (.spT (.spC (.spT (.lf 15719190 16565850) (.lf 21203751 21203751)) (.spT (.spC (.lf 15688489 16526555) (.lf 15688489 16526555)) (.lf 21168601 21168601))) (.spC (.spT (.lf 26220045 26220045) (.lf 27908123 29454704)) (.spT (.lf 26184723 26184723) (.lf 27867282 29413863))))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 15665564 16502368) (.spT (.lf 14855140 14855140) (.lf 15657915 16502368))) (.lf 21133741 21133741)) (.spT (.lf 15599674 16436755) (.lf 21099166 21099166))) (.spC (.spT (.lf 26149717 26149717) (.lf 27840049 29374387)) (.spT (.lf 26115024 26115024) (.lf 27812915 29347252)))) (.spT (.spC (.spT (.spC (.lf 15576852 16394808) (.lf 15576852 16394808)) (.lf 21064874 21064874)) (.spT (.spC (.lf 15546399 16364630) (.spT (.lf 14752794 14752794) (.lf 15561581 16394994))) (.lf 21030863 21030863))) (.spC (.spT (.lf 26080641 26080641) (.lf 27772147 29294615)) (.spT (.lf 26046564 26046564) (.lf 27745078 29267547))))) (.spC (.spT (.spC (.spT (.spC (.lf 15516102 16341906) (.spT (.lf 14719170 14719170) (.lf 15531254 16357058))) (.lf 20997129 20997129)) (.spT (.spC (.spT (.lf 14702449 14702449) (.lf 15515983 16342062)) (.spT (.lf 14685788 14685788) (.lf 15500860 16319378))) (.lf 20963670 20963670))) (.spC (.spT (.lf 26012790 26012790) (.lf 27717891 29228423)) (.spT (.lf 25979317 25979317) (.lf 27677407 29187939)))) (.spT (.spC (.spT (.spC (.spT (.lf 14669187 14669187) (.lf 15478232 16302727)) (.spT (.lf 14652646 14652646) (.lf 15470681 16287626))) (.lf 20930482 20930482)) (.spT (.spC (.spT (.lf 14636164 14636164) (.lf 15447912 16272652)) (.spT (.lf 14619740 14619740) (.lf 15432841 16250045))) (.lf 20897563 20897563))) (.spC (.spT (.lf 25946141 25946141) (.lf 27650319 29160179)) (.spT (.lf 25913259 25913259) (.lf 27623396 29133256)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14603375 14603375) (.lf 15417916 16239033)) (.spT (.lf 14587069 14587069) (.lf 15402874 16216470))) (.lf 20864911 20864911)) (.spT (.spC (.spT (.lf 14570820 14570820) (.lf 15387773 16201499)) (.spT (.lf 14554629 14554629) (.lf 15372746 16186472))) (.lf 20832522 20832522))) (.spC (.spT (.lf 25880668 25880668) (.lf 27596418 29083285)) (.spT (.lf 25848365 25848365) (.lf 27569573 29056440)))) (.spT (.spC (.spT (.spC (.spT (.lf 14538496 14538496) (.lf 15356692 16163864)) (.spT (.lf 14522419 14522419) (.lf 15341696 16148867))) (.lf 20800393 20800393)) (.spT (.spC (.spT (.lf 14506400 14506400) (.lf 15326721 16132891)) (.spT (.lf 14490437 14490437) (.lf 15319233 16117916))) (.lf 20768523 20768523))) (.spC (.spT (.lf 25816348 25816348) (.lf 27529110 29015307)) (.spT (.lf 25784613 25784613) (.lf 27502330 28988528))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14474530 14474530) (.lf 15296822 16102892)) (.spT (.lf 14458679 14458679) (.lf 15281876 16080473))) (.lf 20736909 20736909)) (.spT (.spC (.spT (.lf 14442884 14442884) (.lf 15264724 16064592)) (.spT (.lf 14427145 14427145) (.lf 15257296 16057164))) (.lf 20705547 20705547))) (.spC (.spT (.lf 25753157 25753157) (.lf 27456758 28949838)) (.spT (.lf 25721979 25721979) (.lf 27429971 28909657)))) (.spT (.spC (.spT (.spC (.spT (.lf 14411460 14411460) (.lf 15242371 16033368)) (.spT (.lf 14395830 14395830) (.lf 15227544 16011127))) (.lf 20674436 20674436)) (.spT (.spC (.spT (.lf 14380255 14380255) (.lf 15207393 16003801)) (.spT (.lf 14364734 14364734) (.lf 15192527 15981502))) (.lf 20643573 20643573))) (.spC (.spT (.lf 25691075 25691075) (.lf 27403184 28884544)) (.spT (.lf 25660442 25660442) (.lf 27376462 28844462)))))) = true) :=
  ⟨c4_B1a_sub_102, c4_B1a_sub_103, c4_B1a_sub_104⟩
