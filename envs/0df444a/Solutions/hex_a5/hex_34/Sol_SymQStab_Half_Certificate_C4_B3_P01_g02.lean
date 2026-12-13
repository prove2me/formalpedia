-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:05.045139+00:00
-- url     : https://prove2.me/submissions/7b2c6e1c-b0f8-439b-bf53-5bc914a8bbf6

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_30_p0 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9966076 9966076) (.lf 10034062 12331978)) (.spT (.lf 9951270 9951270) (.lf 10014426 12312342))) (.lf 12314577 15150467)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p1 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9936524 9936524) (.lf 10005402 12298563)) (.spT (.lf 9921838 9921838) (.lf 9990774 12279059))) (.lf 12290336 15126226)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p2 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21522143 26493587) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p3 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9907212 9907212) (.lf 9981950 12265402)) (.spT (.lf 9892645 9892645) (.lf 9967336 12245915))) (.lf 12279482 15095438)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p4 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9878137 9878137) (.lf 9952768 12231273)) (.spT (.lf 9863687 9863687) (.lf 9947906 12221549))) (.lf 12255545 15065518)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p5 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21480149 26416555) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p6 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9849296 9849296) (.lf 9933343 12205914)) (.spT (.lf 9834962 9834962) (.lf 9913923 12186494))) (.lf 12237604 15036009)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p7 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9820686 9820686) (.lf 9909116 12170773)) (.spT (.lf 9806467 9806467) (.lf 9894579 12156237))) (.lf 12213726 15000192)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p8 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21427778 26419131) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p9 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9792305 9792305) (.lf 9889769 12140812)) (.spT (.lf 9778199 9778199) (.lf 9870434 12121477))) (.lf 12183922 14977084)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p10 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9764149 9764149) (.lf 9866204 12109117)) (.spT (.lf 9750155 9750155) (.lf 9846990 12089903))) (.lf 12166039 14941319)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p11 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21396405 26361486) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p12 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9736217 9736217) (.lf 9837538 12073705)) (.spT (.lf 9722334 9722334) (.lf 9827945 12059315))) (.lf 12148434 14920994)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p13 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9708505 9708505) (.lf 9813499 12043616)) (.spT (.lf 9694731 9694731) (.lf 9803925 12029255))) (.lf 12124661 14885333)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p14 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21334086 26296012) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p15 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9681011 9681011) (.lf 9794217 12017085)) (.spT (.lf 9667345 9667345) (.lf 9779877 12002745))) (.lf 12106743 14859383)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p16 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9653732 9653732) (.lf 9761136 11978906)) (.spT (.lf 9640173 9640173) (.lf 9761136 11969410))) (.lf 12083143 14829883)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p17 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21357772 26235869) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p18 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9626666 9626666) (.lf 9742089 11953940)) (.spT (.lf 9613212 9613212) (.lf 9732613 11934986))) (.lf 12059566 14799354)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p19 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9599810 9599810) (.lf 9727819 11928666)) (.spT (.lf 9586461 9586461) (.lf 9708893 11909740))) (.lf 12041901 14769912)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p20 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21316099 26224718) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p21 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9573163 9573163) (.lf 9694687 11894009)) (.spT (.lf 9559916 9559916) (.lf 9694687 11875111))) (.lf 12024282 14749445)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p22 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9546720 9546720) (.lf 9675734 11864329)) (.spT (.lf 9533575 9533575) (.lf 9675734 11845468))) (.lf 12000774 14714183)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_30_p23 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21274506 26164682) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_30 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9966076 9966076) (.lf 10034062 12331978)) (.spT (.lf 9951270 9951270) (.lf 10014426 12312342))) (.lf 12314577 15150467)) (.spT (.spC (.spT (.lf 9936524 9936524) (.lf 10005402 12298563)) (.spT (.lf 9921838 9921838) (.lf 9990774 12279059))) (.lf 12290336 15126226))) (.lf 21522143 26493587)) (.spT (.spC (.spT (.spC (.spT (.lf 9907212 9907212) (.lf 9981950 12265402)) (.spT (.lf 9892645 9892645) (.lf 9967336 12245915))) (.lf 12279482 15095438)) (.spT (.spC (.spT (.lf 9878137 9878137) (.lf 9952768 12231273)) (.spT (.lf 9863687 9863687) (.lf 9947906 12221549))) (.lf 12255545 15065518))) (.lf 21480149 26416555))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9849296 9849296) (.lf 9933343 12205914)) (.spT (.lf 9834962 9834962) (.lf 9913923 12186494))) (.lf 12237604 15036009)) (.spT (.spC (.spT (.lf 9820686 9820686) (.lf 9909116 12170773)) (.spT (.lf 9806467 9806467) (.lf 9894579 12156237))) (.lf 12213726 15000192))) (.lf 21427778 26419131)) (.spT (.spC (.spT (.spC (.spT (.lf 9792305 9792305) (.lf 9889769 12140812)) (.spT (.lf 9778199 9778199) (.lf 9870434 12121477))) (.lf 12183922 14977084)) (.spT (.spC (.spT (.lf 9764149 9764149) (.lf 9866204 12109117)) (.spT (.lf 9750155 9750155) (.lf 9846990 12089903))) (.lf 12166039 14941319))) (.lf 21396405 26361486)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9736217 9736217) (.lf 9837538 12073705)) (.spT (.lf 9722334 9722334) (.lf 9827945 12059315))) (.lf 12148434 14920994)) (.spT (.spC (.spT (.lf 9708505 9708505) (.lf 9813499 12043616)) (.spT (.lf 9694731 9694731) (.lf 9803925 12029255))) (.lf 12124661 14885333))) (.lf 21334086 26296012)) (.spT (.spC (.spT (.spC (.spT (.lf 9681011 9681011) (.lf 9794217 12017085)) (.spT (.lf 9667345 9667345) (.lf 9779877 12002745))) (.lf 12106743 14859383)) (.spT (.spC (.spT (.lf 9653732 9653732) (.lf 9761136 11978906)) (.spT (.lf 9640173 9640173) (.lf 9761136 11969410))) (.lf 12083143 14829883))) (.lf 21357772 26235869))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9626666 9626666) (.lf 9742089 11953940)) (.spT (.lf 9613212 9613212) (.lf 9732613 11934986))) (.lf 12059566 14799354)) (.spT (.spC (.spT (.lf 9599810 9599810) (.lf 9727819 11928666)) (.spT (.lf 9586461 9586461) (.lf 9708893 11909740))) (.lf 12041901 14769912))) (.lf 21316099 26224718)) (.spT (.spC (.spT (.spC (.spT (.lf 9573163 9573163) (.lf 9694687 11894009)) (.spT (.lf 9559916 9559916) (.lf 9694687 11875111))) (.lf 12024282 14749445)) (.spT (.spC (.spT (.lf 9546720 9546720) (.lf 9675734 11864329)) (.spT (.lf 9533575 9533575) (.lf 9675734 11845468))) (.lf 12000774 14714183))) (.lf 21274506 26164682))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩) (by decide +kernel) c4_B3_sub_30_p0 c4_B3_sub_30_p1) c4_B3_sub_30_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩) (by decide +kernel) c4_B3_sub_30_p3 c4_B3_sub_30_p4) c4_B3_sub_30_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩) (by decide +kernel) c4_B3_sub_30_p6 c4_B3_sub_30_p7) c4_B3_sub_30_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩) (by decide +kernel) c4_B3_sub_30_p9 c4_B3_sub_30_p10) c4_B3_sub_30_p11))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩) (by decide +kernel) c4_B3_sub_30_p12 c4_B3_sub_30_p13) c4_B3_sub_30_p14) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩) (by decide +kernel) c4_B3_sub_30_p15 c4_B3_sub_30_p16) c4_B3_sub_30_p17)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩) (by decide +kernel) c4_B3_sub_30_p18 c4_B3_sub_30_p19) c4_B3_sub_30_p20) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩) (by decide +kernel) c4_B3_sub_30_p21 c4_B3_sub_30_p22) c4_B3_sub_30_p23))))

private theorem c4_B3_sub_31_p0 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 37834570 48192545) (.lf 37834570 48192545)) (.spC (.lf 37613531 47824146) (.lf 37613531 47824146))) (.spC (.spC (.lf 37393673 47494019) (.lf 37393673 47494019)) (.spC (.lf 37211443 47202451) (.lf 37211443 47202451)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_31_p1 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 37030611 46912626) (.lf 37030611 46912626)) (.spC (.lf 36886242 46659981) (.lf 36886242 46659981))) (.spC (.spC (.lf 36742435 46408318) (.lf 36742435 46408318)) (.spC (.lf 36599190 46157639) (.lf 36599190 46157639)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_31_p2 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 36458770 45946735) (.lf 36458770 45946735)) (.spC (.lf 36352062 45733318) (.spT (.lf 36337423 36337423) (.lf 36316562 45697818)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_31_p3 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36255445 36255445) (.lf 36263293 45608980)) (.spT (.lf 36176024 36176024) (.lf 36210199 45502791))) (.spC (.spT (.lf 36099067 36099067) (.lf 36139614 45414543)) (.spT (.lf 36024487 36024487) (.lf 36104322 45326311)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_31_p4 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35952201 35952201) (.lf 36051603 45255874)) (.spT (.lf 35882130 35882130) (.lf 36016413 45167900))) (.spC (.spT (.lf 35814197 35814197) (.lf 35981258 45097590)) (.spT (.lf 35748330 35748330) (.lf 35928577 45027348)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_31_p5 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35684459 35684459) (.lf 35893593 44939820)) (.spT (.lf 35622519 35622519) (.lf 35858574 44869784))) (.spC (.spT (.lf 35562445 35562445) (.lf 35806081 44799816)) (.spT (.lf 35504178 35504178) (.lf 35771132 44729916)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_31 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37834570 48192545) (.lf 37834570 48192545)) (.spC (.lf 37613531 47824146) (.lf 37613531 47824146))) (.spC (.spC (.lf 37393673 47494019) (.lf 37393673 47494019)) (.spC (.lf 37211443 47202451) (.lf 37211443 47202451)))) (.spC (.spC (.spC (.lf 37030611 46912626) (.lf 37030611 46912626)) (.spC (.lf 36886242 46659981) (.lf 36886242 46659981))) (.spC (.spC (.lf 36742435 46408318) (.lf 36742435 46408318)) (.spC (.lf 36599190 46157639) (.lf 36599190 46157639))))) (.spC (.spC (.spC (.spC (.lf 36458770 45946735) (.lf 36458770 45946735)) (.spC (.lf 36352062 45733318) (.spT (.lf 36337423 36337423) (.lf 36316562 45697818)))) (.spC (.spC (.spT (.lf 36255445 36255445) (.lf 36263293 45608980)) (.spT (.lf 36176024 36176024) (.lf 36210199 45502791))) (.spC (.spT (.lf 36099067 36099067) (.lf 36139614 45414543)) (.spT (.lf 36024487 36024487) (.lf 36104322 45326311))))) (.spC (.spC (.spC (.spT (.lf 35952201 35952201) (.lf 36051603 45255874)) (.spT (.lf 35882130 35882130) (.lf 36016413 45167900))) (.spC (.spT (.lf 35814197 35814197) (.lf 35981258 45097590)) (.spT (.lf 35748330 35748330) (.lf 35928577 45027348)))) (.spC (.spC (.spT (.lf 35684459 35684459) (.lf 35893593 44939820)) (.spT (.lf 35622519 35622519) (.lf 35858574 44869784))) (.spC (.spT (.lf 35562445 35562445) (.lf 35806081 44799816)) (.spT (.lf 35504178 35504178) (.lf 35771132 44729916))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B3_sub_31_p0 c4_B3_sub_31_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B3_sub_31_p2 c4_B3_sub_31_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B3_sub_31_p4 c4_B3_sub_31_p5)))

private theorem c4_B3_sub_32_p0 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35447658 35447658) (.lf 35746852 44657938)) (.spT (.lf 35392830 35392830) (.lf 35711960 44605600))) (.spC (.spT (.lf 35339640 35339640) (.lf 35677102 44535884)) (.spT (.lf 35288038 35288038) (.lf 35642278 44483648)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_32_p1 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35237974 35237974) (.lf 35624942 44431548)) (.spT (.lf 35189400 35189400) (.lf 35590169 44362002))) (.spC (.spT (.lf 35142272 35142272) (.lf 35555422 44309851)) (.spT (.lf 35096545 35096545) (.lf 35538061 44257768)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_32_p2 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35052179 35052179) (.lf 35520868 44206022)) (.spT (.lf 35009132 35009132) (.lf 35486214 44154040))) (.spC (.spT (.lf 34967366 34967366) (.lf 35451559 44102025)) (.spT (.lf 34926843 34926843) (.lf 35451559 44067404)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_32_p3 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34887529 34887529) (.lf 35417032 44015642)) (.spT (.lf 34849387 34849387) (.lf 35399738 43963761))) (.spC (.spT (.lf 34812386 34812386) (.lf 35382461 43929200)) (.spT (.lf 34776493 34776493) (.lf 35365185 43877370)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_32_p4 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34741676 34741676) (.lf 35348059 43843346)) (.spT (.lf 34707907 34707907) (.lf 35330808 43808843))) (.spC (.spT (.lf 34675157 34675157) (.lf 35313556 43774332)) (.spT (.lf 34643398 34643398) (.lf 35313556 43739846)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_32_p5 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34612603 34612603) (.lf 35296330 43705377)) (.spT (.lf 34582746 34582746) (.lf 35279104 43653698))) (.spC (.spT (.lf 34553803 34553803) (.lf 35261878 43619246)) (.spT (.lf 34525750 34525750) (.lf 35261878 43602020)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_32_p6 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34498563 34498563) (.lf 35244685 43567643)) (.spT (.lf 34472219 34472219) (.lf 35227476 43533225))) (.spC (.spT (.lf 34446698 34446698) (.lf 35227485 43498831)) (.spT (.lf 34421978 34421978) (.lf 35210284 43481630)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_32_p7 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34398038 34398038) (.lf 35210292 43447262)) (.spT (.lf 34374860 34374860) (.lf 35193099 43412877))) (.spC (.spT (.lf 34352425 34352425) (.lf 35193099 43395676)) (.spT (.lf 34330712 34330712) (.lf 35193099 43378492)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_32 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 35447658 35447658) (.lf 35746852 44657938)) (.spT (.lf 35392830 35392830) (.lf 35711960 44605600))) (.spC (.spT (.lf 35339640 35339640) (.lf 35677102 44535884)) (.spT (.lf 35288038 35288038) (.lf 35642278 44483648)))) (.spC (.spC (.spT (.lf 35237974 35237974) (.lf 35624942 44431548)) (.spT (.lf 35189400 35189400) (.lf 35590169 44362002))) (.spC (.spT (.lf 35142272 35142272) (.lf 35555422 44309851)) (.spT (.lf 35096545 35096545) (.lf 35538061 44257768))))) (.spC (.spC (.spC (.spT (.lf 35052179 35052179) (.lf 35520868 44206022)) (.spT (.lf 35009132 35009132) (.lf 35486214 44154040))) (.spC (.spT (.lf 34967366 34967366) (.lf 35451559 44102025)) (.spT (.lf 34926843 34926843) (.lf 35451559 44067404)))) (.spC (.spC (.spT (.lf 34887529 34887529) (.lf 35417032 44015642)) (.spT (.lf 34849387 34849387) (.lf 35399738 43963761))) (.spC (.spT (.lf 34812386 34812386) (.lf 35382461 43929200)) (.spT (.lf 34776493 34776493) (.lf 35365185 43877370)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34741676 34741676) (.lf 35348059 43843346)) (.spT (.lf 34707907 34707907) (.lf 35330808 43808843))) (.spC (.spT (.lf 34675157 34675157) (.lf 35313556 43774332)) (.spT (.lf 34643398 34643398) (.lf 35313556 43739846)))) (.spC (.spC (.spT (.lf 34612603 34612603) (.lf 35296330 43705377)) (.spT (.lf 34582746 34582746) (.lf 35279104 43653698))) (.spC (.spT (.lf 34553803 34553803) (.lf 35261878 43619246)) (.spT (.lf 34525750 34525750) (.lf 35261878 43602020))))) (.spC (.spC (.spC (.spT (.lf 34498563 34498563) (.lf 35244685 43567643)) (.spT (.lf 34472219 34472219) (.lf 35227476 43533225))) (.spC (.spT (.lf 34446698 34446698) (.lf 35227485 43498831)) (.spT (.lf 34421978 34421978) (.lf 35210284 43481630)))) (.spC (.spC (.spT (.lf 34398038 34398038) (.lf 35210292 43447262)) (.spT (.lf 34374860 34374860) (.lf 35193099 43412877))) (.spC (.spT (.lf 34352425 34352425) (.lf 35193099 43395676)) (.spT (.lf 34330712 34330712) (.lf 35193099 43378492))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B3_sub_32_p0 c4_B3_sub_32_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B3_sub_32_p2 c4_B3_sub_32_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B3_sub_32_p4 c4_B3_sub_32_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B3_sub_32_p6 c4_B3_sub_32_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9966076 9966076) (.lf 10034062 12331978)) (.spT (.lf 9951270 9951270) (.lf 10014426 12312342))) (.lf 12314577 15150467)) (.spT (.spC (.spT (.lf 9936524 9936524) (.lf 10005402 12298563)) (.spT (.lf 9921838 9921838) (.lf 9990774 12279059))) (.lf 12290336 15126226))) (.lf 21522143 26493587)) (.spT (.spC (.spT (.spC (.spT (.lf 9907212 9907212) (.lf 9981950 12265402)) (.spT (.lf 9892645 9892645) (.lf 9967336 12245915))) (.lf 12279482 15095438)) (.spT (.spC (.spT (.lf 9878137 9878137) (.lf 9952768 12231273)) (.spT (.lf 9863687 9863687) (.lf 9947906 12221549))) (.lf 12255545 15065518))) (.lf 21480149 26416555))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9849296 9849296) (.lf 9933343 12205914)) (.spT (.lf 9834962 9834962) (.lf 9913923 12186494))) (.lf 12237604 15036009)) (.spT (.spC (.spT (.lf 9820686 9820686) (.lf 9909116 12170773)) (.spT (.lf 9806467 9806467) (.lf 9894579 12156237))) (.lf 12213726 15000192))) (.lf 21427778 26419131)) (.spT (.spC (.spT (.spC (.spT (.lf 9792305 9792305) (.lf 9889769 12140812)) (.spT (.lf 9778199 9778199) (.lf 9870434 12121477))) (.lf 12183922 14977084)) (.spT (.spC (.spT (.lf 9764149 9764149) (.lf 9866204 12109117)) (.spT (.lf 9750155 9750155) (.lf 9846990 12089903))) (.lf 12166039 14941319))) (.lf 21396405 26361486)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9736217 9736217) (.lf 9837538 12073705)) (.spT (.lf 9722334 9722334) (.lf 9827945 12059315))) (.lf 12148434 14920994)) (.spT (.spC (.spT (.lf 9708505 9708505) (.lf 9813499 12043616)) (.spT (.lf 9694731 9694731) (.lf 9803925 12029255))) (.lf 12124661 14885333))) (.lf 21334086 26296012)) (.spT (.spC (.spT (.spC (.spT (.lf 9681011 9681011) (.lf 9794217 12017085)) (.spT (.lf 9667345 9667345) (.lf 9779877 12002745))) (.lf 12106743 14859383)) (.spT (.spC (.spT (.lf 9653732 9653732) (.lf 9761136 11978906)) (.spT (.lf 9640173 9640173) (.lf 9761136 11969410))) (.lf 12083143 14829883))) (.lf 21357772 26235869))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9626666 9626666) (.lf 9742089 11953940)) (.spT (.lf 9613212 9613212) (.lf 9732613 11934986))) (.lf 12059566 14799354)) (.spT (.spC (.spT (.lf 9599810 9599810) (.lf 9727819 11928666)) (.spT (.lf 9586461 9586461) (.lf 9708893 11909740))) (.lf 12041901 14769912))) (.lf 21316099 26224718)) (.spT (.spC (.spT (.spC (.spT (.lf 9573163 9573163) (.lf 9694687 11894009)) (.spT (.lf 9559916 9559916) (.lf 9694687 11875111))) (.lf 12024282 14749445)) (.spT (.spC (.spT (.lf 9546720 9546720) (.lf 9675734 11864329)) (.spT (.lf 9533575 9533575) (.lf 9675734 11845468))) (.lf 12000774 14714183))) (.lf 21274506 26164682))))) = true) ∧
    (evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37834570 48192545) (.lf 37834570 48192545)) (.spC (.lf 37613531 47824146) (.lf 37613531 47824146))) (.spC (.spC (.lf 37393673 47494019) (.lf 37393673 47494019)) (.spC (.lf 37211443 47202451) (.lf 37211443 47202451)))) (.spC (.spC (.spC (.lf 37030611 46912626) (.lf 37030611 46912626)) (.spC (.lf 36886242 46659981) (.lf 36886242 46659981))) (.spC (.spC (.lf 36742435 46408318) (.lf 36742435 46408318)) (.spC (.lf 36599190 46157639) (.lf 36599190 46157639))))) (.spC (.spC (.spC (.spC (.lf 36458770 45946735) (.lf 36458770 45946735)) (.spC (.lf 36352062 45733318) (.spT (.lf 36337423 36337423) (.lf 36316562 45697818)))) (.spC (.spC (.spT (.lf 36255445 36255445) (.lf 36263293 45608980)) (.spT (.lf 36176024 36176024) (.lf 36210199 45502791))) (.spC (.spT (.lf 36099067 36099067) (.lf 36139614 45414543)) (.spT (.lf 36024487 36024487) (.lf 36104322 45326311))))) (.spC (.spC (.spC (.spT (.lf 35952201 35952201) (.lf 36051603 45255874)) (.spT (.lf 35882130 35882130) (.lf 36016413 45167900))) (.spC (.spT (.lf 35814197 35814197) (.lf 35981258 45097590)) (.spT (.lf 35748330 35748330) (.lf 35928577 45027348)))) (.spC (.spC (.spT (.lf 35684459 35684459) (.lf 35893593 44939820)) (.spT (.lf 35622519 35622519) (.lf 35858574 44869784))) (.spC (.spT (.lf 35562445 35562445) (.lf 35806081 44799816)) (.spT (.lf 35504178 35504178) (.lf 35771132 44729916))))))) = true) ∧
    (evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 35447658 35447658) (.lf 35746852 44657938)) (.spT (.lf 35392830 35392830) (.lf 35711960 44605600))) (.spC (.spT (.lf 35339640 35339640) (.lf 35677102 44535884)) (.spT (.lf 35288038 35288038) (.lf 35642278 44483648)))) (.spC (.spC (.spT (.lf 35237974 35237974) (.lf 35624942 44431548)) (.spT (.lf 35189400 35189400) (.lf 35590169 44362002))) (.spC (.spT (.lf 35142272 35142272) (.lf 35555422 44309851)) (.spT (.lf 35096545 35096545) (.lf 35538061 44257768))))) (.spC (.spC (.spC (.spT (.lf 35052179 35052179) (.lf 35520868 44206022)) (.spT (.lf 35009132 35009132) (.lf 35486214 44154040))) (.spC (.spT (.lf 34967366 34967366) (.lf 35451559 44102025)) (.spT (.lf 34926843 34926843) (.lf 35451559 44067404)))) (.spC (.spC (.spT (.lf 34887529 34887529) (.lf 35417032 44015642)) (.spT (.lf 34849387 34849387) (.lf 35399738 43963761))) (.spC (.spT (.lf 34812386 34812386) (.lf 35382461 43929200)) (.spT (.lf 34776493 34776493) (.lf 35365185 43877370)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34741676 34741676) (.lf 35348059 43843346)) (.spT (.lf 34707907 34707907) (.lf 35330808 43808843))) (.spC (.spT (.lf 34675157 34675157) (.lf 35313556 43774332)) (.spT (.lf 34643398 34643398) (.lf 35313556 43739846)))) (.spC (.spC (.spT (.lf 34612603 34612603) (.lf 35296330 43705377)) (.spT (.lf 34582746 34582746) (.lf 35279104 43653698))) (.spC (.spT (.lf 34553803 34553803) (.lf 35261878 43619246)) (.spT (.lf 34525750 34525750) (.lf 35261878 43602020))))) (.spC (.spC (.spC (.spT (.lf 34498563 34498563) (.lf 35244685 43567643)) (.spT (.lf 34472219 34472219) (.lf 35227476 43533225))) (.spC (.spT (.lf 34446698 34446698) (.lf 35227485 43498831)) (.spT (.lf 34421978 34421978) (.lf 35210284 43481630)))) (.spC (.spC (.spT (.lf 34398038 34398038) (.lf 35210292 43447262)) (.spT (.lf 34374860 34374860) (.lf 35193099 43412877))) (.spC (.spT (.lf 34352425 34352425) (.lf 35193099 43395676)) (.spT (.lf 34330712 34330712) (.lf 35193099 43378492))))))) = true) :=
  ⟨c4_B3_sub_30, c4_B3_sub_31, c4_B3_sub_32⟩
