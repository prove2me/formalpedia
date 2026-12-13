-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:03.348648+00:00
-- url     : https://prove2.me/submissions/6851017a-9b3c-4d2b-b438-f40f9422798b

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_99_p0 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16053937 18249026) (.lf 18638584 21161305)) (.spT (.lf 16053937 18194367) (.lf 18638584 21143050))) (.lf 28923541 32879524)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p1 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16061814 18205574) (.lf 18647730 21119282)) (.spT (.lf 16046098 18171932) (.lf 18629483 21082789))) (.lf 28909418 32795287)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p2 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16046129 18144329) (.lf 18629519 21055191)) (.spT (.lf 16046129 18126100) (.lf 18629519 21036963))) (.lf 28881187 32719794)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p3 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16036572 18097167) (.lf 18618424 21006296)) (.spT (.lf 16036572 18079038) (.lf 18618424 20988167))) (.lf 28959898 32647252)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p4 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16030489 18042685) (.lf 18611361 20950710)) (.spT (.lf 16030489 18015369) (.lf 18611361 20923394))) (.lf 28945812 32574906)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p5 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16022658 17988916) (.lf 18602269 20895521)) (.spT (.lf 16022658 17997946) (.lf 18602269 20868218))) (.lf 28838942 32421308)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p6 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16006995 17967636) (.lf 18584085 20835103)) (.spT (.lf 16006995 17949434) (.lf 18584085 20816901))) (.lf 28838969 32351800)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p7 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16006274 17928301) (.lf 18583248 20795638)) (.spT (.lf 15998458 17902480) (.lf 18574174 20768417))) (.lf 28824888 32279446)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p8 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15998561 17875687) (.lf 18574293 20741642)) (.spT (.lf 15998561 17857548) (.lf 18574293 20723504))) (.lf 28810998 32219916)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p9 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15997603 17836284) (.lf 18573181 20702067)) (.spT (.lf 15989815 17801509) (.lf 18564139 20665898))) (.lf 28843228 32147632)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p10 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15989788 17782537) (.lf 18564108 20646920)) (.spT (.lf 15989788 17764461) (.lf 18564108 20628844))) (.lf 28875412 32086894)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p11 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15982003 17735126) (.lf 18555070 20598115)) (.spT (.lf 15974219 17709406) (.lf 18546032 20571001))) (.lf 28782863 31936501)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p12 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16004300 17718428) (.lf 18538917 20542716)) (.spT (.lf 15983730 17697504) (.lf 18557075 20524558))) (.lf 28768877 31864571)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p13 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16002662 17679178) (.lf 18537020 20503177)) (.spT (.lf 16010460 17650700) (.lf 18546054 20476076))) (.lf 28768877 31806784)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p14 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15974219 17622780) (.lf 18546032 20448152)) (.spT (.lf 15994852 17607473) (.lf 18527973 20430094))) (.lf 28847296 31746243)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_99_p15 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16002647 17584427) (.lf 18537002 20408424)) (.spT (.lf 15994852 17567744) (.lf 18527973 20390365))) (.lf 28847296 31688456)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_99 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16053937 18249026) (.lf 18638584 21161305)) (.spT (.lf 16053937 18194367) (.lf 18638584 21143050))) (.lf 28923541 32879524)) (.spT (.spC (.spT (.lf 16061814 18205574) (.lf 18647730 21119282)) (.spT (.lf 16046098 18171932) (.lf 18629483 21082789))) (.lf 28909418 32795287))) (.spC (.spT (.spC (.spT (.lf 16046129 18144329) (.lf 18629519 21055191)) (.spT (.lf 16046129 18126100) (.lf 18629519 21036963))) (.lf 28881187 32719794)) (.spT (.spC (.spT (.lf 16036572 18097167) (.lf 18618424 21006296)) (.spT (.lf 16036572 18079038) (.lf 18618424 20988167))) (.lf 28959898 32647252)))) (.spC (.spC (.spT (.spC (.spT (.lf 16030489 18042685) (.lf 18611361 20950710)) (.spT (.lf 16030489 18015369) (.lf 18611361 20923394))) (.lf 28945812 32574906)) (.spT (.spC (.spT (.lf 16022658 17988916) (.lf 18602269 20895521)) (.spT (.lf 16022658 17997946) (.lf 18602269 20868218))) (.lf 28838942 32421308))) (.spC (.spT (.spC (.spT (.lf 16006995 17967636) (.lf 18584085 20835103)) (.spT (.lf 16006995 17949434) (.lf 18584085 20816901))) (.lf 28838969 32351800)) (.spT (.spC (.spT (.lf 16006274 17928301) (.lf 18583248 20795638)) (.spT (.lf 15998458 17902480) (.lf 18574174 20768417))) (.lf 28824888 32279446))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15998561 17875687) (.lf 18574293 20741642)) (.spT (.lf 15998561 17857548) (.lf 18574293 20723504))) (.lf 28810998 32219916)) (.spT (.spC (.spT (.lf 15997603 17836284) (.lf 18573181 20702067)) (.spT (.lf 15989815 17801509) (.lf 18564139 20665898))) (.lf 28843228 32147632))) (.spC (.spT (.spC (.spT (.lf 15989788 17782537) (.lf 18564108 20646920)) (.spT (.lf 15989788 17764461) (.lf 18564108 20628844))) (.lf 28875412 32086894)) (.spT (.spC (.spT (.lf 15982003 17735126) (.lf 18555070 20598115)) (.spT (.lf 15974219 17709406) (.lf 18546032 20571001))) (.lf 28782863 31936501)))) (.spC (.spC (.spT (.spC (.spT (.lf 16004300 17718428) (.lf 18538917 20542716)) (.spT (.lf 15983730 17697504) (.lf 18557075 20524558))) (.lf 28768877 31864571)) (.spT (.spC (.spT (.lf 16002662 17679178) (.lf 18537020 20503177)) (.spT (.lf 16010460 17650700) (.lf 18546054 20476076))) (.lf 28768877 31806784))) (.spC (.spT (.spC (.spT (.lf 15974219 17622780) (.lf 18546032 20448152)) (.spT (.lf 15994852 17607473) (.lf 18527973 20430094))) (.lf 28847296 31746243)) (.spT (.spC (.spT (.lf 16002647 17584427) (.lf 18537002 20408424)) (.spT (.lf 15994852 17567744) (.lf 18527973 20390365))) (.lf 28847296 31688456)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B13_sub_99_p0 c4_B13_sub_99_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B13_sub_99_p2 c4_B13_sub_99_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B13_sub_99_p4 c4_B13_sub_99_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B13_sub_99_p6 c4_B13_sub_99_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B13_sub_99_p8 c4_B13_sub_99_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B13_sub_99_p10 c4_B13_sub_99_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B13_sub_99_p12 c4_B13_sub_99_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B13_sub_99_p14 c4_B13_sub_99_p15))))

private theorem c4_B13_sub_100_p0 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16002616 17547311) (.lf 18536967 20371302)) (.spT (.lf 15966411 17529261) (.lf 18536967 20353252))) (.lf 28833196 31627771)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p1 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15987034 17492302) (.lf 18518917 20313543)) (.spT (.lf 15922450 17472877) (.lf 18527942 20295493))) (.lf 28833196 31570013)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p2 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15922450 17451218) (.lf 18527942 20273834)) (.spT (.lf 15987034 17434543) (.lf 18518917 20255784))) (.lf 28833196 31512254)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p3 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15922450 17414035) (.lf 18527942 20236652)) (.spT (.lf 15987034 17388336) (.lf 18518917 20209577))) (.lf 28740782 31373633)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p4 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15979232 17370846) (.lf 18509879 20190710)) (.spT (.lf 15922431 17350056) (.lf 18527920 20172669))) (.lf 28726756 31313235)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p5 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15924137 17330180) (.lf 18529905 20153095)) (.spT (.lf 15924137 17312049) (.lf 18529905 20134964))) (.lf 28726756 31255505)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p6 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15980867 17359069) (.lf 18511774 20106910)) (.spT (.lf 15980867 17340938) (.lf 18511774 20088779))) (.lf 28726756 31209320)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p7 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15980867 17319469) (.lf 18511774 20067311)) (.spT (.lf 15980867 17301338) (.lf 18511774 20049180))) (.lf 28726756 31151590)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p8 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15980867 17272879) (.lf 18511774 20020720)) (.spT (.lf 15980867 17254748) (.lf 18511774 20002589))) (.lf 28726756 31104999)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p9 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15987953 17243562) (.lf 18519982 19992621)) (.spT (.lf 15987953 17216433) (.lf 18519982 19965493))) (.lf 28772940 31058814)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p10 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15987953 17204887) (.lf 18519982 19953946)) (.spT (.lf 15987953 17177758) (.lf 18519982 19926818))) (.lf 28772940 31001084)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p11 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15987953 17158702) (.lf 18519982 19907762)) (.spT (.lf 15987953 17140616) (.lf 18519982 19889676))) (.lf 28772940 30908715)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p12 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15995745 17126635) (.lf 18529008 19877035)) (.spT (.lf 15995745 17108540) (.lf 18529008 19858940))) (.lf 28740755 30819047)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p13 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15995737 17087795) (.lf 18528999 19838193)) (.spT (.lf 15987923 17061983) (.lf 18519947 19811038))) (.lf 28754782 30775523)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p14 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15931905 17051741) (.lf 18538944 19803615)) (.spT (.lf 15996493 17034947) (.lf 18529874 19785475))) (.lf 28740769 30726613)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_100_p15 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15996473 17022337) (.lf 18529852 19772862)) (.spT (.lf 15996473 17004188) (.lf 18529852 19754713))) (.lf 28754809 30683047)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_100 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16002616 17547311) (.lf 18536967 20371302)) (.spT (.lf 15966411 17529261) (.lf 18536967 20353252))) (.lf 28833196 31627771)) (.spT (.spC (.spT (.lf 15987034 17492302) (.lf 18518917 20313543)) (.spT (.lf 15922450 17472877) (.lf 18527942 20295493))) (.lf 28833196 31570013))) (.spC (.spT (.spC (.spT (.lf 15922450 17451218) (.lf 18527942 20273834)) (.spT (.lf 15987034 17434543) (.lf 18518917 20255784))) (.lf 28833196 31512254)) (.spT (.spC (.spT (.lf 15922450 17414035) (.lf 18527942 20236652)) (.spT (.lf 15987034 17388336) (.lf 18518917 20209577))) (.lf 28740782 31373633)))) (.spC (.spC (.spT (.spC (.spT (.lf 15979232 17370846) (.lf 18509879 20190710)) (.spT (.lf 15922431 17350056) (.lf 18527920 20172669))) (.lf 28726756 31313235)) (.spT (.spC (.spT (.lf 15924137 17330180) (.lf 18529905 20153095)) (.spT (.lf 15924137 17312049) (.lf 18529905 20134964))) (.lf 28726756 31255505))) (.spC (.spT (.spC (.spT (.lf 15980867 17359069) (.lf 18511774 20106910)) (.spT (.lf 15980867 17340938) (.lf 18511774 20088779))) (.lf 28726756 31209320)) (.spT (.spC (.spT (.lf 15980867 17319469) (.lf 18511774 20067311)) (.spT (.lf 15980867 17301338) (.lf 18511774 20049180))) (.lf 28726756 31151590))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15980867 17272879) (.lf 18511774 20020720)) (.spT (.lf 15980867 17254748) (.lf 18511774 20002589))) (.lf 28726756 31104999)) (.spT (.spC (.spT (.lf 15987953 17243562) (.lf 18519982 19992621)) (.spT (.lf 15987953 17216433) (.lf 18519982 19965493))) (.lf 28772940 31058814))) (.spC (.spT (.spC (.spT (.lf 15987953 17204887) (.lf 18519982 19953946)) (.spT (.lf 15987953 17177758) (.lf 18519982 19926818))) (.lf 28772940 31001084)) (.spT (.spC (.spT (.lf 15987953 17158702) (.lf 18519982 19907762)) (.spT (.lf 15987953 17140616) (.lf 18519982 19889676))) (.lf 28772940 30908715)))) (.spC (.spC (.spT (.spC (.spT (.lf 15995745 17126635) (.lf 18529008 19877035)) (.spT (.lf 15995745 17108540) (.lf 18529008 19858940))) (.lf 28740755 30819047)) (.spT (.spC (.spT (.lf 15995737 17087795) (.lf 18528999 19838193)) (.spT (.lf 15987923 17061983) (.lf 18519947 19811038))) (.lf 28754782 30775523))) (.spC (.spT (.spC (.spT (.lf 15931905 17051741) (.lf 18538944 19803615)) (.spT (.lf 15996493 17034947) (.lf 18529874 19785475))) (.lf 28740769 30726613)) (.spT (.spC (.spT (.lf 15996473 17022337) (.lf 18529852 19772862)) (.spT (.lf 15996473 17004188) (.lf 18529852 19754713))) (.lf 28754809 30683047)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B13_sub_100_p0 c4_B13_sub_100_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B13_sub_100_p2 c4_B13_sub_100_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B13_sub_100_p4 c4_B13_sub_100_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B13_sub_100_p6 c4_B13_sub_100_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B13_sub_100_p8 c4_B13_sub_100_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B13_sub_100_p10 c4_B13_sub_100_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B13_sub_100_p12 c4_B13_sub_100_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B13_sub_100_p14 c4_B13_sub_100_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16053937 18249026) (.lf 18638584 21161305)) (.spT (.lf 16053937 18194367) (.lf 18638584 21143050))) (.lf 28923541 32879524)) (.spT (.spC (.spT (.lf 16061814 18205574) (.lf 18647730 21119282)) (.spT (.lf 16046098 18171932) (.lf 18629483 21082789))) (.lf 28909418 32795287))) (.spC (.spT (.spC (.spT (.lf 16046129 18144329) (.lf 18629519 21055191)) (.spT (.lf 16046129 18126100) (.lf 18629519 21036963))) (.lf 28881187 32719794)) (.spT (.spC (.spT (.lf 16036572 18097167) (.lf 18618424 21006296)) (.spT (.lf 16036572 18079038) (.lf 18618424 20988167))) (.lf 28959898 32647252)))) (.spC (.spC (.spT (.spC (.spT (.lf 16030489 18042685) (.lf 18611361 20950710)) (.spT (.lf 16030489 18015369) (.lf 18611361 20923394))) (.lf 28945812 32574906)) (.spT (.spC (.spT (.lf 16022658 17988916) (.lf 18602269 20895521)) (.spT (.lf 16022658 17997946) (.lf 18602269 20868218))) (.lf 28838942 32421308))) (.spC (.spT (.spC (.spT (.lf 16006995 17967636) (.lf 18584085 20835103)) (.spT (.lf 16006995 17949434) (.lf 18584085 20816901))) (.lf 28838969 32351800)) (.spT (.spC (.spT (.lf 16006274 17928301) (.lf 18583248 20795638)) (.spT (.lf 15998458 17902480) (.lf 18574174 20768417))) (.lf 28824888 32279446))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15998561 17875687) (.lf 18574293 20741642)) (.spT (.lf 15998561 17857548) (.lf 18574293 20723504))) (.lf 28810998 32219916)) (.spT (.spC (.spT (.lf 15997603 17836284) (.lf 18573181 20702067)) (.spT (.lf 15989815 17801509) (.lf 18564139 20665898))) (.lf 28843228 32147632))) (.spC (.spT (.spC (.spT (.lf 15989788 17782537) (.lf 18564108 20646920)) (.spT (.lf 15989788 17764461) (.lf 18564108 20628844))) (.lf 28875412 32086894)) (.spT (.spC (.spT (.lf 15982003 17735126) (.lf 18555070 20598115)) (.spT (.lf 15974219 17709406) (.lf 18546032 20571001))) (.lf 28782863 31936501)))) (.spC (.spC (.spT (.spC (.spT (.lf 16004300 17718428) (.lf 18538917 20542716)) (.spT (.lf 15983730 17697504) (.lf 18557075 20524558))) (.lf 28768877 31864571)) (.spT (.spC (.spT (.lf 16002662 17679178) (.lf 18537020 20503177)) (.spT (.lf 16010460 17650700) (.lf 18546054 20476076))) (.lf 28768877 31806784))) (.spC (.spT (.spC (.spT (.lf 15974219 17622780) (.lf 18546032 20448152)) (.spT (.lf 15994852 17607473) (.lf 18527973 20430094))) (.lf 28847296 31746243)) (.spT (.spC (.spT (.lf 16002647 17584427) (.lf 18537002 20408424)) (.spT (.lf 15994852 17567744) (.lf 18527973 20390365))) (.lf 28847296 31688456)))))) = true) ∧
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16002616 17547311) (.lf 18536967 20371302)) (.spT (.lf 15966411 17529261) (.lf 18536967 20353252))) (.lf 28833196 31627771)) (.spT (.spC (.spT (.lf 15987034 17492302) (.lf 18518917 20313543)) (.spT (.lf 15922450 17472877) (.lf 18527942 20295493))) (.lf 28833196 31570013))) (.spC (.spT (.spC (.spT (.lf 15922450 17451218) (.lf 18527942 20273834)) (.spT (.lf 15987034 17434543) (.lf 18518917 20255784))) (.lf 28833196 31512254)) (.spT (.spC (.spT (.lf 15922450 17414035) (.lf 18527942 20236652)) (.spT (.lf 15987034 17388336) (.lf 18518917 20209577))) (.lf 28740782 31373633)))) (.spC (.spC (.spT (.spC (.spT (.lf 15979232 17370846) (.lf 18509879 20190710)) (.spT (.lf 15922431 17350056) (.lf 18527920 20172669))) (.lf 28726756 31313235)) (.spT (.spC (.spT (.lf 15924137 17330180) (.lf 18529905 20153095)) (.spT (.lf 15924137 17312049) (.lf 18529905 20134964))) (.lf 28726756 31255505))) (.spC (.spT (.spC (.spT (.lf 15980867 17359069) (.lf 18511774 20106910)) (.spT (.lf 15980867 17340938) (.lf 18511774 20088779))) (.lf 28726756 31209320)) (.spT (.spC (.spT (.lf 15980867 17319469) (.lf 18511774 20067311)) (.spT (.lf 15980867 17301338) (.lf 18511774 20049180))) (.lf 28726756 31151590))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15980867 17272879) (.lf 18511774 20020720)) (.spT (.lf 15980867 17254748) (.lf 18511774 20002589))) (.lf 28726756 31104999)) (.spT (.spC (.spT (.lf 15987953 17243562) (.lf 18519982 19992621)) (.spT (.lf 15987953 17216433) (.lf 18519982 19965493))) (.lf 28772940 31058814))) (.spC (.spT (.spC (.spT (.lf 15987953 17204887) (.lf 18519982 19953946)) (.spT (.lf 15987953 17177758) (.lf 18519982 19926818))) (.lf 28772940 31001084)) (.spT (.spC (.spT (.lf 15987953 17158702) (.lf 18519982 19907762)) (.spT (.lf 15987953 17140616) (.lf 18519982 19889676))) (.lf 28772940 30908715)))) (.spC (.spC (.spT (.spC (.spT (.lf 15995745 17126635) (.lf 18529008 19877035)) (.spT (.lf 15995745 17108540) (.lf 18529008 19858940))) (.lf 28740755 30819047)) (.spT (.spC (.spT (.lf 15995737 17087795) (.lf 18528999 19838193)) (.spT (.lf 15987923 17061983) (.lf 18519947 19811038))) (.lf 28754782 30775523))) (.spC (.spT (.spC (.spT (.lf 15931905 17051741) (.lf 18538944 19803615)) (.spT (.lf 15996493 17034947) (.lf 18529874 19785475))) (.lf 28740769 30726613)) (.spT (.spC (.spT (.lf 15996473 17022337) (.lf 18529852 19772862)) (.spT (.lf 15996473 17004188) (.lf 18529852 19754713))) (.lf 28754809 30683047)))))) = true) :=
  ⟨c4_B13_sub_99, c4_B13_sub_100⟩
