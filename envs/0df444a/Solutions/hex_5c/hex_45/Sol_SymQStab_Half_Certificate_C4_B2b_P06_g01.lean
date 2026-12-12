-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P06_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:08:48.665504+00:00
-- url     : https://prove2.me/submissions/e3a01726-a347-44ab-802e-d07f0507aaae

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

private theorem c4_B2b_sub_128_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16914396 16914396) (.lf 19221026 19552970)) (.spT (.lf 16907909 16907909) (.lf 19221026 19543585))) (.lf 30510867 30510867)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16901531 16901531) (.lf 19211641 19531648)) (.spT (.lf 16895261 16895261) (.lf 19211641 19522268))) (.lf 30487851 30487851)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p2 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16889099 16889099) (.lf 19202265 19519718)) (.spT (.lf 16883045 16883045) (.lf 19202265 19510342))) (.lf 30465617 30465617)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p3 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16877098 16877098) (.lf 19191789 19495740)) (.spT (.lf 16871259 16871259) (.lf 19191789 19486387))) (.lf 30444160 30444160)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p4 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16865527 16865527) (.lf 19192898 19483856)) (.spT (.lf 16859902 16859902) (.lf 19183526 19465113))) (.lf 30423477 30423477)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p5 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16854383 16854383) (.lf 19183531 19462567)) (.spT (.lf 16848971 16848971) (.lf 19183531 19453200))) (.lf 30403562 30403562)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p6 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16843664 16843664) (.lf 19174164 19441272)) (.spT (.lf 16838463 16838463) (.lf 19174164 19431909))) (.lf 30384415 30384415)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p7 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16833368 16833368) (.lf 19164801 19419993)) (.spT (.lf 16828379 16828379) (.lf 19164801 19419993))) (.lf 30366030 30366030)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p8 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16823494 16823494) (.lf 19164842 19406598)) (.spT (.lf 16818715 16818715) (.lf 19155485 19397240))) (.lf 30348405 30348405)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p9 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16814040 16814040) (.lf 19155489 19394688)) (.spT (.lf 16809470 16809470) (.lf 19155489 19385335))) (.lf 30331537 30331537)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p10 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16805004 16805004) (.lf 19155485 19382741)) (.spT (.lf 16800643 16800643) (.lf 19155485 19373388))) (.lf 30315422 30315422)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p11 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16796385 16796385) (.lf 19146136 19361484)) (.spT (.lf 16792231 16792231) (.lf 19146136 19352135))) (.lf 30300059 30300059)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p12 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16788181 16788181) (.lf 19146127 19349509)) (.spT (.lf 16784234 16784234) (.lf 19136778 19340160))) (.lf 30285444 30285444)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p13 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16780390 16780390) (.lf 19136778 19328252)) (.spT (.lf 16776650 16776650) (.lf 19136778 19328252))) (.lf 30271575 30271575)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p14 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16773013 16773013) (.lf 19136783 19316326)) (.spT (.lf 16769478 16769478) (.lf 19136783 19316326))) (.lf 30258450 30258450)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_128_p15 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16766046 16766046) (.lf 19136783 19311153)) (.spT (.lf 16762717 16762717) (.lf 19136783 19301808))) (.lf 30246066 30246066)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_128 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16914396 16914396) (.lf 19221026 19552970)) (.spT (.lf 16907909 16907909) (.lf 19221026 19543585))) (.lf 30510867 30510867)) (.spT (.spC (.spT (.lf 16901531 16901531) (.lf 19211641 19531648)) (.spT (.lf 16895261 16895261) (.lf 19211641 19522268))) (.lf 30487851 30487851))) (.spC (.spT (.spC (.spT (.lf 16889099 16889099) (.lf 19202265 19519718)) (.spT (.lf 16883045 16883045) (.lf 19202265 19510342))) (.lf 30465617 30465617)) (.spT (.spC (.spT (.lf 16877098 16877098) (.lf 19191789 19495740)) (.spT (.lf 16871259 16871259) (.lf 19191789 19486387))) (.lf 30444160 30444160)))) (.spC (.spC (.spT (.spC (.spT (.lf 16865527 16865527) (.lf 19192898 19483856)) (.spT (.lf 16859902 16859902) (.lf 19183526 19465113))) (.lf 30423477 30423477)) (.spT (.spC (.spT (.lf 16854383 16854383) (.lf 19183531 19462567)) (.spT (.lf 16848971 16848971) (.lf 19183531 19453200))) (.lf 30403562 30403562))) (.spC (.spT (.spC (.spT (.lf 16843664 16843664) (.lf 19174164 19441272)) (.spT (.lf 16838463 16838463) (.lf 19174164 19431909))) (.lf 30384415 30384415)) (.spT (.spC (.spT (.lf 16833368 16833368) (.lf 19164801 19419993)) (.spT (.lf 16828379 16828379) (.lf 19164801 19419993))) (.lf 30366030 30366030))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16823494 16823494) (.lf 19164842 19406598)) (.spT (.lf 16818715 16818715) (.lf 19155485 19397240))) (.lf 30348405 30348405)) (.spT (.spC (.spT (.lf 16814040 16814040) (.lf 19155489 19394688)) (.spT (.lf 16809470 16809470) (.lf 19155489 19385335))) (.lf 30331537 30331537))) (.spC (.spT (.spC (.spT (.lf 16805004 16805004) (.lf 19155485 19382741)) (.spT (.lf 16800643 16800643) (.lf 19155485 19373388))) (.lf 30315422 30315422)) (.spT (.spC (.spT (.lf 16796385 16796385) (.lf 19146136 19361484)) (.spT (.lf 16792231 16792231) (.lf 19146136 19352135))) (.lf 30300059 30300059)))) (.spC (.spC (.spT (.spC (.spT (.lf 16788181 16788181) (.lf 19146127 19349509)) (.spT (.lf 16784234 16784234) (.lf 19136778 19340160))) (.lf 30285444 30285444)) (.spT (.spC (.spT (.lf 16780390 16780390) (.lf 19136778 19328252)) (.spT (.lf 16776650 16776650) (.lf 19136778 19328252))) (.lf 30271575 30271575))) (.spC (.spT (.spC (.spT (.lf 16773013 16773013) (.lf 19136783 19316326)) (.spT (.lf 16769478 16769478) (.lf 19136783 19316326))) (.lf 30258450 30258450)) (.spT (.spC (.spT (.lf 16766046 16766046) (.lf 19136783 19311153)) (.spT (.lf 16762717 16762717) (.lf 19136783 19301808))) (.lf 30246066 30246066)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B2b_sub_128_p0 c4_B2b_sub_128_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B2b_sub_128_p2 c4_B2b_sub_128_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B2b_sub_128_p4 c4_B2b_sub_128_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B2b_sub_128_p6 c4_B2b_sub_128_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B2b_sub_128_p8 c4_B2b_sub_128_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B2b_sub_128_p10 c4_B2b_sub_128_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B2b_sub_128_p12 c4_B2b_sub_128_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B2b_sub_128_p14 c4_B2b_sub_128_p15))))

private theorem c4_B2b_sub_129_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16759489 16759489) (.lf 19127470 19290154)) (.spT (.lf 16756365 16756365) (.lf 19127470 19290154))) (.lf 30234421 30234421)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16753342 16753342) (.lf 19127475 19278252)) (.spT (.lf 16750421 16750421) (.lf 19127475 19278252))) (.lf 30223514 30223514)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p2 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16747602 16747602) (.lf 19127475 19266316)) (.spT (.lf 16744885 16744885) (.lf 19127475 19266316))) (.lf 30213342 30213342)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p3 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16742269 16742269) (.lf 19127475 19254391)) (.spT (.lf 16739755 16739755) (.lf 19127475 19254391))) (.lf 30203904 30203904)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p4 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16737342 16737342) (.lf 19127475 19251846)) (.spT (.lf 16735031 16735031) (.lf 19127475 19242507))) (.lf 30195198 30195198)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p5 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16732821 16732821) (.lf 19127475 19239922)) (.spT (.lf 16730711 16730711) (.lf 19127475 19230582))) (.lf 30187222 30187222)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p6 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16728703 16728703) (.lf 19127475 19227985)) (.spT (.lf 16726796 16726796) (.lf 19127475 19218645))) (.lf 30179976 30179976)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p7 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16724990 16724990) (.lf 19127475 19216060)) (.spT (.lf 16723284 16723284) (.lf 19127475 19216060))) (.lf 30173458 30173458)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p8 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16721679 16721679) (.lf 19127475 19204182)) (.spT (.lf 16720175 16720175) (.lf 19127475 19204182))) (.lf 30167667 30167667)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p9 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16718771 16718771) (.lf 19127470 19200004)) (.spT (.lf 16717468 16717468) (.lf 19136814 19200004))) (.lf 30162602 30162602)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p10 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16716265 16716265) (.lf 19127475 19188072)) (.spT (.lf 16715163 16715163) (.lf 19136819 19188072))) (.lf 30158262 30158262)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p11 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16714161 16714161) (.lf 19136819 19185485)) (.spT (.lf 16713259 16713259) (.lf 19136819 19176141))) (.lf 30154646 30154646)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p12 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16712458 16712458) (.lf 19136814 19173557)) (.spT (.lf 16711757 16711757) (.lf 19136814 19173557))) (.lf 30151755 30151755)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p13 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16711156 16711156) (.lf 19146163 19170969)) (.spT (.lf 16710655 16710655) (.lf 19146163 19170969))) (.lf 30149586 30149586)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p14 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16710255 16710255) (.lf 19146159 19168383)) (.spT (.lf 16709954 16709954) (.lf 19146159 19159034))) (.lf 30148141 30148141)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_129_p15 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16709754 16709754) (.lf 19146159 19156440)) (.spT (.lf 16709654 16709654) (.lf 19155512 19156440))) (.lf 30147418 30147418)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_129 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16759489 16759489) (.lf 19127470 19290154)) (.spT (.lf 16756365 16756365) (.lf 19127470 19290154))) (.lf 30234421 30234421)) (.spT (.spC (.spT (.lf 16753342 16753342) (.lf 19127475 19278252)) (.spT (.lf 16750421 16750421) (.lf 19127475 19278252))) (.lf 30223514 30223514))) (.spC (.spT (.spC (.spT (.lf 16747602 16747602) (.lf 19127475 19266316)) (.spT (.lf 16744885 16744885) (.lf 19127475 19266316))) (.lf 30213342 30213342)) (.spT (.spC (.spT (.lf 16742269 16742269) (.lf 19127475 19254391)) (.spT (.lf 16739755 16739755) (.lf 19127475 19254391))) (.lf 30203904 30203904)))) (.spC (.spC (.spT (.spC (.spT (.lf 16737342 16737342) (.lf 19127475 19251846)) (.spT (.lf 16735031 16735031) (.lf 19127475 19242507))) (.lf 30195198 30195198)) (.spT (.spC (.spT (.lf 16732821 16732821) (.lf 19127475 19239922)) (.spT (.lf 16730711 16730711) (.lf 19127475 19230582))) (.lf 30187222 30187222))) (.spC (.spT (.spC (.spT (.lf 16728703 16728703) (.lf 19127475 19227985)) (.spT (.lf 16726796 16726796) (.lf 19127475 19218645))) (.lf 30179976 30179976)) (.spT (.spC (.spT (.lf 16724990 16724990) (.lf 19127475 19216060)) (.spT (.lf 16723284 16723284) (.lf 19127475 19216060))) (.lf 30173458 30173458))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16721679 16721679) (.lf 19127475 19204182)) (.spT (.lf 16720175 16720175) (.lf 19127475 19204182))) (.lf 30167667 30167667)) (.spT (.spC (.spT (.lf 16718771 16718771) (.lf 19127470 19200004)) (.spT (.lf 16717468 16717468) (.lf 19136814 19200004))) (.lf 30162602 30162602))) (.spC (.spT (.spC (.spT (.lf 16716265 16716265) (.lf 19127475 19188072)) (.spT (.lf 16715163 16715163) (.lf 19136819 19188072))) (.lf 30158262 30158262)) (.spT (.spC (.spT (.lf 16714161 16714161) (.lf 19136819 19185485)) (.spT (.lf 16713259 16713259) (.lf 19136819 19176141))) (.lf 30154646 30154646)))) (.spC (.spC (.spT (.spC (.spT (.lf 16712458 16712458) (.lf 19136814 19173557)) (.spT (.lf 16711757 16711757) (.lf 19136814 19173557))) (.lf 30151755 30151755)) (.spT (.spC (.spT (.lf 16711156 16711156) (.lf 19146163 19170969)) (.spT (.lf 16710655 16710655) (.lf 19146163 19170969))) (.lf 30149586 30149586))) (.spC (.spT (.spC (.spT (.lf 16710255 16710255) (.lf 19146159 19168383)) (.spT (.lf 16709954 16709954) (.lf 19146159 19159034))) (.lf 30148141 30148141)) (.spT (.spC (.spT (.lf 16709754 16709754) (.lf 19146159 19156440)) (.spT (.lf 16709654 16709654) (.lf 19155512 19156440))) (.lf 30147418 30147418)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B2b_sub_129_p0 c4_B2b_sub_129_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B2b_sub_129_p2 c4_B2b_sub_129_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B2b_sub_129_p4 c4_B2b_sub_129_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B2b_sub_129_p6 c4_B2b_sub_129_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B2b_sub_129_p8 c4_B2b_sub_129_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B2b_sub_129_p10 c4_B2b_sub_129_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B2b_sub_129_p12 c4_B2b_sub_129_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B2b_sub_129_p14 c4_B2b_sub_129_p15))))

private theorem c4_B2b_sub_130_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42992124 42992124) (.lf 47153016 48880809)) (.spT (.lf 42922873 42922873) (.lf 47106991 48788758))) (.spC (.spT (.lf 42854974 42854974) (.lf 47038009 48696775)) (.spT (.lf 42788413 42788413) (.lf 46992096 48604948)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_130_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42723179 42723179) (.lf 46923449 48513345)) (.spT (.lf 42659257 42659257) (.lf 46854747 48421743))) (.spC (.spT (.lf 42596635 42596635) (.lf 46809002 48330241)) (.spT (.lf 42535301 42535301) (.lf 46763312 48261706)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_130_p2 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42475243 42475243) (.lf 46695087 48170702)) (.spT (.lf 42416449 42416449) (.lf 46649509 48102334))) (.spC (.spT (.lf 42358909 42358909) (.lf 46603975 48011244)) (.spT (.lf 42302611 42302611) (.lf 46558485 47943010)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_130_p3 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42247544 42247544) (.lf 46490340 47852141)) (.spT (.lf 42193698 42193698) (.lf 46467639 47784040))) (.spC (.spT (.lf 42141063 42141063) (.lf 46422283 47715984)) (.spT (.lf 42089629 42089629) (.lf 46376971 47648015)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_130_p4 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42039386 42039386) (.lf 46332578 47580872)) (.spT (.lf 41990325 41990325) (.lf 46287353 47490422))) (.spC (.spT (.lf 41942437 41942437) (.lf 46242172 47422674)) (.spT (.lf 41895713 41895713) (.lf 46219604 47377538)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_130_p5 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41850145 41850145) (.lf 46174567 47309943)) (.spT (.lf 41805724 41805724) (.lf 46129497 47242337))) (.spC (.spT (.lf 41762441 41762441) (.lf 46106961 47174732)) (.spT (.lf 41720290 41720290) (.lf 46061957 47107225)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_130_p6 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41679263 41679263) (.lf 46039158 47061890)) (.spT (.lf 41639351 41639351) (.lf 45994219 46994483))) (.spC (.spT (.lf 41600549 41600549) (.lf 45971750 46949534)) (.spT (.lf 41562848 41562848) (.lf 45949314 46882225)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_130_p7 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41526243 41526243) (.lf 45926987 46837550)) (.spT (.lf 41490727 41490727) (.lf 45882159 46770307))) (.spC (.spT (.lf 41456293 41456293) (.lf 45859744 46725434)) (.spT (.lf 41422936 41422936) (.lf 45837352 46680649)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_130 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42992124 42992124) (.lf 47153016 48880809)) (.spT (.lf 42922873 42922873) (.lf 47106991 48788758))) (.spC (.spT (.lf 42854974 42854974) (.lf 47038009 48696775)) (.spT (.lf 42788413 42788413) (.lf 46992096 48604948)))) (.spC (.spC (.spT (.lf 42723179 42723179) (.lf 46923449 48513345)) (.spT (.lf 42659257 42659257) (.lf 46854747 48421743))) (.spC (.spT (.lf 42596635 42596635) (.lf 46809002 48330241)) (.spT (.lf 42535301 42535301) (.lf 46763312 48261706))))) (.spC (.spC (.spC (.spT (.lf 42475243 42475243) (.lf 46695087 48170702)) (.spT (.lf 42416449 42416449) (.lf 46649509 48102334))) (.spC (.spT (.lf 42358909 42358909) (.lf 46603975 48011244)) (.spT (.lf 42302611 42302611) (.lf 46558485 47943010)))) (.spC (.spC (.spT (.lf 42247544 42247544) (.lf 46490340 47852141)) (.spT (.lf 42193698 42193698) (.lf 46467639 47784040))) (.spC (.spT (.lf 42141063 42141063) (.lf 46422283 47715984)) (.spT (.lf 42089629 42089629) (.lf 46376971 47648015)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42039386 42039386) (.lf 46332578 47580872)) (.spT (.lf 41990325 41990325) (.lf 46287353 47490422))) (.spC (.spT (.lf 41942437 41942437) (.lf 46242172 47422674)) (.spT (.lf 41895713 41895713) (.lf 46219604 47377538)))) (.spC (.spC (.spT (.lf 41850145 41850145) (.lf 46174567 47309943)) (.spT (.lf 41805724 41805724) (.lf 46129497 47242337))) (.spC (.spT (.lf 41762441 41762441) (.lf 46106961 47174732)) (.spT (.lf 41720290 41720290) (.lf 46061957 47107225))))) (.spC (.spC (.spC (.spT (.lf 41679263 41679263) (.lf 46039158 47061890)) (.spT (.lf 41639351 41639351) (.lf 45994219 46994483))) (.spC (.spT (.lf 41600549 41600549) (.lf 45971750 46949534)) (.spT (.lf 41562848 41562848) (.lf 45949314 46882225)))) (.spC (.spC (.spT (.lf 41526243 41526243) (.lf 45926987 46837550)) (.spT (.lf 41490727 41490727) (.lf 45882159 46770307))) (.spC (.spT (.lf 41456293 41456293) (.lf 45859744 46725434)) (.spT (.lf 41422936 41422936) (.lf 45837352 46680649))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B2b_sub_130_p0 c4_B2b_sub_130_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B2b_sub_130_p2 c4_B2b_sub_130_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B2b_sub_130_p4 c4_B2b_sub_130_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B2b_sub_130_p6 c4_B2b_sub_130_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16914396 16914396) (.lf 19221026 19552970)) (.spT (.lf 16907909 16907909) (.lf 19221026 19543585))) (.lf 30510867 30510867)) (.spT (.spC (.spT (.lf 16901531 16901531) (.lf 19211641 19531648)) (.spT (.lf 16895261 16895261) (.lf 19211641 19522268))) (.lf 30487851 30487851))) (.spC (.spT (.spC (.spT (.lf 16889099 16889099) (.lf 19202265 19519718)) (.spT (.lf 16883045 16883045) (.lf 19202265 19510342))) (.lf 30465617 30465617)) (.spT (.spC (.spT (.lf 16877098 16877098) (.lf 19191789 19495740)) (.spT (.lf 16871259 16871259) (.lf 19191789 19486387))) (.lf 30444160 30444160)))) (.spC (.spC (.spT (.spC (.spT (.lf 16865527 16865527) (.lf 19192898 19483856)) (.spT (.lf 16859902 16859902) (.lf 19183526 19465113))) (.lf 30423477 30423477)) (.spT (.spC (.spT (.lf 16854383 16854383) (.lf 19183531 19462567)) (.spT (.lf 16848971 16848971) (.lf 19183531 19453200))) (.lf 30403562 30403562))) (.spC (.spT (.spC (.spT (.lf 16843664 16843664) (.lf 19174164 19441272)) (.spT (.lf 16838463 16838463) (.lf 19174164 19431909))) (.lf 30384415 30384415)) (.spT (.spC (.spT (.lf 16833368 16833368) (.lf 19164801 19419993)) (.spT (.lf 16828379 16828379) (.lf 19164801 19419993))) (.lf 30366030 30366030))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16823494 16823494) (.lf 19164842 19406598)) (.spT (.lf 16818715 16818715) (.lf 19155485 19397240))) (.lf 30348405 30348405)) (.spT (.spC (.spT (.lf 16814040 16814040) (.lf 19155489 19394688)) (.spT (.lf 16809470 16809470) (.lf 19155489 19385335))) (.lf 30331537 30331537))) (.spC (.spT (.spC (.spT (.lf 16805004 16805004) (.lf 19155485 19382741)) (.spT (.lf 16800643 16800643) (.lf 19155485 19373388))) (.lf 30315422 30315422)) (.spT (.spC (.spT (.lf 16796385 16796385) (.lf 19146136 19361484)) (.spT (.lf 16792231 16792231) (.lf 19146136 19352135))) (.lf 30300059 30300059)))) (.spC (.spC (.spT (.spC (.spT (.lf 16788181 16788181) (.lf 19146127 19349509)) (.spT (.lf 16784234 16784234) (.lf 19136778 19340160))) (.lf 30285444 30285444)) (.spT (.spC (.spT (.lf 16780390 16780390) (.lf 19136778 19328252)) (.spT (.lf 16776650 16776650) (.lf 19136778 19328252))) (.lf 30271575 30271575))) (.spC (.spT (.spC (.spT (.lf 16773013 16773013) (.lf 19136783 19316326)) (.spT (.lf 16769478 16769478) (.lf 19136783 19316326))) (.lf 30258450 30258450)) (.spT (.spC (.spT (.lf 16766046 16766046) (.lf 19136783 19311153)) (.spT (.lf 16762717 16762717) (.lf 19136783 19301808))) (.lf 30246066 30246066)))))) = true) ∧
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16759489 16759489) (.lf 19127470 19290154)) (.spT (.lf 16756365 16756365) (.lf 19127470 19290154))) (.lf 30234421 30234421)) (.spT (.spC (.spT (.lf 16753342 16753342) (.lf 19127475 19278252)) (.spT (.lf 16750421 16750421) (.lf 19127475 19278252))) (.lf 30223514 30223514))) (.spC (.spT (.spC (.spT (.lf 16747602 16747602) (.lf 19127475 19266316)) (.spT (.lf 16744885 16744885) (.lf 19127475 19266316))) (.lf 30213342 30213342)) (.spT (.spC (.spT (.lf 16742269 16742269) (.lf 19127475 19254391)) (.spT (.lf 16739755 16739755) (.lf 19127475 19254391))) (.lf 30203904 30203904)))) (.spC (.spC (.spT (.spC (.spT (.lf 16737342 16737342) (.lf 19127475 19251846)) (.spT (.lf 16735031 16735031) (.lf 19127475 19242507))) (.lf 30195198 30195198)) (.spT (.spC (.spT (.lf 16732821 16732821) (.lf 19127475 19239922)) (.spT (.lf 16730711 16730711) (.lf 19127475 19230582))) (.lf 30187222 30187222))) (.spC (.spT (.spC (.spT (.lf 16728703 16728703) (.lf 19127475 19227985)) (.spT (.lf 16726796 16726796) (.lf 19127475 19218645))) (.lf 30179976 30179976)) (.spT (.spC (.spT (.lf 16724990 16724990) (.lf 19127475 19216060)) (.spT (.lf 16723284 16723284) (.lf 19127475 19216060))) (.lf 30173458 30173458))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16721679 16721679) (.lf 19127475 19204182)) (.spT (.lf 16720175 16720175) (.lf 19127475 19204182))) (.lf 30167667 30167667)) (.spT (.spC (.spT (.lf 16718771 16718771) (.lf 19127470 19200004)) (.spT (.lf 16717468 16717468) (.lf 19136814 19200004))) (.lf 30162602 30162602))) (.spC (.spT (.spC (.spT (.lf 16716265 16716265) (.lf 19127475 19188072)) (.spT (.lf 16715163 16715163) (.lf 19136819 19188072))) (.lf 30158262 30158262)) (.spT (.spC (.spT (.lf 16714161 16714161) (.lf 19136819 19185485)) (.spT (.lf 16713259 16713259) (.lf 19136819 19176141))) (.lf 30154646 30154646)))) (.spC (.spC (.spT (.spC (.spT (.lf 16712458 16712458) (.lf 19136814 19173557)) (.spT (.lf 16711757 16711757) (.lf 19136814 19173557))) (.lf 30151755 30151755)) (.spT (.spC (.spT (.lf 16711156 16711156) (.lf 19146163 19170969)) (.spT (.lf 16710655 16710655) (.lf 19146163 19170969))) (.lf 30149586 30149586))) (.spC (.spT (.spC (.spT (.lf 16710255 16710255) (.lf 19146159 19168383)) (.spT (.lf 16709954 16709954) (.lf 19146159 19159034))) (.lf 30148141 30148141)) (.spT (.spC (.spT (.lf 16709754 16709754) (.lf 19146159 19156440)) (.spT (.lf 16709654 16709654) (.lf 19155512 19156440))) (.lf 30147418 30147418)))))) = true) ∧
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42992124 42992124) (.lf 47153016 48880809)) (.spT (.lf 42922873 42922873) (.lf 47106991 48788758))) (.spC (.spT (.lf 42854974 42854974) (.lf 47038009 48696775)) (.spT (.lf 42788413 42788413) (.lf 46992096 48604948)))) (.spC (.spC (.spT (.lf 42723179 42723179) (.lf 46923449 48513345)) (.spT (.lf 42659257 42659257) (.lf 46854747 48421743))) (.spC (.spT (.lf 42596635 42596635) (.lf 46809002 48330241)) (.spT (.lf 42535301 42535301) (.lf 46763312 48261706))))) (.spC (.spC (.spC (.spT (.lf 42475243 42475243) (.lf 46695087 48170702)) (.spT (.lf 42416449 42416449) (.lf 46649509 48102334))) (.spC (.spT (.lf 42358909 42358909) (.lf 46603975 48011244)) (.spT (.lf 42302611 42302611) (.lf 46558485 47943010)))) (.spC (.spC (.spT (.lf 42247544 42247544) (.lf 46490340 47852141)) (.spT (.lf 42193698 42193698) (.lf 46467639 47784040))) (.spC (.spT (.lf 42141063 42141063) (.lf 46422283 47715984)) (.spT (.lf 42089629 42089629) (.lf 46376971 47648015)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42039386 42039386) (.lf 46332578 47580872)) (.spT (.lf 41990325 41990325) (.lf 46287353 47490422))) (.spC (.spT (.lf 41942437 41942437) (.lf 46242172 47422674)) (.spT (.lf 41895713 41895713) (.lf 46219604 47377538)))) (.spC (.spC (.spT (.lf 41850145 41850145) (.lf 46174567 47309943)) (.spT (.lf 41805724 41805724) (.lf 46129497 47242337))) (.spC (.spT (.lf 41762441 41762441) (.lf 46106961 47174732)) (.spT (.lf 41720290 41720290) (.lf 46061957 47107225))))) (.spC (.spC (.spC (.spT (.lf 41679263 41679263) (.lf 46039158 47061890)) (.spT (.lf 41639351 41639351) (.lf 45994219 46994483))) (.spC (.spT (.lf 41600549 41600549) (.lf 45971750 46949534)) (.spT (.lf 41562848 41562848) (.lf 45949314 46882225)))) (.spC (.spC (.spT (.lf 41526243 41526243) (.lf 45926987 46837550)) (.spT (.lf 41490727 41490727) (.lf 45882159 46770307))) (.spC (.spT (.lf 41456293 41456293) (.lf 45859744 46725434)) (.spT (.lf 41422936 41422936) (.lf 45837352 46680649))))))) = true) :=
  ⟨c4_B2b_sub_128, c4_B2b_sub_129, c4_B2b_sub_130⟩
