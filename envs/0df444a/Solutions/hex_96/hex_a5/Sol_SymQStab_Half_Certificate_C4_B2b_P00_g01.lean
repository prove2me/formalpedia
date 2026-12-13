-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:53.432244+00:00
-- url     : https://prove2.me/submissions/cb49dd79-85e3-4de0-84e5-3287bf55001a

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

private theorem c4_B2b_sub_5_p0 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12060686 12060686) (.lf 12631366 15752461)) (.spT (.lf 12012310 12012310) (.lf 12594504 15703312))) (.lf 16433916 20527464)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p1 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11964451 11964451) (.lf 12557642 15646715)) (.spT (.lf 11917103 11917103) (.lf 12508685 15597757))) (.lf 16369846 20415342)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p2 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11870256 11870256) (.lf 12471966 15540961)) (.spT (.lf 11823903 11823903) (.lf 12435427 15486152))) (.lf 16289915 20319487)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p3 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11778037 11778037) (.lf 12396157 15438136)) (.spT (.lf 11732648 11732648) (.lf 12353952 15389902))) (.lf 16210607 20208455)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p4 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11687731 11687731) (.lf 12318136 15338219)) (.spT (.lf 11643277 11643277) (.lf 12276095 15284166))) (.lf 16147848 20114094)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p5 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11599280 11599280) (.lf 12248817 15237309)) (.spT (.lf 11555733 11555733) (.lf 12201248 15177848))) (.lf 16069231 20019754)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p6 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11512628 11512628) (.lf 12165328 15136207)) (.spT (.lf 11469959 11469959) (.lf 12129826 15088871))) (.lf 15990753 19925552)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p7 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11427719 11427719) (.lf 12094324 15046965)) (.spT (.lf 11385903 11385903) (.lf 12058961 14993920))) (.lf 15928410 19832039)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p8 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11344503 11344503) (.lf 12024487 14957937)) (.spT (.lf 11303513 11303513) (.lf 11989293 14905146))) (.lf 15851884 19740883)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p9 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11262927 11262927) (.lf 11954191 14860440)) (.spT (.lf 11222740 11222740) (.lf 11919135 14819541))) (.lf 15790023 19648091)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p10 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11182945 11182945) (.lf 11881059 14775394)) (.spT (.lf 11143538 11143538) (.lf 11852109 14729074))) (.lf 15728612 19571246)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p11 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11104511 11104511) (.lf 11823249 14684880)) (.spT (.lf 11065860 11065860) (.lf 11788645 14644508))) (.lf 15667352 19479355)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p12 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11027579 11027579) (.lf 11754147 14599008)) (.spT (.lf 10989663 10989663) (.lf 11725436 14558813))) (.lf 15598609 19395415)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p13 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10952107 10952107) (.lf 11689407 14511783)) (.spT (.lf 10914905 10914905) (.lf 11655194 14471868))) (.lf 15530227 19311838)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p14 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10878053 10878053) (.lf 11624910 14434972)) (.spT (.lf 10841546 10841546) (.lf 11596556 14389606))) (.lf 15484758 19236154)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_5_p15 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10805379 10805379) (.lf 11560745 14351893)) (.spT (.lf 10769547 10769547) (.lf 11538209 14306822))) (.lf 15424447 19160765)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_5 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12060686 12060686) (.lf 12631366 15752461)) (.spT (.lf 12012310 12012310) (.lf 12594504 15703312))) (.lf 16433916 20527464)) (.spT (.spC (.spT (.lf 11964451 11964451) (.lf 12557642 15646715)) (.spT (.lf 11917103 11917103) (.lf 12508685 15597757))) (.lf 16369846 20415342))) (.spC (.spT (.spC (.spT (.lf 11870256 11870256) (.lf 12471966 15540961)) (.spT (.lf 11823903 11823903) (.lf 12435427 15486152))) (.lf 16289915 20319487)) (.spT (.spC (.spT (.lf 11778037 11778037) (.lf 12396157 15438136)) (.spT (.lf 11732648 11732648) (.lf 12353952 15389902))) (.lf 16210607 20208455)))) (.spC (.spC (.spT (.spC (.spT (.lf 11687731 11687731) (.lf 12318136 15338219)) (.spT (.lf 11643277 11643277) (.lf 12276095 15284166))) (.lf 16147848 20114094)) (.spT (.spC (.spT (.lf 11599280 11599280) (.lf 12248817 15237309)) (.spT (.lf 11555733 11555733) (.lf 12201248 15177848))) (.lf 16069231 20019754))) (.spC (.spT (.spC (.spT (.lf 11512628 11512628) (.lf 12165328 15136207)) (.spT (.lf 11469959 11469959) (.lf 12129826 15088871))) (.lf 15990753 19925552)) (.spT (.spC (.spT (.lf 11427719 11427719) (.lf 12094324 15046965)) (.spT (.lf 11385903 11385903) (.lf 12058961 14993920))) (.lf 15928410 19832039))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11344503 11344503) (.lf 12024487 14957937)) (.spT (.lf 11303513 11303513) (.lf 11989293 14905146))) (.lf 15851884 19740883)) (.spT (.spC (.spT (.lf 11262927 11262927) (.lf 11954191 14860440)) (.spT (.lf 11222740 11222740) (.lf 11919135 14819541))) (.lf 15790023 19648091))) (.spC (.spT (.spC (.spT (.lf 11182945 11182945) (.lf 11881059 14775394)) (.spT (.lf 11143538 11143538) (.lf 11852109 14729074))) (.lf 15728612 19571246)) (.spT (.spC (.spT (.lf 11104511 11104511) (.lf 11823249 14684880)) (.spT (.lf 11065860 11065860) (.lf 11788645 14644508))) (.lf 15667352 19479355)))) (.spC (.spC (.spT (.spC (.spT (.lf 11027579 11027579) (.lf 11754147 14599008)) (.spT (.lf 10989663 10989663) (.lf 11725436 14558813))) (.lf 15598609 19395415)) (.spT (.spC (.spT (.lf 10952107 10952107) (.lf 11689407 14511783)) (.spT (.lf 10914905 10914905) (.lf 11655194 14471868))) (.lf 15530227 19311838))) (.spC (.spT (.spC (.spT (.lf 10878053 10878053) (.lf 11624910 14434972)) (.spT (.lf 10841546 10841546) (.lf 11596556 14389606))) (.lf 15484758 19236154)) (.spT (.spC (.spT (.lf 10805379 10805379) (.lf 11560745 14351893)) (.spT (.lf 10769547 10769547) (.lf 11538209 14306822))) (.lf 15424447 19160765)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩) (by decide +kernel) c4_B2b_sub_5_p0 c4_B2b_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩) (by decide +kernel) c4_B2b_sub_5_p2 c4_B2b_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩) (by decide +kernel) c4_B2b_sub_5_p4 c4_B2b_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩) (by decide +kernel) c4_B2b_sub_5_p6 c4_B2b_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩) (by decide +kernel) c4_B2b_sub_5_p8 c4_B2b_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩) (by decide +kernel) c4_B2b_sub_5_p10 c4_B2b_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B2b_sub_5_p12 c4_B2b_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B2b_sub_5_p14 c4_B2b_sub_5_p15))))

private theorem c4_B2b_sub_6_p0 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10734045 10734045) (.lf 11500431 14265419)) (.spT (.lf 10698870 10698870) (.lf 11477991 14231759))) (.lf 15358945 19072647)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p1 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10664016 10664016) (.lf 11442408 14190153)) (.spT (.lf 10629479 10629479) (.lf 11408950 14151120))) (.lf 15306525 18997762)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p2 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10595255 10595255) (.lf 11386602 14121137)) (.spT (.lf 10561340 10561340) (.lf 11353275 14076701))) (.lf 15246734 18923081)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p3 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10527729 10527729) (.lf 11325611 14037892)) (.spT (.lf 10494418 10494418) (.lf 11297947 13999163))) (.lf 15187292 18848779)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p4 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10461404 10461404) (.lf 11268809 13967123)) (.spT (.lf 10428682 10428682) (.lf 11246799 13928607))) (.lf 15143386 18782660)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p5 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10396249 10396249) (.lf 11217280 13891643)) (.spT (.lf 10364101 10364101) (.lf 11189947 13858844))) (.lf 15084347 18701482)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p6 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10332234 10332234) (.lf 11162711 13824380)) (.spT (.lf 10300644 10300644) (.lf 11135484 13786263))) (.lf 15025610 18642716)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p7 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10269328 10269328) (.lf 11109265 13749899)) (.spT (.lf 10238282 10238282) (.lf 11082261 13717495))) (.lf 14981633 18569420)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p8 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10207503 10207503) (.lf 11054008 13682312)) (.spT (.lf 10176987 10176987) (.lf 11021528 13649832))) (.lf 14937583 18503703)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p9 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10146731 10146731) (.lf 11001229 13614623)) (.spT (.lf 10116732 10116732) (.lf 10974384 13577040))) (.lf 14893863 18438124)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p10 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10086986 10086986) (.lf 10953043 13546773)) (.spT (.lf 10057491 10057491) (.lf 10931651 13520032))) (.lf 14835868 18372884)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p11 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10028242 10028242) (.lf 10902731 13482491)) (.spT (.lf 9999238 9999238) (.lf 10881457 13450580))) (.lf 14792446 18314988)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p12 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9970475 9970475) (.lf 10852510 13420953)) (.spT (.lf 9941949 9941949) (.lf 10831355 13389220))) (.lf 14749079 18249916)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p13 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9913659 9913659) (.lf 10810231 13356478)) (.spT (.lf 9885601 9885601) (.lf 10783864 13324838))) (.lf 14705953 18192415)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p14 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9857772 9857772) (.lf 10757572 13293296)) (.spT (.lf 9830170 9830170) (.lf 10731296 13261764))) (.lf 20812688 20812688)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_6_p15 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9802792 9802792) (.lf 10715620 13235011)) (.spT (.lf 9775634 9775634) (.lf 10684195 13203587))) (.lf 20764037 20764037)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_6 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10734045 10734045) (.lf 11500431 14265419)) (.spT (.lf 10698870 10698870) (.lf 11477991 14231759))) (.lf 15358945 19072647)) (.spT (.spC (.spT (.lf 10664016 10664016) (.lf 11442408 14190153)) (.spT (.lf 10629479 10629479) (.lf 11408950 14151120))) (.lf 15306525 18997762))) (.spC (.spT (.spC (.spT (.lf 10595255 10595255) (.lf 11386602 14121137)) (.spT (.lf 10561340 10561340) (.lf 11353275 14076701))) (.lf 15246734 18923081)) (.spT (.spC (.spT (.lf 10527729 10527729) (.lf 11325611 14037892)) (.spT (.lf 10494418 10494418) (.lf 11297947 13999163))) (.lf 15187292 18848779)))) (.spC (.spC (.spT (.spC (.spT (.lf 10461404 10461404) (.lf 11268809 13967123)) (.spT (.lf 10428682 10428682) (.lf 11246799 13928607))) (.lf 15143386 18782660)) (.spT (.spC (.spT (.lf 10396249 10396249) (.lf 11217280 13891643)) (.spT (.lf 10364101 10364101) (.lf 11189947 13858844))) (.lf 15084347 18701482))) (.spC (.spT (.spC (.spT (.lf 10332234 10332234) (.lf 11162711 13824380)) (.spT (.lf 10300644 10300644) (.lf 11135484 13786263))) (.lf 15025610 18642716)) (.spT (.spC (.spT (.lf 10269328 10269328) (.lf 11109265 13749899)) (.spT (.lf 10238282 10238282) (.lf 11082261 13717495))) (.lf 14981633 18569420))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10207503 10207503) (.lf 11054008 13682312)) (.spT (.lf 10176987 10176987) (.lf 11021528 13649832))) (.lf 14937583 18503703)) (.spT (.spC (.spT (.lf 10146731 10146731) (.lf 11001229 13614623)) (.spT (.lf 10116732 10116732) (.lf 10974384 13577040))) (.lf 14893863 18438124))) (.spC (.spT (.spC (.spT (.lf 10086986 10086986) (.lf 10953043 13546773)) (.spT (.lf 10057491 10057491) (.lf 10931651 13520032))) (.lf 14835868 18372884)) (.spT (.spC (.spT (.lf 10028242 10028242) (.lf 10902731 13482491)) (.spT (.lf 9999238 9999238) (.lf 10881457 13450580))) (.lf 14792446 18314988)))) (.spC (.spC (.spT (.spC (.spT (.lf 9970475 9970475) (.lf 10852510 13420953)) (.spT (.lf 9941949 9941949) (.lf 10831355 13389220))) (.lf 14749079 18249916)) (.spT (.spC (.spT (.lf 9913659 9913659) (.lf 10810231 13356478)) (.spT (.lf 9885601 9885601) (.lf 10783864 13324838))) (.lf 14705953 18192415))) (.spC (.spT (.spC (.spT (.lf 9857772 9857772) (.lf 10757572 13293296)) (.spT (.lf 9830170 9830170) (.lf 10731296 13261764))) (.lf 20812688 20812688)) (.spT (.spC (.spT (.lf 9802792 9802792) (.lf 10715620 13235011)) (.spT (.lf 9775634 9775634) (.lf 10684195 13203587))) (.lf 20764037 20764037)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B2b_sub_6_p0 c4_B2b_sub_6_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B2b_sub_6_p2 c4_B2b_sub_6_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B2b_sub_6_p4 c4_B2b_sub_6_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B2b_sub_6_p6 c4_B2b_sub_6_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B2b_sub_6_p8 c4_B2b_sub_6_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) c4_B2b_sub_6_p10 c4_B2b_sub_6_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) c4_B2b_sub_6_p12 c4_B2b_sub_6_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B2b_sub_6_p14 c4_B2b_sub_6_p15))))

private theorem c4_B2b_sub_7_p0 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 31708991 40197031) (.lf 35447605 45043383)) (.lf 35378507 44922461)) (.lf 35172418 44647676)) (.spC (.lf 34560132 43763263) (.lf 34560132 43763263))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_7_p1 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 33961140 42899051) (.lf 33961140 42899051)) (.spC (.lf 33434611 42175074) (.lf 33434611 42175074))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_7_p2 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32987686 41602683) (.lf 32987686 41602683)) (.spC (.lf 32571337 40994173) (.lf 32571337 40994173))) (.spC (.spC (.lf 32225829 40490814) (.lf 32225829 40490814)) (.spC (.lf 31912348 40051941) (.lf 31912348 40051941)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_7_p3 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31620144 39615340) (.lf 31620144 39615340)) (.spC (.lf 31374073 39246233) (.lf 31374073 39246233))) (.spC (.spC (.lf 31129909 38910747) (.lf 31129909 38910747)) (.spC (.lf 30948217 38607927) (.lf 30948217 38607927)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_7_p4 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 30739961 38339908) (.lf 30739961 38339908)) (.spC (.lf 30590302 38070522) (.spC (.lf 30530556 38010775) (.lf 30530556 38010775)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_7_p5 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 30441573 37892384) (.lf 30441573 37892384)) (.spC (.lf 30382175 37773587) (.lf 30382175 37773587))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_7_p6 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 30307999 37669829) (.spT (.lf 29632361 29632361) (.lf 30293201 37640231))) (.spC (.spT (.lf 29587683 29587683) (.lf 30263639 37595914)) (.spT (.lf 29543917 29543917) (.lf 30219351 37536863)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_7 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31708991 40197031) (.lf 35447605 45043383)) (.lf 35378507 44922461)) (.lf 35172418 44647676)) (.spC (.lf 34560132 43763263) (.lf 34560132 43763263))) (.spC (.spC (.lf 33961140 42899051) (.lf 33961140 42899051)) (.spC (.lf 33434611 42175074) (.lf 33434611 42175074)))) (.spC (.spC (.spC (.lf 32987686 41602683) (.lf 32987686 41602683)) (.spC (.lf 32571337 40994173) (.lf 32571337 40994173))) (.spC (.spC (.lf 32225829 40490814) (.lf 32225829 40490814)) (.spC (.lf 31912348 40051941) (.lf 31912348 40051941))))) (.spC (.spC (.spC (.spC (.lf 31620144 39615340) (.lf 31620144 39615340)) (.spC (.lf 31374073 39246233) (.lf 31374073 39246233))) (.spC (.spC (.lf 31129909 38910747) (.lf 31129909 38910747)) (.spC (.lf 30948217 38607927) (.lf 30948217 38607927)))) (.spC (.spC (.spC (.lf 30739961 38339908) (.lf 30739961 38339908)) (.spC (.lf 30590302 38070522) (.spC (.lf 30530556 38010775) (.lf 30530556 38010775)))) (.spC (.spC (.spC (.lf 30441573 37892384) (.lf 30441573 37892384)) (.spC (.lf 30382175 37773587) (.lf 30382175 37773587))) (.spC (.spC (.lf 30307999 37669829) (.spT (.lf 29632361 29632361) (.lf 30293201 37640231))) (.spC (.spT (.lf 29587683 29587683) (.lf 30263639 37595914)) (.spT (.lf 29543917 29543917) (.lf 30219351 37536863)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B2b_sub_7_p0 c4_B2b_sub_7_p1) c4_B2b_sub_7_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B2b_sub_7_p3 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) c4_B2b_sub_7_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) c4_B2b_sub_7_p5 c4_B2b_sub_7_p6))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12060686 12060686) (.lf 12631366 15752461)) (.spT (.lf 12012310 12012310) (.lf 12594504 15703312))) (.lf 16433916 20527464)) (.spT (.spC (.spT (.lf 11964451 11964451) (.lf 12557642 15646715)) (.spT (.lf 11917103 11917103) (.lf 12508685 15597757))) (.lf 16369846 20415342))) (.spC (.spT (.spC (.spT (.lf 11870256 11870256) (.lf 12471966 15540961)) (.spT (.lf 11823903 11823903) (.lf 12435427 15486152))) (.lf 16289915 20319487)) (.spT (.spC (.spT (.lf 11778037 11778037) (.lf 12396157 15438136)) (.spT (.lf 11732648 11732648) (.lf 12353952 15389902))) (.lf 16210607 20208455)))) (.spC (.spC (.spT (.spC (.spT (.lf 11687731 11687731) (.lf 12318136 15338219)) (.spT (.lf 11643277 11643277) (.lf 12276095 15284166))) (.lf 16147848 20114094)) (.spT (.spC (.spT (.lf 11599280 11599280) (.lf 12248817 15237309)) (.spT (.lf 11555733 11555733) (.lf 12201248 15177848))) (.lf 16069231 20019754))) (.spC (.spT (.spC (.spT (.lf 11512628 11512628) (.lf 12165328 15136207)) (.spT (.lf 11469959 11469959) (.lf 12129826 15088871))) (.lf 15990753 19925552)) (.spT (.spC (.spT (.lf 11427719 11427719) (.lf 12094324 15046965)) (.spT (.lf 11385903 11385903) (.lf 12058961 14993920))) (.lf 15928410 19832039))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11344503 11344503) (.lf 12024487 14957937)) (.spT (.lf 11303513 11303513) (.lf 11989293 14905146))) (.lf 15851884 19740883)) (.spT (.spC (.spT (.lf 11262927 11262927) (.lf 11954191 14860440)) (.spT (.lf 11222740 11222740) (.lf 11919135 14819541))) (.lf 15790023 19648091))) (.spC (.spT (.spC (.spT (.lf 11182945 11182945) (.lf 11881059 14775394)) (.spT (.lf 11143538 11143538) (.lf 11852109 14729074))) (.lf 15728612 19571246)) (.spT (.spC (.spT (.lf 11104511 11104511) (.lf 11823249 14684880)) (.spT (.lf 11065860 11065860) (.lf 11788645 14644508))) (.lf 15667352 19479355)))) (.spC (.spC (.spT (.spC (.spT (.lf 11027579 11027579) (.lf 11754147 14599008)) (.spT (.lf 10989663 10989663) (.lf 11725436 14558813))) (.lf 15598609 19395415)) (.spT (.spC (.spT (.lf 10952107 10952107) (.lf 11689407 14511783)) (.spT (.lf 10914905 10914905) (.lf 11655194 14471868))) (.lf 15530227 19311838))) (.spC (.spT (.spC (.spT (.lf 10878053 10878053) (.lf 11624910 14434972)) (.spT (.lf 10841546 10841546) (.lf 11596556 14389606))) (.lf 15484758 19236154)) (.spT (.spC (.spT (.lf 10805379 10805379) (.lf 11560745 14351893)) (.spT (.lf 10769547 10769547) (.lf 11538209 14306822))) (.lf 15424447 19160765)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10734045 10734045) (.lf 11500431 14265419)) (.spT (.lf 10698870 10698870) (.lf 11477991 14231759))) (.lf 15358945 19072647)) (.spT (.spC (.spT (.lf 10664016 10664016) (.lf 11442408 14190153)) (.spT (.lf 10629479 10629479) (.lf 11408950 14151120))) (.lf 15306525 18997762))) (.spC (.spT (.spC (.spT (.lf 10595255 10595255) (.lf 11386602 14121137)) (.spT (.lf 10561340 10561340) (.lf 11353275 14076701))) (.lf 15246734 18923081)) (.spT (.spC (.spT (.lf 10527729 10527729) (.lf 11325611 14037892)) (.spT (.lf 10494418 10494418) (.lf 11297947 13999163))) (.lf 15187292 18848779)))) (.spC (.spC (.spT (.spC (.spT (.lf 10461404 10461404) (.lf 11268809 13967123)) (.spT (.lf 10428682 10428682) (.lf 11246799 13928607))) (.lf 15143386 18782660)) (.spT (.spC (.spT (.lf 10396249 10396249) (.lf 11217280 13891643)) (.spT (.lf 10364101 10364101) (.lf 11189947 13858844))) (.lf 15084347 18701482))) (.spC (.spT (.spC (.spT (.lf 10332234 10332234) (.lf 11162711 13824380)) (.spT (.lf 10300644 10300644) (.lf 11135484 13786263))) (.lf 15025610 18642716)) (.spT (.spC (.spT (.lf 10269328 10269328) (.lf 11109265 13749899)) (.spT (.lf 10238282 10238282) (.lf 11082261 13717495))) (.lf 14981633 18569420))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10207503 10207503) (.lf 11054008 13682312)) (.spT (.lf 10176987 10176987) (.lf 11021528 13649832))) (.lf 14937583 18503703)) (.spT (.spC (.spT (.lf 10146731 10146731) (.lf 11001229 13614623)) (.spT (.lf 10116732 10116732) (.lf 10974384 13577040))) (.lf 14893863 18438124))) (.spC (.spT (.spC (.spT (.lf 10086986 10086986) (.lf 10953043 13546773)) (.spT (.lf 10057491 10057491) (.lf 10931651 13520032))) (.lf 14835868 18372884)) (.spT (.spC (.spT (.lf 10028242 10028242) (.lf 10902731 13482491)) (.spT (.lf 9999238 9999238) (.lf 10881457 13450580))) (.lf 14792446 18314988)))) (.spC (.spC (.spT (.spC (.spT (.lf 9970475 9970475) (.lf 10852510 13420953)) (.spT (.lf 9941949 9941949) (.lf 10831355 13389220))) (.lf 14749079 18249916)) (.spT (.spC (.spT (.lf 9913659 9913659) (.lf 10810231 13356478)) (.spT (.lf 9885601 9885601) (.lf 10783864 13324838))) (.lf 14705953 18192415))) (.spC (.spT (.spC (.spT (.lf 9857772 9857772) (.lf 10757572 13293296)) (.spT (.lf 9830170 9830170) (.lf 10731296 13261764))) (.lf 20812688 20812688)) (.spT (.spC (.spT (.lf 9802792 9802792) (.lf 10715620 13235011)) (.spT (.lf 9775634 9775634) (.lf 10684195 13203587))) (.lf 20764037 20764037)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31708991 40197031) (.lf 35447605 45043383)) (.lf 35378507 44922461)) (.lf 35172418 44647676)) (.spC (.lf 34560132 43763263) (.lf 34560132 43763263))) (.spC (.spC (.lf 33961140 42899051) (.lf 33961140 42899051)) (.spC (.lf 33434611 42175074) (.lf 33434611 42175074)))) (.spC (.spC (.spC (.lf 32987686 41602683) (.lf 32987686 41602683)) (.spC (.lf 32571337 40994173) (.lf 32571337 40994173))) (.spC (.spC (.lf 32225829 40490814) (.lf 32225829 40490814)) (.spC (.lf 31912348 40051941) (.lf 31912348 40051941))))) (.spC (.spC (.spC (.spC (.lf 31620144 39615340) (.lf 31620144 39615340)) (.spC (.lf 31374073 39246233) (.lf 31374073 39246233))) (.spC (.spC (.lf 31129909 38910747) (.lf 31129909 38910747)) (.spC (.lf 30948217 38607927) (.lf 30948217 38607927)))) (.spC (.spC (.spC (.lf 30739961 38339908) (.lf 30739961 38339908)) (.spC (.lf 30590302 38070522) (.spC (.lf 30530556 38010775) (.lf 30530556 38010775)))) (.spC (.spC (.spC (.lf 30441573 37892384) (.lf 30441573 37892384)) (.spC (.lf 30382175 37773587) (.lf 30382175 37773587))) (.spC (.spC (.lf 30307999 37669829) (.spT (.lf 29632361 29632361) (.lf 30293201 37640231))) (.spC (.spT (.lf 29587683 29587683) (.lf 30263639 37595914)) (.spT (.lf 29543917 29543917) (.lf 30219351 37536863)))))))) = true) :=
  ⟨c4_B2b_sub_5, c4_B2b_sub_6, c4_B2b_sub_7⟩
